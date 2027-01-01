/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Executor: the stage loop of one tile, conformance, candidates, per-tile checkpoints.
 *
 * Stage loop: prep -> stage-0 spectra -> full-bank streaming with fused threshold ->
 * for k >= 1: children in parent batches -> spectra on demand (lazy providers) -> combine_list -> threshold ->
 * merge in batch order -> select (caps, clusters) -> sort -> next stage; candidates = final survivors with their
 * lineage statistics.
 *
 * Determinism: parent batches have a size fixed by the plan (not by the thread count), their survivors are merged in
 * batch order and every stage ends with vn_survivors_sort, so results are bit-identical for any thread count.
 * Memory: one arena per tile (limit = opts.arena_bytes, else plan cost.max_ram_bytes, 0 = unlimited) for everything
 * that outlives a batch; one scratch arena per worker thread for children batches, bounded by half of what the tile
 * arena has left divided among the threads; batch survivors are stashed until the merge and charged to the other half.
 * peak_bytes reports tile arena peak + sum of thread arena peaks + stash peak (an upper bound of the true peak).
 * Allocation conventions assumed from the primitives: prep, spectra, combine_full_bank
 * and children allocate their outputs from the arena they are given (outputs are passed zeroed); combine_list writes
 * into a stat array of tpl->n floats allocated by the executor; select_apply works in place. */
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <omp.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include "exec_internal.h"
#include "../bank/bank_internal.h"
#include "gapseg.h"
#include "../core/vn_fftw_lock.h"
#include "../gpu/gpu_exec.h"

#define VN_X_CHILD_TARGET (1 << 18) /* children per batch: L2/L3-sized working sets */
#define VN_X_MAX_BATCH (1 << 16)    /* parents per batch */
#define VN_X_BS_RAM_MAX (512ull << 20) /* max single band-series size kept in the in-process MRU cache */
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Wrap an error with context while preserving any lower-level detail already recorded in vn_x_last_error(). */
static void exec_wrap_error(vn_status st, const char *fmt, ...) {
    char ctx[1024];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(ctx, sizeof ctx, fmt, ap);
    va_end(ap);
    const char *prev = vn_x_last_error();
    if (prev && prev[0]) {
        char detail[2560];
        snprintf(detail, sizeof detail, "%s", prev);
        vn_x_set_error("%s: %s (%s)", ctx, vn_strerror(st), detail);
    } else {
        vn_x_set_error("%s: %s", ctx, vn_strerror(st));
    }
}

/* ---- primitive tables ------------------------------------------------------------------------------------------ */
const vn_x_prims vn_x_prims_real = {
    "real",
    vn_data_layout_sha256,
    vn_prep_bandseries,
    vn_spectra,
    vn_spectra_lazy,
    vn_combine_full_bank_x,
    vn_combine_list,
    vn_bank_realise,
    vn_bank_count,
    vn_children_box,
    vn_bank_contains,
    vn_select_apply,
    vn_survivors_sort_arena,
};

static const vn_x_prims *g_prims = &vn_x_prims_real;
int64_t vn_x_mock_crash_tile = -1;

const vn_x_prims *vn_x_prims_current(void) { return g_prims; }

int vn_x_exec_mock(int on, int64_t crash_tile) {
    int prev = g_prims == &vn_x_prims_mock;
    g_prims = on ? &vn_x_prims_mock : &vn_x_prims_real;
    vn_x_mock_crash_tile = crash_tile;
    return prev;
}

int vn_x_exec_global_surv_dedup(void) {
    const char *e = getenv("VERNIER_SURV_DEDUP");
    if (e && e[0] == '0' && e[1] == '\0') return 0;
    return 1;
}

static int zero_parent_skip_enabled(void) {
    const char *e = getenv("VERNIER_ZERO_PARENT_SKIP");
    if (e && e[0] == '0' && e[1] == '\0') return 0;
    return 1;
}

static inline uint64_t surv_key_hash(int32_t c0, int32_t c1, int32_t c2, int32_t c3, uint32_t sid) {
    uint64_t h = 14695981039346656037ull;
    h = (h ^ (uint32_t)c0) * 1099511628211ull;
    h = (h ^ (uint32_t)c1) * 1099511628211ull;
    h = (h ^ (uint32_t)c2) * 1099511628211ull;
    h = (h ^ (uint32_t)c3) * 1099511628211ull;
    h = (h ^ sid) * 1099511628211ull;
    h ^= h >> 33;
    h *= 0xff51afd7ed558ccdull;
    h ^= h >> 33;
    return h;
}

double vn_x_now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static double cpu_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static double thread_cpu_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

/* ---- survivors: sort and permute (used by the mock and available to tests) ------------------------------------- */
vn_status vn_x_survivors_permute(vn_survivors *s, const int64_t *perm, int64_t n_keep) {
    if (!s || (!perm && n_keep > 0) || n_keep < 0 || n_keep > s->t.n) return VN_EINVAL;
    size_t n = (size_t)n_keep;
    void *tmp = malloc((n ? n : 1) * 8);
    if (!tmp) return VN_ENOMEM;
#define PERM(arr, T)                                                         \
    do {                                                                     \
        if (arr) {                                                           \
            T *t_ = tmp;                                                     \
            for (size_t i = 0; i < n; i++) t_[i] = (arr)[perm[i]];           \
            memcpy((arr), t_, n * sizeof(T));                                \
        }                                                                    \
    } while (0)
    for (int d = 0; d < VN_NDIM; d++) PERM(s->t.c[d], int32_t);
    for (int d = 0; d < VN_NPHYS; d++) PERM(s->t.lam[d], double);
    PERM(s->t.parent, int64_t);
    PERM(s->t.shift_id, uint32_t);
    PERM(s->stat, float);
    PERM(s->flags, uint32_t);
    PERM(s->cluster, uint32_t);
    PERM(s->aux, int32_t);
#undef PERM
    free(tmp);
    s->t.n = n_keep;
    return VN_OK;
}

static const vn_survivors *g_sort_s;
static int cmp_coords(const void *a, const void *b) {
    int64_t i = *(const int64_t *)a, j = *(const int64_t *)b;
    const vn_survivors *s = g_sort_s;
    for (int d = 0; d < VN_NDIM; d++) {
        int32_t x = s->t.c[d] ? s->t.c[d][i] : 0, y = s->t.c[d] ? s->t.c[d][j] : 0;
        if (x != y) return x < y ? -1 : 1;
    }
    uint32_t u = s->t.shift_id ? s->t.shift_id[i] : 0, v = s->t.shift_id ? s->t.shift_id[j] : 0;
    if (u != v) return u < v ? -1 : 1;
    return i < j ? -1 : (i > j); /* ties: keep the merge order (stable) */
}

vn_status vn_x_survivors_sort_coords(vn_survivors *s) {
    if (!s) return VN_EINVAL;
    int64_t n = s->t.n;
    if (n < 2) return VN_OK;
    int64_t *perm = malloc((size_t)n * sizeof *perm);
    if (!perm) return VN_ENOMEM;
    for (int64_t i = 0; i < n; i++) perm[i] = i;
#pragma omp critical(vn_x_sort)
    {
        g_sort_s = s;
        qsort(perm, (size_t)n, sizeof *perm, cmp_coords);
        g_sort_s = NULL;
    }
    vn_status st = vn_x_survivors_permute(s, perm, n);
    free(perm);
    return st;
}

/* ---- tile results ------------------------------------------------------------------------------------------------ */
static size_t cand_layout(int64_t n, int32_t K, unsigned char *base, vn_candidates *c) {
    size_t nn = (size_t)(n > 0 ? n : 0), off = 0;
#define TAKE(ptr, T, count)                                                 \
    do {                                                                    \
        if (c) (ptr) = (T *)(void *)(base ? base + off : NULL);             \
        off += VN_ROUND_UP((size_t)(count) * sizeof(T), (size_t)VN_ALIGN);  \
    } while (0)
    vn_candidates dummy;
    if (!c) c = &dummy;
    TAKE(c->f, double, nn);
    TAKE(c->fd, double, nn);
    TAKE(c->fdd, double, nn);
    TAKE(c->cluster_size, int64_t, nn);
    TAKE(c->stat, float, nn);
    TAKE(c->chain, float, nn * (size_t)K);
    TAKE(c->cluster, uint32_t, nn);
    TAKE(c->flags, uint32_t, nn);
    TAKE(c->shift_id, uint32_t, nn);
#undef TAKE
    return off;
}

vn_tile_result *vn_x_tile_result_new(int64_t tile, int64_t n, int32_t K) {
    vn_tile_result *r = calloc(1, sizeof *r);
    if (!r) return NULL;
    r->mem_bytes = cand_layout(n, K, NULL, NULL);
    r->mem = aligned_alloc(VN_ALIGN, r->mem_bytes ? r->mem_bytes : VN_ALIGN);
    if (!r->mem) { free(r); return NULL; }
    memset(r->mem, 0, r->mem_bytes);
    cand_layout(n, K, r->mem, &r->cand);
    r->cand.n = n;
    r->cand.n_stages = K;
    r->cand.tile = tile;
    r->tile = tile;
    return r;
}

void vn_tile_result_free(vn_tile_result *r) {
    if (!r) return;
    free(r->mem);
    free(r);
}

vn_status vn_tile_result_export(const vn_tile_result *r, vn_candidates *cand, vn_tile_counters *cnt,
                                vn_conformance *conf) {
    if (!r) return VN_EINVAL;
    if (cand) *cand = r->cand;
    if (cnt) *cnt = r->cnt;
    if (conf) *conf = r->conf;
    return VN_OK;
}

int vn_x_tile_result_resumed(const vn_tile_result *r) { return r ? r->resumed : -1; }
int vn_x_tile_result_pass_reused(const vn_tile_result *r) { return r ? r->pass_reused : -1; }

/* ---- checkpoints: one file per tile, written to a temporary name and renamed (atomic) ---------------------------- */
typedef struct {
    char magic[8];
    uint32_t version, abi;
    char plan_sha[VN_SHA256_HEX], data_sha[VN_SHA256_HEX];
    char content_sha[VN_SHA256_HEX]; /* version 2 (I8): data content id, "" if unknown */
    char pad[5];
    int64_t tile, n;
    int32_t K, reserved;
    uint64_t mem_bytes;
} ckpt_header;

void vn_x_checkpoint_path(const char *dir, int64_t tile, char *out, size_t outlen) {
    snprintf(out, outlen, "%s/tile_%010lld.vnt", dir, (long long)tile);
}

static vn_status write_all(int fd, const void *buf, size_t n, vn_sha256_ctx *h) {
    const unsigned char *p = buf;
    if (h) vn_sha256_update(h, buf, n);
    while (n) {
        ssize_t w = write(fd, p, n);
        if (w < 0) {
            if (errno == EINTR) continue;
            return VN_EIO;
        }
        p += w;
        n -= (size_t)w;
    }
    return VN_OK;
}

/* Checkpoint durability policy. fsync costs ~2 ms of I/O wait per file, which was 4-6x the compute
 * of a small-budget tile (b1e08: 148 tiles, 0.07 s CPU, 0.48 s wall). A checkpoint is only a resume aid: its SHA-256
 * digest makes a torn or unflushed file read as damaged, and a damaged file is recomputed, never trusted. So fsync
 * only tiles whose recompute would cost >= 1 s (VERNIER_CKPT_FSYNC=always|never|auto; auto is the default). */
static int ckpt_want_fsync(const vn_tile_result *r) {
    static int mode = -1; /* 0 never, 1 always, 2 auto */
    if (mode < 0) {
        const char *e = getenv("VERNIER_CKPT_FSYNC");
        int m = 2;
        if (e && strcmp(e, "always") == 0) m = 1;
        else if (e && strcmp(e, "never") == 0) m = 0;
        __atomic_store_n(&mode, m, __ATOMIC_RELAXED);
    }
    if (mode == 1) return 1;
    if (mode == 0) return 0;
    return r->cnt.wall_ns >= 1000000000LL || r->cnt.cpu_ns >= 1000000000LL;
}

vn_status vn_x_checkpoint_write(const char *dir, const vn_tile_result *r) {
    char path[4096], tmp[4200];
    vn_x_checkpoint_path(dir, r->tile, path, sizeof path);
    snprintf(tmp, sizeof tmp, "%s.tmp%ld", path, (long)getpid());
    int fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return VN_EIO;
    ckpt_header h;
    memset(&h, 0, sizeof h);
    memcpy(h.magic, VN_X_CKPT_MAGIC, 8);
    h.version = 2;
    h.abi = VN_ABI_VERSION;
    memcpy(h.plan_sha, r->plan_sha, VN_SHA256_HEX);
    memcpy(h.data_sha, r->data_sha, VN_SHA256_HEX);
    memcpy(h.content_sha, r->content_sha, VN_SHA256_HEX);
    h.tile = r->tile;
    h.n = r->cand.n;
    h.K = r->cand.n_stages;
    h.mem_bytes = r->mem_bytes;
    vn_sha256_ctx sc;
    vn_sha256_init(&sc);
    vn_status st = write_all(fd, &h, sizeof h, &sc);
    if (st == VN_OK) st = write_all(fd, &r->cnt, sizeof r->cnt, &sc);
    if (st == VN_OK) st = write_all(fd, &r->conf, sizeof r->conf, &sc);
    if (st == VN_OK) st = write_all(fd, r->mem, r->mem_bytes, &sc);
    unsigned char dg[32];
    vn_sha256_final(&sc, dg);
    if (st == VN_OK) st = write_all(fd, dg, 32, NULL);
    if (st == VN_OK && ckpt_want_fsync(r) && fsync(fd) != 0) st = VN_EIO;
    if (close(fd) != 0 && st == VN_OK) st = VN_EIO;
    if (st == VN_OK && rename(tmp, path) != 0) st = VN_EIO;
    if (st != VN_OK) unlink(tmp);
    return st;
}

/* VN_OK and *out on a valid checkpoint of this plan, data and tile; VN_EIO if absent; VN_EFORMAT if damaged. */
/* VN_EHASH (refused) if it is a valid checkpoint of this plan, layout and tile, but of other data content (I8). */
vn_status vn_x_checkpoint_read(const char *dir, const vn_plan *p, int64_t tile, const char *data_sha,
                               const char *content_sha, vn_tile_result **out) {
    char path[4096];
    vn_x_checkpoint_path(dir, tile, path, sizeof path);
    FILE *f = fopen(path, "rb");
    if (!f) return VN_EIO;
    vn_status st = VN_EFORMAT;
    vn_tile_result *r = NULL;
    ckpt_header h;
    vn_sha256_ctx sc;
    vn_sha256_init(&sc);
    if (fread(&h, sizeof h, 1, f) != 1) goto done;
    if (memcmp(h.magic, VN_X_CKPT_MAGIC, 8) != 0 || h.version != 2 || h.abi != VN_ABI_VERSION) goto done;
    if (h.plan_sha[64] != '\0' || h.data_sha[64] != '\0' || h.content_sha[64] != '\0') goto done;
    if (strcmp(h.plan_sha, p->sha256) != 0 || strcmp(h.data_sha, data_sha) != 0 || h.tile != tile) goto done;
    if (strcmp(h.content_sha, content_sha) != 0) {
        vn_x_set_error("checkpoint %s holds tile %lld of other data (content %s, this run %s): refusing to resume",
                       path, (long long)tile, h.content_sha[0] ? h.content_sha : "(unknown)",
                       content_sha[0] ? content_sha : "(unknown)");
        st = VN_EHASH;
        goto done;
    }
    if (h.n < 0 || h.K != p->n_stages || h.mem_bytes != cand_layout(h.n, h.K, NULL, NULL)) goto done;
    vn_sha256_update(&sc, &h, sizeof h);
    r = vn_x_tile_result_new(tile, h.n, h.K);
    if (!r) { st = VN_ENOMEM; goto done; }
    if (fread(&r->cnt, sizeof r->cnt, 1, f) != 1 || fread(&r->conf, sizeof r->conf, 1, f) != 1) goto done;
    if (r->mem_bytes && fread(r->mem, r->mem_bytes, 1, f) != 1) goto done;
    unsigned char dg[32], want[32];
    if (fread(want, 32, 1, f) != 1 || fgetc(f) != EOF) goto done;
    vn_sha256_update(&sc, &r->cnt, sizeof r->cnt);
    vn_sha256_update(&sc, &r->conf, sizeof r->conf);
    vn_sha256_update(&sc, r->mem, r->mem_bytes);
    vn_sha256_final(&sc, dg);
    if (memcmp(dg, want, 32) != 0) goto done;
    memcpy(r->plan_sha, h.plan_sha, VN_SHA256_HEX);
    memcpy(r->data_sha, h.data_sha, VN_SHA256_HEX);
    memcpy(r->content_sha, h.content_sha, VN_SHA256_HEX);
    r->resumed = 1;
    st = VN_OK;
done:
    fclose(f);
    if (st != VN_OK) vn_tile_result_free(r);
    else *out = r;
    return st;
}

/* ---- batch survivors stash ------------------------------------------------------------------------------------- */
static vn_status stash_alloc(vn_x_stash *s, int64_t n) {
    memset(s, 0, sizeof *s);
    if (n <= 0) return VN_OK;
    size_t nn = (size_t)n;
    s->bytes = nn * (VN_NDIM * 4 + VN_NPHYS * 8 + 8 + 4 + 4);
    unsigned char *m = malloc(s->bytes);
    if (!m) return VN_ENOMEM;
    s->mem = m;
    for (int d = 0; d < VN_NPHYS; d++) { s->lam[d] = (double *)(void *)m; m += nn * 8; }
    s->parent = (int64_t *)(void *)m; m += nn * 8;
    for (int d = 0; d < VN_NDIM; d++) { s->c[d] = (int32_t *)(void *)m; m += nn * 4; }
    s->shift_id = (uint32_t *)(void *)m; m += nn * 4;
    s->stat = (float *)(void *)m;
    s->n = n;
    return VN_OK;
}

/* Single stash-merge point for BOTH CPU parent batches and GPU device-compacted / fallback batches.
 * Global cross-batch survivor de-duplication runs here ONCE for all backends (default ON;
 * VERNIER_SURV_DEDUP=0 disables). Batches are merged in ascending batch order (0..nb-1), keeping the first
 * occurrence (smallest parent index) of each (c[0..3], shift_id), then sorted canonically by (c[0..3], shift_id).
 * Duplicates evaluate the same template on the same data and have bit-identical statistics (verified when
 * VERNIER_DEDUP_CHECK=1/2). */
/* Appends stash s at out[w..w + s->n) unchanged (flags, cluster, aux zero). */
static void stash_append(vn_survivors *out, int64_t w, const vn_x_stash *s) {
    size_t n = (size_t)s->n;
    for (int d = 0; d < VN_NDIM; d++) memcpy(out->t.c[d] + w, s->c[d], n * 4);
    for (int d = 0; d < VN_NPHYS; d++) memcpy(out->t.lam[d] + w, s->lam[d], n * 8);
    memcpy(out->t.parent + w, s->parent, n * 8);
    memcpy(out->t.shift_id + w, s->shift_id, n * 4);
    memcpy(out->stat + w, s->stat, n * 4);
    memset(out->flags + w, 0, n * 4);
    memset(out->cluster + w, 0, n * 4);
    if (out->aux) memset(out->aux + w, 0, n * 4);
}

static vn_status merge_stashes(const vn_x_prims *P, vn_x_stash *sts, int64_t nb, int32_t k, int allow_xfft_tol,
                               vn_arena *A, size_t stash_peak, size_t *extra_peak, vn_survivors *out) {
    int64_t total = 0, nonempty = 0;
    for (int64_t b = 0; b < nb; b++) {
        total += sts[b].n;
        if (sts[b].n > 0) nonempty++;
    }
    if (extra_peak && stash_peak > *extra_peak) *extra_peak = stash_peak;
    vn_status st = vn_survivors_alloc(A, total, k, out);
    if (st != VN_OK) return st;

    int dedup = vn_x_exec_global_surv_dedup() && nonempty > 1 && total > 1;
    const char *chk_env = getenv("VERNIER_DEDUP_CHECK");
    int dedup_chk = (chk_env && chk_env[0] >= '1' && chk_env[0] <= '9') ? (chk_env[0] - '0') : 0;
    const int gpu_active = vn_gpu_is_active_backend();

    /* GPU backend: concatenate the batches, then sort and de-duplicate on the device in one CUB sort
     * (vn_gpu_survivors_sort_dedup: stable on the concatenation index, so it keeps the same first occurrence as the
     * hash below and yields the same canonical order) instead of the host hash probe, which was 14-23 % of deep A100
     * tiles. If the device refuses (key spans > 64 bits), the hash below de-duplicates the concatenation in place. */
    vn_x_stash view;
    if (dedup && !dedup_chk && gpu_active && P == &vn_x_prims_real && total <= INT32_MAX) {
        int64_t w0 = 0;
        for (int64_t b = 0; b < nb; b++) {
            if (sts[b].n > 0) stash_append(out, w0, &sts[b]);
            w0 += sts[b].n;
            free(sts[b].mem);
            sts[b].mem = NULL;
        }
        out->t.n = total;
        st = vn_gpu_survivors_sort_dedup(out, A);
        if (st != VN_ENOTIMPL && st != VN_EBACKEND) return st;
        memset(&view, 0, sizeof view);
        view.n = total;
        for (int d = 0; d < VN_NDIM; d++) view.c[d] = out->t.c[d];
        for (int d = 0; d < VN_NPHYS; d++) view.lam[d] = out->t.lam[d];
        view.parent = out->t.parent;
        view.shift_id = out->t.shift_id;
        view.stat = out->stat;
        sts = &view; /* in place: the loop below reads index j and writes w <= j */
        nb = 1;
    }
    int32_t *ht32 = NULL;
    int64_t *ht64 = NULL;
    uint64_t hmask = 0;
    int use_i32 = (total <= INT32_MAX);
    if (dedup) {
        uint64_t hs = 16;
        while (hs < (uint64_t)total * 2u) hs <<= 1;
        size_t ht_bytes = (size_t)hs * (use_i32 ? sizeof *ht32 : sizeof *ht64);
        if (use_i32) {
            ht32 = malloc(ht_bytes);
            if (!ht32) return VN_ENOMEM;
            memset(ht32, 0xff, ht_bytes);
        } else {
            ht64 = malloc(ht_bytes);
            if (!ht64) return VN_ENOMEM;
            memset(ht64, 0xff, ht_bytes);
        }
        hmask = hs - 1;
        size_t ht_pk = stash_peak + ht_bytes;
        if (extra_peak && ht_pk > *extra_peak) *extra_peak = ht_pk;
    }

    int64_t w = 0, n_dups = 0, stat_diff = 0, stat_tol_diff = 0, lam_diff = 0;
    double max_stat_rel = 0.0;
    for (int64_t b = 0; b < nb; b++) {
        vn_x_stash *s = &sts[b];
        size_t n = (size_t)s->n;
        if (!n) continue;
        if (dedup) {
            for (size_t j = 0; j < n; j++) {
                int32_t c0 = s->c[0][j], c1 = s->c[1][j], c2 = s->c[2][j], c3 = s->c[3][j];
                uint32_t sid = s->shift_id[j];
                uint64_t i = surv_key_hash(c0, c1, c2, c3, sid) & hmask;
                int dup = 0;
                if (use_i32) {
                    while (ht32[i] >= 0) {
                        int64_t o = (int64_t)ht32[i];
                        if (out->t.c[0][o] == c0 && out->t.c[1][o] == c1 && out->t.c[2][o] == c2 &&
                            out->t.c[3][o] == c3 && out->t.shift_id[o] == sid) {
                            dup = 1;
                            if (dedup_chk) {
                                n_dups++;
                                if (memcmp(&out->stat[o], &s->stat[j], sizeof(float)) != 0) {
                                    stat_diff++;
                                    double da = fabs((double)out->stat[o] - (double)s->stat[j]);
                                    double scale = fmax(1.0, fmax(fabs((double)out->stat[o]), fabs((double)s->stat[j])));
                                    double rel = da / scale;
                                    if (rel > max_stat_rel) max_stat_rel = rel;
                                    if (rel > 1e-5) stat_tol_diff++;
                                }
                                for (int d = 0; d < VN_NPHYS; d++)
                                    if (memcmp(&out->t.lam[d][o], &s->lam[d][j], sizeof(double)) != 0) {
                                        lam_diff++;
                                        break;
                                    }
                            }
                            break;
                        }
                        i = (i + 1) & hmask;
                    }
                    if (dup) continue;
                    ht32[i] = (int32_t)w;
                } else {
                    while (ht64[i] >= 0) {
                        int64_t o = ht64[i];
                        if (out->t.c[0][o] == c0 && out->t.c[1][o] == c1 && out->t.c[2][o] == c2 &&
                            out->t.c[3][o] == c3 && out->t.shift_id[o] == sid) {
                            dup = 1;
                            if (dedup_chk) {
                                n_dups++;
                                if (memcmp(&out->stat[o], &s->stat[j], sizeof(float)) != 0) {
                                    stat_diff++;
                                    double da = fabs((double)out->stat[o] - (double)s->stat[j]);
                                    double scale = fmax(1.0, fmax(fabs((double)out->stat[o]), fabs((double)s->stat[j])));
                                    double rel = da / scale;
                                    if (rel > max_stat_rel) max_stat_rel = rel;
                                    if (rel > 1e-5) stat_tol_diff++;
                                }
                                for (int d = 0; d < VN_NPHYS; d++)
                                    if (memcmp(&out->t.lam[d][o], &s->lam[d][j], sizeof(double)) != 0) {
                                        lam_diff++;
                                        break;
                                    }
                            }
                            break;
                        }
                        i = (i + 1) & hmask;
                    }
                    if (dup) continue;
                    ht64[i] = w;
                }
                out->t.c[0][w] = c0;
                out->t.c[1][w] = c1;
                out->t.c[2][w] = c2;
                out->t.c[3][w] = c3;
                for (int d = 0; d < VN_NPHYS; d++) out->t.lam[d][w] = s->lam[d][j];
                out->t.parent[w] = s->parent[j];
                out->t.shift_id[w] = sid;
                out->stat[w] = s->stat[j];
                out->flags[w] = 0;
                out->cluster[w] = 0;
                if (out->aux) out->aux[w] = 0;
                w++;
            }
        } else {
            stash_append(out, w, s);
            w += (int64_t)n;
        }
        free(s->mem);
        s->mem = NULL;
    }
    free(ht32);
    free(ht64);
    out->t.n = w;

    if (dedup && dedup_chk) {
        /* CPU exact combiners must produce 0 bit diffs across duplicate batches.
         * GPU (fp32 atomicAdd chunk reduction) allows ~1e-5 relative rounding; COH_SEGCOMB xfft anchors each
         * block at its batch's first child frequency (coh_segcomb.c:1139), which can flip 1 fine FFT bin on
         * rare block-boundary straddles (~1e-2 relative). Coordinates (lam) must always be bit-identical. */
        int bad_stat = allow_xfft_tol ? 0
                                      : (gpu_active ? (stat_tol_diff != 0) : (stat_diff != 0));
        if (dedup_chk >= 2 || bad_stat || lam_diff)
            fprintf(stderr, "DEDUP_CHECK stage %d: total %lld unique %lld dups %lld stat_diff %lld (max_rel %.3g) lam_diff %lld\n",
                    k, (long long)total, (long long)w, (long long)n_dups, (long long)stat_diff, max_stat_rel, (long long)lam_diff);
        if (bad_stat || lam_diff) {
            vn_x_set_error("stage %d dedup invariant violated: stat_diff=%lld (max_rel=%.3g) lam_diff=%lld", k,
                           (long long)stat_diff, max_stat_rel, (long long)lam_diff);
            return VN_EINTERNAL;
        }
    }
    if (dedup && w > 1 && P && P->survivors_sort) {
        st = P->survivors_sort(out, A);
        if (st != VN_OK) return st;
    }
    return VN_OK;
}

/* ---- one children stage -------------------------------------------------------------------------------------------- */
typedef struct {
    const vn_x_prims *P;
    const vn_plan *p;
    const vn_tile_geom *geom;
    const vn_bandseries *bs;
    vn_arena *A;       /* stage scratch arena for merged survivors */
    size_t live_other; /* live bytes in A_surv + A_bs + A_sp[*] during this stage */
    size_t limit;
    int nthr;
    int in_tile_pool;
    size_t stage_extra_peak; /* thread arenas + stash peak of the current children_stage call */
    const vn_x_dev_ops *dev;
    void *dev_ctx;
} exec_ctx;

/* Segment subsets: a stage with segments "list" sees only the provider
 * segments whose midpoints fall into its listed blocks of length T_k (window partition into floor(W / T_k) centred
 * blocks; the decoder's stage_centre takes the same segments). Exactly N_k G segments must result (G = combine.G, 1 if unset). A contiguous
 * run becomes a pointer view; otherwise (or for complex spectra with several detector rows) the selected segments are
 * copied into the arena. Other selections pass the provider's spectra unchanged (the combiners take the central
 * N_k G segments themselves). */
static vn_status stage_view(const vn_plan *p, const vn_stage_spec *S, const vn_segspectra *in, vn_arena *A,
                            int nthr, vn_segspectra *out) {
    *out = *in;
    if (S->segments.kind != VN_SEGSEL_LIST) return VN_OK;
    if (!S->segments.list || S->segments.count < 1 || !in->t_mid) {
        vn_x_set_error("stage %d: segments 'list' needs the provider's segment midpoints", S->k);
        return VN_EINVAL;
    }
    int32_t G = S->combine.G > 0 ? S->combine.G : 1;
    int64_t want = (int64_t)S->N * G;
    double W = p->window_gps[1] - p->window_gps[0], T = S->T;
    int64_t nb = (int64_t)floor(W / T + 1e-9);
    if (nb < 1) return VN_EINVAL;
    double t0 = p->window_gps[0] + 0.5 * (W - (double)nb * T) - p->box.ref_time_gps;
    int32_t *sel = vn_arena_alloc(A, (size_t)in->n_seg * sizeof *sel, 0);
    if (!sel) return VN_ENOMEM;
    int64_t m = 0;
    for (int32_t s = 0; s < in->n_seg; s++) {
        double b = floor((in->t_mid[s] - t0) / T);
        for (int32_t i = 0; i < S->segments.count; i++)
            if ((double)S->segments.list[i] == b) { sel[m++] = s; break; }
    }
    if (m != want) {
        vn_x_set_error("stage %d: segments 'list' selects %lld provider segments, expected N G = %lld", S->k,
                       (long long)m, (long long)want);
        return VN_EINVAL;
    }
    int contiguous = 1;
    for (int64_t i = 1; i < m; i++) contiguous &= sel[i] == sel[i - 1] + 1;
    int64_t per_seg = (int64_t)in->n_col * in->stride * (in->emit == VN_EMIT_COMPLEX ? 4 : 1);
    int32_t ndo = in->emit == VN_EMIT_COMPLEX ? (in->n_det_out > 0 ? in->n_det_out : 1) : 1;
    out->n_seg = (int32_t)m;
    if (contiguous && ndo == 1) {
        int32_t s0 = sel[0];
        out->t_mid = in->t_mid + s0;
        out->subbin_u = in->subbin_u ? in->subbin_u + s0 : NULL;
        out->abc = in->abc ? in->abc + 3 * (int64_t)s0 : NULL;
        out->k0 = in->k0 ? in->k0 + s0 : NULL;
        out->seg_active = in->seg_active ? in->seg_active + s0 : NULL;
        out->data = in->data + (int64_t)s0 * per_seg;
        return VN_OK;
    }
    out->t_mid = vn_arena_alloc(A, (size_t)m * sizeof(double), 0);
    out->subbin_u = in->subbin_u ? vn_arena_alloc(A, (size_t)m * sizeof(double), 0) : NULL;
    out->abc = in->abc ? vn_arena_alloc(A, (size_t)m * 3 * sizeof(double), 0) : NULL;
    out->k0 = in->k0 ? vn_arena_alloc(A, (size_t)m * sizeof(int64_t), 0) : NULL;
    out->seg_active = in->seg_active ? vn_arena_alloc(A, (size_t)m, 0) : NULL;
    out->data = vn_arena_alloc(A, (size_t)(ndo * m * per_seg) * sizeof(float), 0);
    if (!out->t_mid || (in->subbin_u && !out->subbin_u) || (in->abc && !out->abc) || (in->k0 && !out->k0) ||
        (in->seg_active && !out->seg_active) || !out->data)
        return VN_ENOMEM;
#pragma omp parallel for num_threads(nthr) schedule(static) if (m * ndo * per_seg > 65536 && nthr > 1)
    for (int64_t i = 0; i < m; i++) {
        int32_t s = sel[i];
        out->t_mid[i] = in->t_mid[s];
        if (out->subbin_u) out->subbin_u[i] = in->subbin_u[s];
        if (out->abc) memcpy(out->abc + 3 * i, in->abc + 3 * (int64_t)s, 3 * sizeof(double));
        if (out->k0) out->k0[i] = in->k0[s];
        if (out->seg_active) out->seg_active[i] = in->seg_active[s];
        for (int32_t d = 0; d < ndo; d++)
            memcpy(out->data + ((int64_t)d * m + i) * per_seg, in->data + ((int64_t)d * in->n_seg + s) * per_seg,
                   (size_t)per_seg * sizeof(float));
    }
    return VN_OK;
}

vn_status vn_x_stage_view(const vn_plan *p, const vn_stage_spec *S, const vn_segspectra *in, vn_arena *A,
                          vn_segspectra *out) {
    return stage_view(p, S, in, A, 1, out);
}

/* Baseband frequency-clustered, per-template (fd, fdd) lazy spectra evaluation for real primitives.
 * Sorts templates by baseband midpoint bin k0 so each sub-batch covers a compact frequency span
 * and bounded unique (fd + fdd * t_mid[s], fdd) drift columns, guaranteeing bounded memory while
 * demodulating every template at its exact spin-down track in baseband relative to bs->f_het. */
typedef struct {
    int64_t k0;
    double fd;
    double fdd;
    int64_t idx;
} lazy_tpl_key;

static int cmp_lazy_tpl_key(const void *a, const void *b) {
    const lazy_tpl_key *x = (const lazy_tpl_key *)a;
    const lazy_tpl_key *y = (const lazy_tpl_key *)b;
    if (x->k0 != y->k0) return (x->k0 > y->k0) - (x->k0 < y->k0);
    if (x->fdd != y->fdd) return (x->fdd > y->fdd) - (x->fdd < y->fdd);
    if (x->fd != y->fd) return (x->fd > y->fd) - (x->fd < y->fd);
    return (x->idx > y->idx) - (x->idx < y->idx);
}

typedef struct {
    double fd;
    double fdd;
} lazy_col_key;

static int cmp_lazy_col_key(const void *a, const void *b) {
    const lazy_col_key *x = (const lazy_col_key *)a;
    const lazy_col_key *y = (const lazy_col_key *)b;
    if (x->fdd != y->fdd) return (x->fdd > y->fdd) - (x->fdd < y->fdd);
    if (x->fd != y->fd) return (x->fd > y->fd) - (x->fd < y->fd);
    return 0;
}

static int32_t find_lazy_col(const lazy_col_key *cols, int32_t n_cols, double fd, double fdd) {
    int32_t lo = 0, hi = n_cols;
    while (lo < hi) {
        int32_t mid = lo + (hi - lo) / 2;
        if (cols[mid].fdd < fdd || (cols[mid].fdd == fdd && cols[mid].fd < fd)) lo = mid + 1;
        else hi = mid;
    }
    return lo < n_cols ? lo : (n_cols - 1);
}

static int cmp_lazy_tpl_col(const void *a, const void *b) {
    const lazy_tpl_key *x = (const lazy_tpl_key *)a;
    const lazy_tpl_key *y = (const lazy_tpl_key *)b;
    if (x->fdd != y->fdd) return (x->fdd > y->fdd) - (x->fdd < y->fdd);
    if (x->fd != y->fd) return (x->fd > y->fd) - (x->fd < y->fd);
    if (x->k0 != y->k0) return (x->k0 > y->k0) - (x->k0 < y->k0);
    return (x->idx > y->idx) - (x->idx < y->idx);
}

static vn_status eval_lazy_batch(const exec_ctx *X, const vn_stage_spec *S, const vn_spectra_spec *SS,
                                 const vn_templates *tpl, float *stat, vn_arena *ta, vn_counters *tc) {
    if (!(X->bs->dt > 0.0) || X->bs->n_samp < 1) return VN_EINVAL;
    int32_t got = vn_spectra_segments(SS, X->bs, NULL, 0);
    if (got < 1) return VN_EINVAL;
    const int64_t nseg = got;
    double *tm = vn_arena_alloc(ta, (size_t)nseg * sizeof *tm, 0);
    lazy_tpl_key *ord = vn_arena_alloc(ta, (size_t)tpl->n * sizeof *ord, 0);
    if (!tm || !ord) return VN_ENOMEM;
    if (vn_spectra_segments(SS, X->bs, tm, got) != got) return VN_EINVAL;

    const double scale = (double)SS->P * SS->T_seg;
    /* End-to-end baseband convention: tpl->lam[0] is offset from geom->f_c; shift to bs->f_het (0 in standard runs). */
    const double f_shift = X->geom->f_c - X->bs->f_het;
    const double t_ref = tm[nseg / 2];
    for (int64_t j = 0; j < tpl->n; j++) {
        double f = tpl->lam[0][j] + f_shift;
        double fd = tpl->lam[1][j];
        double fdd = tpl->lam[2][j];
        double f_mid = f + fd * t_ref + 0.5 * fdd * t_ref * t_ref;
        ord[j].k0 = (int64_t)floor(f_mid * scale + 0.5);
        ord[j].fd = fd;
        ord[j].fdd = fdd;
        ord[j].idx = j;
    }
    qsort(ord, (size_t)tpl->n, sizeof *ord, cmp_lazy_tpl_key);

    const int64_t MAX_SUB_BINS = 4096;
    const int32_t MAX_SUB_COLS = 256;
    const int32_t MAX_MERGE_COLS = 64; /* 4 full GPU quad16 / 8 CPU KGRP=8 groups; keeps combine_list col lookup O(1)-fast */
    const int64_t MAX_SUB_TPL = 65536;
    const size_t elem_bytes = (SS->emit == VN_EMIT_COMPLEX) ? (4u * sizeof(float)) : sizeof(float);
    size_t max_sub_bytes = (size_t)(8ULL << 20); /* 8 MiB dense staging cap (below 16 MiB mmap threshold) */
    const char *mb_env = getenv("VERNIER_LAZY_ISLAND_MAX_MB");
    if (mb_env && mb_env[0]) {
        double mbv = atof(mb_env);
        if (mbv >= 1.0 && mbv <= 512.0) max_sub_bytes = (size_t)(mbv * 1048576.0);
    }
    const char *ib_env = getenv("VERNIER_LAZY_ISLAND_BATCH");
    const int allow_island_batch = (SS->kind == VN_SPEC_ZOOM && !(ib_env && atoi(ib_env) == 0)) ? 1 : 0;
    const int lock_xfft = X->in_tile_pool && S->combine.kind == VN_COMB_COH_SEGCOMB &&
                          S->combine.variant == VN_VAR_XFFT;

    /* O(1) generation-stamped 512-slot hash sets for fast island merging (zero O(N^2) scans, zero per-island memset). */
    enum { LAZY_HT_SZ = 512, LAZY_HT_MASK = 511 };
    double ht_b_fd[LAZY_HT_SZ], ht_b_fdd[LAZY_HT_SZ];   uint32_t ht_b_gen[LAZY_HT_SZ];   /* batch base (fd,fdd) */
    double ht_c_fd[LAZY_HT_SZ], ht_c_fdd[LAZY_HT_SZ];   uint32_t ht_c_gen[LAZY_HT_SZ];   /* batch cols (fds,fdd) */
    double ht_nb_fd[LAZY_HT_SZ], ht_nb_fdd[LAZY_HT_SZ]; uint32_t ht_nb_gen[LAZY_HT_SZ];  /* next island base */
    double ht_nc_fd[LAZY_HT_SZ], ht_nc_fdd[LAZY_HT_SZ]; uint32_t ht_nc_gen[LAZY_HT_SZ];  /* next island cols */
    lazy_col_key next_cols[64];
    lazy_col_key next_base[64];
    memset(ht_b_gen, 0, sizeof ht_b_gen);
    memset(ht_c_gen, 0, sizeof ht_c_gen);
    memset(ht_nb_gen, 0, sizeof ht_nb_gen);
    memset(ht_nc_gen, 0, sizeof ht_nc_gen);
    uint32_t gen_b = 0, gen_n = 0;

#define LAZY_HT_HASH(a_, b_, out_) do { \
    double da_ = ((a_) == 0.0) ? 0.0 : (a_); \
    double db_ = ((b_) == 0.0) ? 0.0 : (b_); \
    uint64_t ua_, ub_; \
    memcpy(&ua_, &da_, 8); memcpy(&ub_, &db_, 8); \
    uint64_t h_ = (ua_ * 0x9E3779B97F4A7C15ULL) ^ (ub_ * 0xBF58476D1CE4E5B9ULL); \
    h_ ^= h_ >> 30; h_ *= 0xBF58476D1CE4E5B9ULL; h_ ^= h_ >> 27; \
    (out_) = (uint32_t)h_ & (uint32_t)LAZY_HT_MASK; \
} while (0)

    /* Outer loop: carve compact frequency islands (<= MAX_SUB_BINS wide). For VN_SPEC_ZOOM, merge consecutive
     * islands whose (fd + fdd*t_mid, fdd) columns are disjoint and whose dense buffer stays <= max_sub_bytes:
     * every (seg, col) request keeps its exact [bin_lo, bin_hi] (bit-identical on CPU, ROUNDING on GPU) while
     * letting CPU zoom_lazy_fast (ZOOM_KGRP=8) and GPU k_zoom_boxcar_fstat_smem_quad16 (B=16, multi-group)
     * share bandseries reads across merged islands instead of scanning once per isolated survivor. */
    for (int64_t i0 = 0; i0 < tpl->n; ) {
        int64_t i1 = i0 + 1;
        while (i1 < tpl->n && (ord[i1].k0 - ord[i0].k0) <= MAX_SUB_BINS) i1++;

        if (allow_island_batch && i1 < tpl->n && (i1 - i0) <= MAX_SUB_TPL) {
            if (++gen_b == 0) {
                memset(ht_b_gen, 0, sizeof ht_b_gen);
                memset(ht_c_gen, 0, sizeof ht_c_gen);
                gen_b = 1;
            }
            int32_t batch_n_cols = 0;
            int64_t batch_n_base = 0;
            int64_t seg_min_k = INT64_MAX, seg_max_k = INT64_MIN;
            int can_merge = 1;

            for (int64_t j = i0; j < i1 && can_merge; j++) {
                double f = tpl->lam[0][ord[j].idx] + f_shift;
                double fd = ord[j].fd, fdd = ord[j].fdd;
                uint32_t slot;
                LAZY_HT_HASH(fd, fdd, slot);
                int seen_base = 0;
                while (ht_b_gen[slot] == gen_b) {
                    if (ht_b_fd[slot] == fd && ht_b_fdd[slot] == fdd) { seen_base = 1; break; }
                    slot = (slot + 1u) & (uint32_t)LAZY_HT_MASK;
                }
                if (!seen_base) {
                    batch_n_base++;
                    if (batch_n_base * nseg > (int64_t)MAX_MERGE_COLS) { can_merge = 0; break; }
                    ht_b_gen[slot] = gen_b; ht_b_fd[slot] = fd; ht_b_fdd[slot] = fdd;
                    for (int64_t sg = 0; sg < nseg; sg++) {
                        double fds = fd + fdd * tm[sg];
                        uint32_t cs;
                        LAZY_HT_HASH(fds, fdd, cs);
                        int dup = 0;
                        while (ht_c_gen[cs] == gen_b) {
                            if (ht_c_fd[cs] == fds && ht_c_fdd[cs] == fdd) { dup = 1; break; }
                            cs = (cs + 1u) & (uint32_t)LAZY_HT_MASK;
                        }
                        if (!dup) {
                            if (batch_n_cols >= MAX_MERGE_COLS) { can_merge = 0; break; }
                            ht_c_gen[cs] = gen_b; ht_c_fd[cs] = fds; ht_c_fdd[cs] = fdd;
                            batch_n_cols++;
                        }
                    }
                }
                for (int64_t sg = 0; sg < nseg; sg++) {
                    double t = tm[sg];
                    double nu = f + fd * t + 0.5 * fdd * t * t;
                    int64_t kb_lo = (int64_t)floor(nu * scale) - 2 - SS->pad_bins;
                    int64_t kb_hi = (int64_t)ceil(nu * scale) + 3 + SS->pad_bins;
                    if (kb_lo < seg_min_k) seg_min_k = kb_lo;
                    if (kb_hi > seg_max_k) seg_max_k = kb_hi;
                }
            }

            while (can_merge && i1 < tpl->n) {
                int64_t e_next = i1 + 1;
                while (e_next < tpl->n && (ord[e_next].k0 - ord[i1].k0) <= MAX_SUB_BINS) e_next++;
                if ((e_next - i0) > MAX_SUB_TPL) break;

                if (++gen_n == 0) {
                    memset(ht_nb_gen, 0, sizeof ht_nb_gen);
                    memset(ht_nc_gen, 0, sizeof ht_nc_gen);
                    gen_n = 1;
                }
                int32_t next_n_cols = 0;
                int32_t next_n_base = 0;
                int64_t cand_min_k = seg_min_k, cand_max_k = seg_max_k;
                int ok_next = 1;

                for (int64_t j = i1; j < e_next && ok_next; j++) {
                    double f = tpl->lam[0][ord[j].idx] + f_shift;
                    double fd = ord[j].fd, fdd = ord[j].fdd;
                    uint32_t slot;
                    LAZY_HT_HASH(fd, fdd, slot);
                    int seen_base = 0;
                    while (ht_nb_gen[slot] == gen_n) {
                        if (ht_nb_fd[slot] == fd && ht_nb_fdd[slot] == fdd) { seen_base = 1; break; }
                        slot = (slot + 1u) & (uint32_t)LAZY_HT_MASK;
                    }
                    if (!seen_base) {
                        if ((batch_n_base + (int64_t)next_n_base + 1) * nseg > (int64_t)MAX_MERGE_COLS) { ok_next = 0; break; }
                        ht_nb_gen[slot] = gen_n; ht_nb_fd[slot] = fd; ht_nb_fdd[slot] = fdd;
                        next_base[next_n_base].fd = fd; next_base[next_n_base].fdd = fdd;
                        next_n_base++;
                        for (int64_t sg = 0; sg < nseg; sg++) {
                            double fds = fd + fdd * tm[sg];
                            uint32_t cs;
                            LAZY_HT_HASH(fds, fdd, cs);
                            /* Disjointness guard: reject merge if any column collides with prior islands. */
                            uint32_t bcs = cs;
                            while (ht_c_gen[bcs] == gen_b) {
                                if (ht_c_fd[bcs] == fds && ht_c_fdd[bcs] == fdd) { ok_next = 0; break; }
                                bcs = (bcs + 1u) & (uint32_t)LAZY_HT_MASK;
                            }
                            if (!ok_next) break;
                            int dup = 0;
                            while (ht_nc_gen[cs] == gen_n) {
                                if (ht_nc_fd[cs] == fds && ht_nc_fdd[cs] == fdd) { dup = 1; break; }
                                cs = (cs + 1u) & (uint32_t)LAZY_HT_MASK;
                            }
                            if (!dup) {
                                if (batch_n_cols + next_n_cols >= MAX_MERGE_COLS) { ok_next = 0; break; }
                                ht_nc_gen[cs] = gen_n; ht_nc_fd[cs] = fds; ht_nc_fdd[cs] = fdd;
                                next_cols[next_n_cols].fd = fds; next_cols[next_n_cols].fdd = fdd;
                                next_n_cols++;
                            }
                        }
                    }
                    for (int64_t sg = 0; sg < nseg; sg++) {
                        double t = tm[sg];
                        double nu = f + fd * t + 0.5 * fdd * t * t;
                        int64_t kb_lo = (int64_t)floor(nu * scale) - 2 - SS->pad_bins;
                        int64_t kb_hi = (int64_t)ceil(nu * scale) + 3 + SS->pad_bins;
                        if (kb_lo < cand_min_k) cand_min_k = kb_lo;
                        if (kb_hi > cand_max_k) cand_max_k = kb_hi;
                    }
                }
                if (!ok_next) break;

                int64_t span = (cand_max_k > cand_min_k) ? (cand_max_k - cand_min_k) : 1;
                int64_t row_est = span + 2 * (int64_t)SS->pad_bins + 32;
                int32_t tot_cols = batch_n_cols + next_n_cols;
                double est_bytes_d = (double)nseg * (double)tot_cols * (double)row_est * (double)elem_bytes;
                if (est_bytes_d > (double)max_sub_bytes) break;

                for (int32_t c = 0; c < next_n_base; c++) {
                    uint32_t bs_s;
                    LAZY_HT_HASH(next_base[c].fd, next_base[c].fdd, bs_s);
                    while (ht_b_gen[bs_s] == gen_b) bs_s = (bs_s + 1u) & (uint32_t)LAZY_HT_MASK;
                    ht_b_gen[bs_s] = gen_b; ht_b_fd[bs_s] = next_base[c].fd; ht_b_fdd[bs_s] = next_base[c].fdd;
                }
                for (int32_t c = 0; c < next_n_cols; c++) {
                    uint32_t cs_s;
                    LAZY_HT_HASH(next_cols[c].fd, next_cols[c].fdd, cs_s);
                    while (ht_c_gen[cs_s] == gen_b) cs_s = (cs_s + 1u) & (uint32_t)LAZY_HT_MASK;
                    ht_c_gen[cs_s] = gen_b; ht_c_fd[cs_s] = next_cols[c].fd; ht_c_fdd[cs_s] = next_cols[c].fdd;
                }
                batch_n_cols += next_n_cols;
                batch_n_base += next_n_base;
                seg_min_k = cand_min_k;
                seg_max_k = cand_max_k;
                i1 = e_next;
            }
        }
#undef LAZY_HT_HASH

        /* Re-sort this frequency island by (fdd, fd, k0) so every unique (fd, fdd) column is computed ONCE
         * across all frequency bins in the island instead of being split across k0 sub-batches. */
        qsort(ord + i0, (size_t)(i1 - i0), sizeof *ord, cmp_lazy_tpl_col);

        for (int64_t p0 = i0; p0 < i1; ) {
            /* Advance p1 across complete (fdd, fd) groups up to MAX_SUB_COLS columns / MAX_SUB_TPL templates. */
            int64_t p1 = p0;
            int64_t n_base = 0;
            while (p1 < i1) {
                double g_fd = ord[p1].fd, g_fdd = ord[p1].fdd;
                int64_t g_end = p1 + 1;
                while (g_end < i1 && ord[g_end].fd == g_fd && ord[g_end].fdd == g_fdd) g_end++;
                if (n_base > 0 && ((n_base + 1) * nseg > (int64_t)MAX_SUB_COLS || (g_end - p0) > MAX_SUB_TPL)) {
                    break;
                }
                n_base++;
                p1 = g_end;
            }

            size_t sub_mk = vn_arena_mark(ta);
            const int64_t sub_n = p1 - p0;
            int64_t raw_n = n_base * nseg;
            lazy_col_key *ucols = vn_arena_alloc(ta, (size_t)raw_n * sizeof *ucols, 0);
            if (!ucols) return VN_ENOMEM;
            int64_t w = 0;
            for (int64_t r = p0; r < p1; ) {
                double g_fd = ord[r].fd, g_fdd = ord[r].fdd;
                for (int64_t sg = 0; sg < nseg; sg++) {
                    ucols[w].fd = g_fd + g_fdd * tm[sg];
                    ucols[w].fdd = g_fdd;
                    w++;
                }
                while (r < p1 && ord[r].fd == g_fd && ord[r].fdd == g_fdd) r++;
            }
            qsort(ucols, (size_t)raw_n, sizeof *ucols, cmp_lazy_col_key);
            int32_t n_cols = 0;
            for (int64_t r = 0; r < raw_n; r++) {
                if (n_cols == 0 || ucols[r].fd != ucols[n_cols - 1].fd || ucols[r].fdd != ucols[n_cols - 1].fdd) {
                    ucols[n_cols++] = ucols[r];
                }
            }

            double *col_fd = vn_arena_alloc(ta, (size_t)n_cols * sizeof *col_fd, 0);
            double *col_fdd = vn_arena_alloc(ta, (size_t)n_cols * sizeof *col_fdd, 0);
            int64_t *blo = vn_arena_alloc(ta, (size_t)(nseg * (int64_t)n_cols) * sizeof *blo, 0);
            int64_t *bhi = vn_arena_alloc(ta, (size_t)(nseg * (int64_t)n_cols) * sizeof *bhi, 0);
            vn_spectra_request *rq = vn_arena_alloc(ta, (size_t)(nseg * (int64_t)n_cols) * sizeof *rq, 0);
            double *sub_l0 = vn_arena_alloc(ta, (size_t)sub_n * sizeof *sub_l0, 0);
            double *sub_l1 = vn_arena_alloc(ta, (size_t)sub_n * sizeof *sub_l1, 0);
            double *sub_l2 = vn_arena_alloc(ta, (size_t)sub_n * sizeof *sub_l2, 0);
            float *sub_stat = vn_arena_alloc(ta, (size_t)sub_n * sizeof *sub_stat, 0);
            if (!col_fd || !col_fdd || !blo || !bhi || !rq || !sub_l0 || !sub_l1 || !sub_l2 || !sub_stat) {
                return VN_ENOMEM;
            }

            for (int32_t c = 0; c < n_cols; c++) {
                col_fd[c] = ucols[c].fd;
                col_fdd[c] = ucols[c].fdd;
            }
            for (int64_t i = 0; i < nseg * (int64_t)n_cols; i++) {
                blo[i] = INT64_MAX;
                bhi[i] = INT64_MIN;
            }

            for (int64_t r = 0; r < sub_n; r++) {
                int64_t j = ord[p0 + r].idx;
                double f = tpl->lam[0][j] + f_shift;
                double fd = tpl->lam[1][j];
                double fdd = tpl->lam[2][j];
                sub_l0[r] = f;
                sub_l1[r] = fd;
                sub_l2[r] = fdd;
                for (int64_t sg = 0; sg < nseg; sg++) {
                    double t = tm[sg];
                    double fds = fd + fdd * t;
                    int32_t cl = find_lazy_col(ucols, n_cols, fds, fdd);
                    double nu = f + fd * t + 0.5 * fdd * t * t;
                    int64_t kb_lo = (int64_t)floor(nu * scale) - 2 - SS->pad_bins;
                    int64_t kb_hi = (int64_t)ceil(nu * scale) + 3 + SS->pad_bins;
                    int64_t cell = sg * (int64_t)n_cols + (int64_t)cl;
                    if (kb_lo < blo[cell]) blo[cell] = kb_lo;
                    if (kb_hi > bhi[cell]) bhi[cell] = kb_hi;
                }
            }

            int64_t nreq = 0;
            for (int64_t sg = 0; sg < nseg; sg++) {
                for (int32_t cl = 0; cl < n_cols; cl++) {
                    int64_t cell = sg * (int64_t)n_cols + (int64_t)cl;
                    if (blo[cell] < bhi[cell]) {
                        rq[nreq].seg = (int32_t)sg;
                        rq[nreq].col = cl;
                        rq[nreq].bin_lo = blo[cell];
                        rq[nreq].bin_hi = bhi[cell];
                        nreq++;
                    }
                }
            }

            vn_segspectra lsp;
            memset(&lsp, 0, sizeof lsp);
            double t0 = vn_x_now_ns();
            vn_status s = vn_x_spectra_lazy_cols(SS, X->bs, X->geom, rq, nreq, col_fd, col_fdd, n_cols, ta, &lsp, tc);
            double dt_sp = vn_x_now_ns() - t0;
            tc->ns[VN_P_SPECTRA] += dt_sp;
            if (X->dev && X->dev->on_lazy_spectra_done) X->dev->on_lazy_spectra_done(X->dev_ctx, &lsp, dt_sp);
            if (s != VN_OK) {
                if (X->dev && X->dev->evict_spectra && lsp.data) X->dev->evict_spectra(X->dev_ctx, &lsp);
                return s;
            }

            vn_templates sub_tpl;
            memset(&sub_tpl, 0, sizeof sub_tpl);
            sub_tpl.n = sub_n;
            sub_tpl.cap = sub_n;
            sub_tpl.lam[0] = sub_l0;
            sub_tpl.lam[1] = sub_l1;
            sub_tpl.lam[2] = sub_l2;

            t0 = vn_x_now_ns();
            if (lock_xfft) vn_x_fftw_lock();
            s = X->P->combine_list(&S->combine, &lsp, &sub_tpl, sub_stat, tc);
            if (lock_xfft) vn_x_fftw_unlock();
            double dt_cb = vn_x_now_ns() - t0;
            tc->ns[VN_P_COMBINE_LIST] += dt_cb;
            if (X->dev && X->dev->on_combine_list_done) X->dev->on_combine_list_done(X->dev_ctx, &lsp, sub_n, 1, dt_cb);
            if (X->dev && X->dev->evict_spectra && lsp.data) X->dev->evict_spectra(X->dev_ctx, &lsp);
            if (s != VN_OK) return s;

            for (int64_t r = 0; r < sub_n; r++) stat[ord[p0 + r].idx] = sub_stat[r];

            vn_arena_release(ta, sub_mk);
            p0 = p1;
        }
        i0 = i1;
    }
    return VN_OK;
}

static vn_status children_stage(exec_ctx *X, int k, const vn_bank_tile *bank, const vn_segspectra *sp_full,
                                const vn_survivors *parents, vn_survivors *out, vn_counters *C, vn_conformance *cf) {
    const vn_plan *p = X->p;
    const vn_stage_spec *S = &p->stages[k], *prev = &p->stages[k - 1];
    const vn_spectra_spec *SS = &p->spectra[S->spectra];
    int lazy = SS->lazy && !sp_full;
    int64_t np = parents->t.n;
    int64_t m = S->bank.m_max > 0 ? S->bank.m_max : 64;
    int64_t bp = VN_X_CHILD_TARGET / m;
    if (bp < 1) bp = 1;
    if (bp > VN_X_MAX_BATCH) bp = VN_X_MAX_BATCH;
    int64_t nb = (np + bp - 1) / bp;
    cf->evaluated[k] = 0;
    cf->max_children[k] = 0;
    X->stage_extra_peak = 0;
    if (nb == 0) return vn_survivors_alloc(X->A, 0, k, out);

    /* Device-resident children path: device produces per-batch survivor stashes, then shared
     * conformance accounting and merge_stashes() run ONCE here in exec.c. */
    if (X->dev && X->dev->children_batches && !lazy && sp_full != NULL) {
        vn_x_stash *dsts = NULL;
        int64_t dnb = 0, dev_ev = 0, dev_mx = 0;
        size_t d_stash_bytes = 0;
        vn_status dst = X->dev->children_batches(X->dev_ctx, p, X->geom, k, bank, sp_full, parents, C,
                                                 &dsts, &dnb, &dev_ev, &dev_mx, &d_stash_bytes);
        if (dst != VN_ENOTIMPL) {
            if (dst == VN_OK) {
                cf->evaluated[k] = dev_ev;
                cf->max_children[k] = dev_mx;
                if (S->bank.m_max > 0 && dev_mx > S->bank.m_max) {
                    dst = VN_ECONFORM;
                } else {
                    int xfft_tol = (S->combine.kind == VN_COMB_COH_SEGCOMB && S->combine.variant == VN_VAR_XFFT);
                    dst = merge_stashes(X->P, dsts, dnb, k, xfft_tol, X->A, d_stash_bytes, &X->stage_extra_peak, out);
                }
            }
            if (dsts) {
                for (int64_t b = 0; b < dnb; b++) free(dsts[b].mem);
                free(dsts);
            }
            return dst;
        }
    }

    vn_status st = VN_OK;
    vn_x_stash *sts = calloc((size_t)nb, sizeof *sts);
    vn_status *bst = calloc((size_t)nb, sizeof *bst);
    int64_t *bmax = calloc((size_t)nb, sizeof *bmax), *beval = calloc((size_t)nb, sizeof *beval);
    int nth = X->nthr < nb ? X->nthr : (int)nb;
    if (nth < 1) nth = 1;
    vn_arena **TA = calloc((size_t)nth, sizeof *TA);
    vn_counters *TC = calloc((size_t)nth, sizeof *TC);
    size_t *tpeak = calloc((size_t)nth, sizeof *tpeak);
    int *warmed = calloc((size_t)nth, sizeof *warmed);
    if (!sts || !bst || !bmax || !beval || !TA || !TC || !tpeak || !warmed) { st = VN_ENOMEM; goto out; }
    size_t tlim = 0, stash_lim = 0;
    if (X->limit) {
        size_t used = X->live_other + vn_arena_used(X->A);
        size_t avail = X->limit > used ? X->limit - used : 0;
        tlim = avail / (2 * (size_t)nth);
        stash_lim = avail / 2;
        if (tlim == 0) { st = VN_ENOMEM; goto out; }
    }
    for (int t = 0; t < nth; t++)
        if (vn_arena_create(tlim, &TA[t]) != VN_OK) { st = VN_ENOMEM; goto out; }
    size_t stash_bytes = 0, stash_peak = 0;
    int abort_flag = 0;
    const float x = S->select.x;
    vn__region reg_tf;
    const int have_reg_tf = (k == p->n_stages - 1 && X->P == &vn_x_prims_real &&
                             vn__region_make(bank, &p->box, X->geom, 1, &reg_tf) == VN_OK);

#pragma omp parallel for num_threads(nth) schedule(dynamic, 1) if (nth > 1 && nb > 1)
    for (int64_t b = 0; b < nb; b++) {
        int abrt;
#pragma omp atomic read
        abrt = abort_flag;
        if (abrt) continue;
        vn_prec_thread_init();
        int tid = omp_get_thread_num();
        vn_arena *ta = TA[tid];
        vn_counters *tc = &TC[tid];
        int64_t i0 = b * bp, i1 = i0 + bp < np ? i0 + bp : np;
        size_t mk = vn_arena_mark(ta);
        vn_templates tpl;
        memset(&tpl, 0, sizeof tpl);
        vn_status s;
        double ch_ns_prev = tc->ns[VN_P_CHILDREN];
        double t0 = vn_x_now_ns();
        int64_t mx_un = 0;
        s = X->P->children(S, bank, prev, parents, i0, i1, &p->box, X->geom, ta, &tpl, tc, &mx_un);
        if (s == VN_OK && k == p->n_stages - 1 && tpl.n > 0) {
            /* I5: final-stage children are clipped with the tile faces (the owning tile keeps a child), so no final
             * template is reported by two tiles */
            int64_t w = 0;
            for (int64_t j = 0; j < tpl.n; j++) {
                int inside = 0;
                if (have_reg_tf) {
                    int32_t c3 = tpl.c[3] ? tpl.c[3][j] : 0;
                    if (c3 == 0) {
                        int64_t Npt[3] = {
                            (int64_t)(tpl.c[0] ? tpl.c[0][j] : 0) + reg_tf.nt[0],
                            (int64_t)(tpl.c[1] ? tpl.c[1][j] : 0) + reg_tf.nt[1],
                            (int64_t)(tpl.c[2] ? tpl.c[2][j] : 0) + reg_tf.nt[2],
                        };
                        inside = vn__region_contains(bank, &reg_tf, Npt);
                    }
                } else {
                    int32_t c[VN_NDIM];
                    for (int d = 0; d < VN_NDIM; d++) c[d] = tpl.c[d] ? tpl.c[d][j] : 0;
                    inside = X->P->bank_contains(bank, &p->box, X->geom, c, 1);
                }
                if (!inside) continue;
                if (w != j) {
                    for (int d = 0; d < VN_NDIM; d++)
                        if (tpl.c[d]) tpl.c[d][w] = tpl.c[d][j];
                    for (int d = 0; d < VN_NPHYS; d++)
                        if (tpl.lam[d]) tpl.lam[d][w] = tpl.lam[d][j];
                    tpl.parent[w] = tpl.parent[j];
                    if (tpl.shift_id) tpl.shift_id[w] = tpl.shift_id[j];
                }
                w++;
            }
            tpl.n = w;
        }
        double dt_ch = vn_x_now_ns() - t0;
        /* Avoid double-counting: vn_children_box already added to tc->ns[VN_P_CHILDREN]. */
        tc->ns[VN_P_CHILDREN] = ch_ns_prev + dt_ch;
        if (X->dev && X->dev->on_children_time) X->dev->on_children_time(X->dev_ctx, dt_ch);
        int32_t *per = NULL;
        if (s == VN_OK && tpl.n > 0) {
            per = vn_arena_alloc(ta, (size_t)(i1 - i0) * sizeof *per, 0);
            if (!per) s = VN_ENOMEM;
        }
        if (s == VN_OK) {
            int64_t mx = 0;
            if (tpl.n > 0) {
                memset(per, 0, (size_t)(i1 - i0) * sizeof *per);
                for (int64_t j = 0; j < tpl.n; j++) {
                    int64_t q = tpl.parent[j] - i0;
                    if (q < 0 || q >= i1 - i0) { s = VN_EINTERNAL; break; }
                    if (++per[q] > mx) mx = per[q];
                }
            }
            if (mx_un > mx) mx = mx_un; /* the m_max conformance number counts children before the box clip */
            bmax[b] = mx;
            beval[b] = tpl.n;
            if (s == VN_OK && S->bank.m_max > 0 && mx > S->bank.m_max) s = VN_ECONFORM;
        }
        const vn_segspectra *use = sp_full;
        vn_segspectra lsp;
        float *stat = NULL;
        int lazy_combined = 0;
        if (s == VN_OK && tpl.n > 0) {
            stat = vn_arena_alloc(ta, (size_t)tpl.n * sizeof *stat, 0);
            if (!stat) s = VN_ENOMEM;
        }
        if (s == VN_OK && lazy && tpl.n > 0) {
            if (X->P == &vn_x_prims_real) {
                s = eval_lazy_batch(X, S, SS, &tpl, stat, ta, tc);
                lazy_combined = 1;
            } else {
                /* Mock path: one request per (segment, column), baseband bins relative to f_het. */
                double scale = SS->P * SS->T_seg;
                int32_t ncol = SS->n_col_fd * SS->n_col_fdd;
                int64_t nseg = SS->n_seg > 0 ? SS->n_seg : 1;
                double *tm = vn_arena_alloc(ta, (size_t)nseg * sizeof *tm, 0);
                if (!tm) s = VN_ENOMEM;
                else for (int64_t sg = 0; sg < nseg; sg++) tm[sg] = 0.0;
                int64_t nreq = nseg * ncol;
                vn_spectra_request *rq = s == VN_OK ? vn_arena_alloc(ta, (size_t)(nreq > 0 ? nreq : 1) * sizeof *rq, 0)
                                                    : NULL;
                if (s == VN_OK && !rq) s = VN_ENOMEM;
                if (s == VN_OK) {
                    for (int64_t sg = 0; sg < nseg; sg++) {
                        double t = tm[sg], lo = INFINITY, hi = -INFINITY;
                        for (int64_t j = 0; j < tpl.n; j++) {
                            double f = tpl.lam[0][j] + tpl.lam[1][j] * t + 0.5 * tpl.lam[2][j] * t * t;
                            if (f < lo) lo = f;
                            if (f > hi) hi = f;
                        }
                        int64_t blo = (int64_t)floor(lo * scale) - 2 - SS->pad_bins;
                        int64_t bhi = (int64_t)ceil(hi * scale) + 3 + SS->pad_bins;
                        for (int32_t cl = 0; cl < ncol; cl++) {
                            vn_spectra_request *r = &rq[sg * ncol + cl];
                            r->seg = (int32_t)sg;
                            r->col = cl;
                            r->bin_lo = blo;
                            r->bin_hi = bhi;
                        }
                    }
                    memset(&lsp, 0, sizeof lsp);
                    t0 = vn_x_now_ns();
                    s = X->P->spectra_lazy(SS, X->bs, X->geom, rq, nreq, ta, &lsp, tc);
                    tc->ns[VN_P_SPECTRA] += vn_x_now_ns() - t0;
                    use = &lsp;
                }
            }
        }
        if (s == VN_OK && tpl.n > 0 && !lazy_combined) {
            t0 = vn_x_now_ns();
            int lock_xfft = X->in_tile_pool && S->combine.kind == VN_COMB_COH_SEGCOMB &&
                            S->combine.variant == VN_VAR_XFFT;
            if (lock_xfft) vn_x_fftw_lock();
            s = X->P->combine_list(&S->combine, use, &tpl, stat, tc);
            if (lock_xfft) vn_x_fftw_unlock();
            double dt_cb = vn_x_now_ns() - t0;
            tc->ns[VN_P_COMBINE_LIST] += dt_cb;
            if (X->dev && X->dev->on_combine_list_done) X->dev->on_combine_list_done(X->dev_ctx, use, tpl.n, 0, dt_cb);
        }
        if (s == VN_OK && tpl.n > 0) {
            int64_t npass = 0;
            for (int64_t j = 0; j < tpl.n; j++) npass += VN_PASSES(stat[j], x);
            if (npass > 0) {
                s = stash_alloc(&sts[b], npass);
                if (s == VN_OK) {
                    int over = 0;
#pragma omp critical(vn_x_stash)
                    {
                        stash_bytes += sts[b].bytes;
                        if (stash_bytes > stash_peak) stash_peak = stash_bytes;
                        over = stash_lim && stash_bytes > stash_lim;
                    }
                    if (over) s = VN_ENOMEM;
                }
                if (s == VN_OK) {
                    vn_x_stash *o = &sts[b];
                    int64_t w = 0;
                    for (int64_t j = 0; j < tpl.n; j++) {
                        if (!VN_PASSES(stat[j], x)) continue;
                        for (int d = 0; d < VN_NDIM; d++) o->c[d][w] = tpl.c[d] ? tpl.c[d][j] : 0;
                        for (int d = 0; d < VN_NPHYS; d++) o->lam[d][w] = tpl.lam[d] ? tpl.lam[d][j] : 0.0;
                        o->parent[w] = tpl.parent[j];
                        o->shift_id[w] = tpl.shift_id ? tpl.shift_id[j] : 0;
                        o->stat[w] = stat[j];
                        w++;
                    }
                }
            }
        }
        size_t bpk = vn_arena_peak(ta);
        if (bpk > tpeak[tid]) tpeak[tid] = bpk;
        vn_arena_release(ta, mk);
        /* Avoid per-batch mmap/munmap churn on multi-batch heavy stages: retain one chunk-0 sized to first batch peak. */
        if (s == VN_OK && !warmed[tid] && nb > nth && bpk > (1u << 20)) {
            warmed[tid] = 1;
            size_t want = bpk + (bpk >> 3);
            if (tlim && want > tlim) want = tlim;
            vn_arena *na = NULL;
            if (vn_arena_create(tlim, &na) == VN_OK) {
                if (vn_arena_alloc(na, want, 0) != NULL) {
                    vn_arena_release(na, 0);
                    vn_arena_destroy(TA[tid]);
                    TA[tid] = na;
                } else {
                    vn_arena_destroy(na);
                }
            }
        }
        bst[b] = s;
        if (s != VN_OK) {
#pragma omp atomic write
            abort_flag = 1;
        }
    }

    for (int t = 0; t < nth; t++) vn_counters_add(C, &TC[t]);
    for (int64_t b = 0; b < nb; b++)
        if (bst[b] != VN_OK) {
            st = bst[b];
            vn_x_set_error("stage %d, parent batch %lld: %s", k, (long long)b, vn_strerror(st));
            goto out;
        }
    {
        int64_t mx = 0, ev = 0;
        for (int64_t b = 0; b < nb; b++) {
            ev += beval[b];
            if (bmax[b] > mx) mx = bmax[b];
        }
        cf->evaluated[k] = ev;
        cf->max_children[k] = mx;
        size_t tpk = stash_peak;
        for (int t = 0; t < nth; t++) {
            size_t p_t = vn_arena_peak(TA[t]);
            if (p_t > tpeak[t]) tpeak[t] = p_t;
            tpk += tpeak[t];
        }
        X->stage_extra_peak = tpk;
        /* Destroy thread scratch arenas before allocating merged survivors in X->A to lower simultaneous RSS. */
        for (int t = 0; t < nth; t++) {
            vn_arena_destroy(TA[t]);
            TA[t] = NULL;
        }
        int xfft_tol = (S->combine.kind == VN_COMB_COH_SEGCOMB && S->combine.variant == VN_VAR_XFFT);
        st = merge_stashes(X->P, sts, nb, k, xfft_tol, X->A, stash_peak, &X->stage_extra_peak, out);
        if (st != VN_OK) goto out;
    }
out:
    if (sts)
        for (int64_t b = 0; b < nb; b++) free(sts[b].mem);
    if (TA)
        for (int t = 0; t < nth; t++) vn_arena_destroy(TA[t]);
    free(sts);
    free(bst);
    free(bmax);
    free(beval);
    free(TA);
    free(TC);
    free(tpeak);
    free(warmed);
    return st;
}

/* ---- F-stat stream: group-streamed fstat_seg spectra in L3 + streamed COH_SEGCOMB/rec --------------------- */
static int fstat_stream_env_flag(const char *name, int def) {
    const char *e = getenv(name);
    if (!e || !e[0]) return def;
    return strcmp(e, "0") != 0;
}

static size_t fstat_stream_min_bytes(void) {
    const char *e = getenv("VERNIER_FSTAT_STREAM_MIN_MB");
    if (!e || !e[0]) return 64u * 1024u * 1024u;
    long v = strtol(e, NULL, 10);
    if (v <= 0) return 0u;
    return (size_t)v * 1024u * 1024u;
}

static int64_t fstat_stream_env_limit(const char *name, int64_t def) {
    const char *e = getenv(name);
    if (!e || !e[0]) return def;
    long v = strtol(e, NULL, 10);
    return (v <= 0) ? INT64_MAX : (int64_t)v;
}

static int fstat_stream_eligible(const vn_plan *p, int32_t k, int32_t si, const vn_x_dev_ops *dev,
                                 const vn_x_prims *P) {
    if (!fstat_stream_env_flag("VERNIER_FSTAT_STREAM", 1)) return 0;
    if (k <= 0 || P != &vn_x_prims_real || dev != NULL || vn_gpu_is_active_backend()) return 0;
    const vn_stage_spec *S = &p->stages[k];
    const vn_spectra_spec *SS = &p->spectra[si];
    if (SS->kind != VN_SPEC_FSTAT_SEG || SS->emit != VN_EMIT_COMPLEX || SS->lazy || SS->weight_n > 0) return 0;
    if (SS->read_factor > 1.0) return 0;
    /* stack2 review: the streamed fill (fstat_seg.c stream demod: col_fd[c] only) and the stream kernels
     * (fd0 / vn_col_lookup_find) ignore col_fd_u, i.e. they would evaluate a col_shift stage on unshifted columns
     * while its certificate uses the col_avg law of the per-segment random shift: eager path only. */
    if (SS->col_shift != VN_SHIFT_NONE) return 0;
    if (S->combine.kind != VN_COMB_COH_SEGCOMB ||
        (S->combine.variant != VN_VAR_AUTO && S->combine.variant != VN_VAR_SEG_REC))
        return 0;
    if (S->combine.bt_P > 0 || S->combine.stat != 0) return 0;
    if (S->segments.kind == VN_SEGSEL_LIST) return 0;
    if (S->combine.G < 2 || S->combine.N < 1) return 0;
    if (!fstat_stream_env_flag("VERNIER_FSTAT_STREAM_MULTISTAGE", 1) &&
        p->spectra_info[si].last_stage > k)
        return 0;
    return 1;
}

static vn_status fstat_stream_fill_cb(void *fill_ctx, int32_t s_lo, int32_t s_hi,
                                      const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                      const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                      float *blk_data, vn_counters *cnt) {
    return vn_spec_fstat_stream_fill((vn_fstat_stream_ctx *)fill_ctx, s_lo, s_hi,
                                     col_mask, slot_lo, slot_hi, bin_mask_all, bin_mask_words, blk_data, cnt);
}

static vn_status children_stage_fstat_stream(exec_ctx *X, int k, const vn_bank_tile *bank,
                                             const vn_survivors *parents, vn_survivors *out,
                                             vn_counters *C, vn_conformance *cf) {
    const vn_plan *p = X->p;
    const vn_stage_spec *S = &p->stages[k], *prev = &p->stages[k - 1];
    const int32_t si = S->spectra;
    const vn_spectra_spec *SS = &p->spectra[si];
    const int64_t np = parents->t.n;
    const int64_t m = S->bank.m_max > 0 ? S->bank.m_max : 64;
    int64_t bp = VN_X_CHILD_TARGET / m;
    if (bp < 1) bp = 1;
    if (bp > VN_X_MAX_BATCH) bp = VN_X_MAX_BATCH;
    const int64_t nb = (np + bp - 1) / bp;

    cf->evaluated[k] = 0;
    cf->max_children[k] = 0;
    X->stage_extra_peak = 0;

    if (nb == 0) {
        if (fstat_stream_env_flag("VERNIER_FSTAT_STREAM_SKIP_EMPTY", 1))
            return vn_survivors_alloc(X->A, 0, k, out);
        return VN_ENOTIMPL;
    }

    vn_counters C_loc;
    memset(&C_loc, 0, sizeof C_loc);
    vn_arena *A_meta = NULL;
    vn_arena *A_work = NULL;
    vn_fstat_stream_ctx *sctx = NULL;
    vn_x_stash *sts = NULL;
    vn_templates *btpl = NULL;
    int64_t *batch_offs = NULL;
    vn_status st = VN_OK;

    if ((st = vn_arena_create(0, &A_meta)) != VN_OK) goto out;

    vn_segspectra sp_meta;
    memset(&sp_meta, 0, sizeof sp_meta);
    float *blk_data = NULL;
    size_t blk_bytes = 0;
    const int32_t G = S->combine.G > 0 ? S->combine.G : 1;
    vn_rng_stream rs = vn_rng_stream_make(p->seed, (uint32_t)si, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, SS->rng_stream);
    double t_init0 = vn_x_now_ns();
    st = vn_spec_fstat_stream_init(SS, X->bs, X->geom, &rs, A_meta, &sp_meta, G, &sctx, &blk_data, &blk_bytes);
    C_loc.ns[VN_P_SPECTRA] += vn_x_now_ns() - t_init0;
    if (st != VN_OK) goto out;

    const size_t full_cube_bytes = (size_t)sp_meta.n_seg * (size_t)sp_meta.n_col * (size_t)sp_meta.stride * 4u * sizeof(float);
    const size_t min_bytes = fstat_stream_min_bytes();
    const int force_for_limit = (X->limit > 0 &&
                                 (X->live_other + vn_arena_used(X->A) + full_cube_bytes) >= X->limit);
    if (!force_for_limit && (full_cube_bytes < min_bytes || (min_bytes > 0 && blk_bytes >= full_cube_bytes))) {
        st = VN_ENOTIMPL;
        goto out;
    }
    /* Zero-regression multi-stage guard: when provider si is shared with later stages (last_stage > k),
     * streaming only wins when stage k has few parents (so later stages are empty or tiny and avoid
     * recomputing fstat_seg). Overridden automatically when eager would exceed X->limit. */
    const int64_t max_ms_parents = fstat_stream_env_limit("VERNIER_FSTAT_STREAM_MAX_MS_PARENTS", 128);
    if (!force_for_limit && p->spectra_info[si].last_stage > k && np > max_ms_parents) {
        st = VN_ENOTIMPL;
        goto out;
    }
    const int64_t max_stream_tpl = fstat_stream_env_limit("VERNIER_FSTAT_STREAM_MAX_TPL", 131072);

    if (X->limit) {
        size_t live = X->live_other + vn_arena_used(X->A) + vn_arena_used(A_meta) + blk_bytes;
        if (live >= X->limit) { st = VN_ENOMEM; goto out; }
    }

    sts = calloc((size_t)nb, sizeof *sts);
    btpl = calloc((size_t)nb, sizeof *btpl);
    batch_offs = malloc((size_t)(nb + 1) * sizeof *batch_offs);
    if (!sts || !btpl || !batch_offs) { st = VN_ENOMEM; goto out; }

    size_t work_lim = 0, stash_lim = 0;
    if (X->limit) {
        size_t used = X->live_other + vn_arena_used(X->A) + vn_arena_used(A_meta) + blk_bytes;
        size_t avail = X->limit > used ? X->limit - used : 0;
        work_lim = avail / 2;
        stash_lim = avail / 2;
        if (work_lim == 0) { st = VN_ENOMEM; goto out; }
    }
    if ((st = vn_arena_create(work_lim, &A_work)) != VN_OK) goto out;

    const float x = S->select.x;
    const int prune_en = fstat_stream_env_flag("VERNIER_FSTAT_STREAM_PRUNE", 1);
    const int64_t MAX_SUPER_TPL = 8000000LL;
    vn__region reg_tf;
    const int have_reg_tf = (k == p->n_stages - 1 &&
                             vn__region_make(bank, &p->box, X->geom, 1, &reg_tf) == VN_OK);

    int64_t ev_tot = 0, mx_tot = 0;
    size_t stash_bytes = 0, stash_peak = 0, work_peak = 0;

    int64_t b_cur = 0;
    while (b_cur < nb) {
        size_t mk_w = vn_arena_mark(A_work);
        int64_t b_start = b_cur;
        int64_t sub_tot = 0;
        batch_offs[0] = 0;

        while (b_cur < nb) {
            int64_t b = b_cur;
            int64_t i0 = b * bp, i1 = i0 + bp < np ? i0 + bp : np;
            vn_templates tpl;
            memset(&tpl, 0, sizeof tpl);
            double ch_ns_prev = C_loc.ns[VN_P_CHILDREN];
            double t0 = vn_x_now_ns();
            int64_t mx_un = 0;
            st = X->P->children(S, bank, prev, parents, i0, i1, &p->box, X->geom, A_work, &tpl, &C_loc, &mx_un);
            if (st == VN_OK && k == p->n_stages - 1 && tpl.n > 0) {
                int64_t w = 0;
                for (int64_t j = 0; j < tpl.n; j++) {
                    int inside = 0;
                    if (have_reg_tf) {
                        int32_t c3 = tpl.c[3] ? tpl.c[3][j] : 0;
                        if (c3 == 0) {
                            int64_t Npt[3] = {
                                (int64_t)(tpl.c[0] ? tpl.c[0][j] : 0) + reg_tf.nt[0],
                                (int64_t)(tpl.c[1] ? tpl.c[1][j] : 0) + reg_tf.nt[1],
                                (int64_t)(tpl.c[2] ? tpl.c[2][j] : 0) + reg_tf.nt[2],
                            };
                            inside = vn__region_contains(bank, &reg_tf, Npt);
                        }
                    } else {
                        int32_t c[VN_NDIM];
                        for (int d = 0; d < VN_NDIM; d++) c[d] = tpl.c[d] ? tpl.c[d][j] : 0;
                        inside = X->P->bank_contains(bank, &p->box, X->geom, c, 1);
                    }
                    if (!inside) continue;
                    if (w != j) {
                        for (int d = 0; d < VN_NDIM; d++)
                            if (tpl.c[d]) tpl.c[d][w] = tpl.c[d][j];
                        for (int d = 0; d < VN_NPHYS; d++)
                            if (tpl.lam[d]) tpl.lam[d][w] = tpl.lam[d][j];
                        tpl.parent[w] = tpl.parent[j];
                        if (tpl.shift_id) tpl.shift_id[w] = tpl.shift_id[j];
                    }
                    w++;
                }
                tpl.n = w;
            }
            C_loc.ns[VN_P_CHILDREN] = ch_ns_prev + (vn_x_now_ns() - t0);
            if (st != VN_OK) goto out;

            int64_t mx = 0;
            if (tpl.n > 0) {
                size_t mk_p = vn_arena_mark(A_work);
                int32_t *per = vn_arena_alloc(A_work, (size_t)(i1 - i0) * sizeof *per, 0);
                if (!per) { st = VN_ENOMEM; goto out; }
                memset(per, 0, (size_t)(i1 - i0) * sizeof *per);
                for (int64_t j = 0; j < tpl.n; j++) {
                    int64_t q = tpl.parent[j] - i0;
                    if (q < 0 || q >= i1 - i0) { st = VN_EINTERNAL; goto out; }
                    if (++per[q] > mx) mx = per[q];
                }
                vn_arena_release(A_work, mk_p);
            }
            if (mx_un > mx) mx = mx_un;
            if (mx > mx_tot) mx_tot = mx;
            ev_tot += tpl.n;
            if (S->bank.m_max > 0 && mx > S->bank.m_max) { st = VN_ECONFORM; goto out; }

            btpl[b] = tpl;
            sub_tot += tpl.n;
            batch_offs[b - b_start + 1] = sub_tot;
            b_cur++;
            if (!force_for_limit && b_start == 0 && ev_tot > max_stream_tpl) {
                st = VN_ENOTIMPL;
                goto out;
            }
            if (sub_tot >= MAX_SUPER_TPL && b_cur < nb) break;
        }

        const int64_t sub_nb = b_cur - b_start;
        if (sub_tot > 0) {
            vn_templates all_tpl;
            memset(&all_tpl, 0, sizeof all_tpl);
            if (sub_nb == 1) {
                all_tpl = btpl[b_start];
            } else {
                all_tpl.n = sub_tot;
                all_tpl.cap = sub_tot;
                for (int d = 0; d < VN_NPHYS; d++) {
                    all_tpl.lam[d] = vn_arena_alloc(A_work, (size_t)sub_tot * sizeof(double), 64);
                    if (!all_tpl.lam[d]) { st = VN_ENOMEM; goto out; }
                }
                for (int64_t sb = 0; sb < sub_nb; sb++) {
                    const vn_templates *bt = &btpl[b_start + sb];
                    if (bt->n <= 0) continue;
                    int64_t off = batch_offs[sb];
                    for (int d = 0; d < VN_NPHYS; d++) {
                        if (bt->lam[d]) memcpy(all_tpl.lam[d] + off, bt->lam[d], (size_t)bt->n * sizeof(double));
                        else memset(all_tpl.lam[d] + off, 0, (size_t)bt->n * sizeof(double));
                    }
                }
            }

            float *stat = vn_arena_alloc(A_work, (size_t)sub_tot * sizeof *stat, 64);
            if (!stat) { st = VN_ENOMEM; goto out; }

            double sp_ns = 0.0, cb_ns = 0.0;
            st = vn_x_coh_segcomb_list_stream(&S->combine, &sp_meta, &all_tpl, batch_offs, sub_nb, stat,
                                              fstat_stream_fill_cb, sctx, blk_data, G, prune_en,
                                              &C_loc, &sp_ns, &cb_ns);
            if (st != VN_OK) {
                if (st == VN_ENOTIMPL && b_start > 0) st = VN_EINTERNAL;
                goto out;
            }
            C_loc.ns[VN_P_SPECTRA] += sp_ns;
            C_loc.ns[VN_P_COMBINE_LIST] += cb_ns;

            for (int64_t sb = 0; sb < sub_nb; sb++) {
                int64_t b = b_start + sb;
                const vn_templates *bt = &btpl[b];
                if (bt->n <= 0) continue;
                const float *bstat = stat + batch_offs[sb];
                int64_t npass = 0;
                for (int64_t j = 0; j < bt->n; j++) npass += VN_PASSES(bstat[j], x);
                if (npass > 0) {
                    st = stash_alloc(&sts[b], npass);
                    if (st != VN_OK) goto out;
                    stash_bytes += sts[b].bytes;
                    if (stash_bytes > stash_peak) stash_peak = stash_bytes;
                    if (stash_lim && stash_bytes > stash_lim) { st = VN_ENOMEM; goto out; }
                    vn_x_stash *o = &sts[b];
                    int64_t w = 0;
                    for (int64_t j = 0; j < bt->n; j++) {
                        if (!VN_PASSES(bstat[j], x)) continue;
                        for (int d = 0; d < VN_NDIM; d++) o->c[d][w] = bt->c[d] ? bt->c[d][j] : 0;
                        for (int d = 0; d < VN_NPHYS; d++) o->lam[d][w] = bt->lam[d] ? bt->lam[d][j] : 0.0;
                        o->parent[w] = bt->parent[j];
                        o->shift_id[w] = bt->shift_id ? bt->shift_id[j] : 0;
                        o->stat[w] = bstat[j];
                        w++;
                    }
                }
            }
        }

        size_t wp = vn_arena_peak(A_work);
        if (wp > work_peak) work_peak = wp;
        vn_arena_release(A_work, mk_w);
    }

    vn_counters_add(C, &C_loc);
    cf->evaluated[k] = ev_tot;
    cf->max_children[k] = mx_tot;
    {
        size_t meta_pk = vn_arena_peak(A_meta);
        size_t extra_pk = blk_bytes + meta_pk + work_peak + stash_peak;
        X->stage_extra_peak = extra_pk;
        /* Free streaming buffer & work arenas before merging survivors into X->A to lower simultaneous RSS. */
        vn_spec_fstat_stream_free(sctx); sctx = NULL;
        vn_arena_destroy(A_work); A_work = NULL;
        vn_arena_destroy(A_meta); A_meta = NULL;
        st = merge_stashes(X->P, sts, nb, k, 0, X->A, stash_peak, &X->stage_extra_peak, out);
    }

out:
    if (sts) {
        for (int64_t b = 0; b < nb; b++) free(sts[b].mem);
        free(sts);
    }
    free(btpl);
    free(batch_offs);
    vn_spec_fstat_stream_free(sctx);
    vn_arena_destroy(A_work);
    vn_arena_destroy(A_meta);
    return st;
}

/* ---- Shared (full-bank) evaluation of an incoherent list stage k >= 1 -------------------------------------
 * Same output as children_stage, bit for bit, for INCOH_DIRECT stages on FFT-grid rect_window children:
 *  1. one full-bank pass of the stage's combiner over the clip box G of the children rule (vn__children_rect_geom), with
 *     the stage threshold -> passing cells P (stat >= x);
 *  2. one pass over the parents in order (bit layout (c0, c2, c1), c1 fastest: parents are sorted by c, so the
 *     windows of consecutive parents share cache lines): rounded child coordinates r_i, the window r_i + [wlo, whi] clipped to G is
 *     OR-ed into the parent mask (union count = templates the list path evaluates, without cross-batch duplicates) and
 *     tested against P; every passing cell in the window is emitted once per parent batch with the first parent of the
 *     batch (children.c: first parent wins inside one call), as the list path does;
 *  3. records sorted by (batch, c0, c1, c2) = the list path's stash order; lam by children.c's formula.
 * The statistic must equal the list kernel's (same bins, same term order); VERNIER_SHARED_CHECK=1 runs both paths and
 * compares every output field bitwise (stderr). Returns VN_ENOTIMPL when the stage does not qualify. */
typedef struct {
    int64_t batch;
    int32_t c[3];
    int32_t pidx;      /* index into the full-bank survivors */
    int64_t parent;
} sh_rec;

static int cmp_sh_rec(const void *a, const void *b) {
    const sh_rec *x = a, *y = b;
    if (x->batch != y->batch) return x->batch < y->batch ? -1 : 1;
    for (int d = 0; d < 3; d++)
        if (x->c[d] != y->c[d]) return x->c[d] < y->c[d] ? -1 : 1;
    return 0;
}

static int shared_env_wants(int k) {
    const char *e = getenv("VERNIER_SHARED_STAGES");
    if (!e || !e[0]) return 0;
    if (strcmp(e, "all") == 0) return 1;
    const char *q = e;
    while (*q) {
        char *end = NULL;
        long v = strtol(q, &end, 10);
        if (end == q) { q++; continue; }
        if (v == k) return 1;
        q = end;
    }
    return 0;
}

static int shared_env_flag(const char *name, int dflt) {
    const char *e = getenv(name);
    if (!e || !e[0]) return dflt;
    return e[0] != '0';
}

/* Shared stage, step 2 (see shared_stage): parent windows -> mask bits and (batch, first parent) records of passing cells */
static __attribute__((noinline)) vn_status shared_parent_pass(const vn__rect_children_geom *Gp, const vn_survivors *parents,
                                                              int64_t n0, int64_t n1, int64_t n2, int64_t bp, int dedup,
                                                              int want_mask, uint64_t *restrict W,
                                                              const uint64_t *hkey, const int32_t *hval, uint64_t hsz,
                                                              int64_t *stamp, const vn_survivors *fb, sh_rec **rec_io,
                                                              int64_t *nrec_io, int64_t *cap_io, const int64_t *idx,
                                                              int64_t nidx) {
    const vn__rect_children_geom G = *Gp;
    (void)n0;
    const double o0 = G.o[0], o1 = G.o[1], o2 = G.o[2], s0 = G.s[0], s1 = G.s[1], s2 = G.s[2];
    const double ig0 = G.ig[0], ig1 = G.ig[1], ig2 = G.ig[2];
    const double *pl0 = parents->t.lam[0], *pl1 = parents->t.lam[1], *pl2 = parents->t.lam[2];
    const uint32_t *pfl = parents->flags;
    const int nd = G.nd;
    const int64_t np = parents->t.n;
    const int64_t glo0 = G.g_lo[0], ghi0 = G.g_hi[0], glo1 = G.g_lo[1], ghi1 = G.g_hi[1], glo2 = G.g_lo[2],
                  ghi2 = G.g_hi[2];
    const int64_t wlo0 = G.wlo[0], whi0 = G.whi[0], wlo1 = G.wlo[1], whi1 = G.whi[1], wlo2 = G.wlo[2], whi2 = G.whi[2];
    const uint64_t hmask = hsz - 1;
    sh_rec *rec = *rec_io;
    int64_t nrec = *nrec_io, caprec = *cap_io;
    vn_status st = VN_OK;
    const int64_t nloop = idx ? nidx : np;
    for (int64_t q = 0; q < nloop; q++) {
        const int64_t i = idx ? idx[q] : q;
        if (pfl && (pfl[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
        /* children.c children_rect_fast: identical operations */
        double y0 = (pl0[i] - o0) * ig0 - s0;
        int64_t r0 = (int64_t)floor(y0 + 0.5);
        int64_t a0 = r0 + wlo0, e0 = r0 + whi0;
        if (a0 < glo0) a0 = glo0;
        if (e0 > ghi0) e0 = ghi0;
        if (a0 > e0) continue;
        int64_t a1 = 0, e1 = 0;
        if (nd >= 2) {
            double y1 = (pl1[i] - o1) * ig1 - s1;
            int64_t r1 = (int64_t)floor(y1 + 0.5);
            a1 = r1 + wlo1;
            e1 = r1 + whi1;
        }
        if (a1 < glo1) a1 = glo1;
        if (e1 > ghi1) e1 = ghi1;
        if (a1 > e1) continue;
        int64_t a2 = 0, e2 = 0;
        if (nd >= 3) {
            double y2 = (pl2[i] - o2) * ig2 - s2;
            int64_t r2 = (int64_t)floor(y2 + 0.5);
            a2 = r2 + wlo2;
            e2 = r2 + whi2;
        }
        if (a2 < glo2) a2 = glo2;
        if (e2 > ghi2) e2 = ghi2;
        if (a2 > e2) continue;
        const uint64_t x1a = (uint64_t)(a1 - glo1), x1e = (uint64_t)(e1 - glo1);
        const unsigned wid = (unsigned)(x1e - x1a);  /* run length - 1 along c1 */
        const uint64_t run = wid >= 63u ? ~0ull : ((2ull << wid) - 1ull);
        for (int64_t c0 = a0; c0 <= e0; c0++) {
            uint64_t rowb = (uint64_t)(c0 - glo0) * (uint64_t)n2;
            for (int64_t c2 = a2; c2 <= e2; c2++) {
                uint64_t row = (rowb + (uint64_t)(c2 - glo2)) * (uint64_t)n1;
                uint64_t La = row + x1a, Le = row + x1e;
                uint64_t wa = La >> 6, we = Le >> 6;
                if (wa == we) {
                    /* common case: the run sits in one word */
                    uint64_t bits = run << (La & 63u);
                    if (want_mask) W[2 * wa] |= bits;
                    if (__builtin_expect((W[2 * wa + 1] & bits) == 0, 1)) continue;
                }
                for (uint64_t w = wa; w <= we; w++) {
                    unsigned lo_b = (w == wa) ? (unsigned)(La & 63u) : 0u;
                    unsigned hi_b = (w == we) ? (unsigned)(Le & 63u) : 63u;
                    uint64_t bits = ((~0ull) >> (63u - hi_b)) & (~0ull << lo_b);
                    if (want_mask) W[2 * w] |= bits;
                    uint64_t hit = W[2 * w + 1] & bits;
                    const int64_t batch = dedup ? 0 : (hit ? i / bp : 0);
                    while (hit) {
                        unsigned bi = (unsigned)__builtin_ctzll(hit);
                        hit &= hit - 1u;
                        uint64_t L = (w << 6) + bi;
                        uint64_t h = (L * 0x9E3779B97F4A7C15ull) & hmask;
                        while (hkey[h] != L) h = (h + 1) & hmask;
                        int32_t j = hval[h];
                        if (stamp[j] == batch) continue;
                        stamp[j] = batch;
                        if (nrec == caprec) {
                            int64_t nc = caprec ? 2 * caprec : 1024;
                            sh_rec *nr = realloc(rec, (size_t)nc * sizeof *nr);
                            if (!nr) { st = VN_ENOMEM; goto done; }
                            rec = nr;
                            caprec = nc;
                        }
                        sh_rec *r = &rec[nrec++];
                        r->batch = batch;
                        r->c[0] = fb->t.c[0][j];
                        r->c[1] = fb->t.c[1] ? fb->t.c[1][j] : 0;
                        r->c[2] = fb->t.c[2] ? fb->t.c[2][j] : 0;
                        r->pidx = j;
                        r->parent = i;
                    }
                }
            }
        }
    }
done:
    *rec_io = rec;
    *nrec_io = nrec;
    *cap_io = caprec;
    return st;
}

static inline uint64_t sh_extract64(const uint64_t *row, int64_t nw, int64_t off) {
    int64_t w = off >> 6;
    unsigned b = (unsigned)(off & 63);
    uint64_t lo = w < nw ? row[w] >> b : 0;
    uint64_t hi = (b && w + 1 < nw) ? row[w + 1] << (64u - b) : 0;
    return lo | hi;
}

/* Shared stage, step 2, fast variant (default; VERNIER_SHARED_PP=1 selects the plain pass): one bit per parent position r on
 * the box E = G - window (R) and one bit per position that can reach a passing cell (I = P - window). Only parents with
 * an I bit run the exact window pass (shared_parent_pass on an index list, same records); the parent mask is the
 * dilation of R by the window (popcount = distinct evaluated cells). Buffers R, I, D1, cand are caller-owned and reused
 * across c0 strips (strip tiling, below). */
static __attribute__((noinline)) vn_status shared_parent_pass_v2_strip(
    const vn__rect_children_geom *Gp, const vn_survivors *parents, const int64_t *p_idx, int64_t p_nidx,
    int64_t n0, int64_t n1, int64_t n2, int64_t bp, int dedup, int want_mask, uint64_t *W, const uint64_t *hkey,
    const int32_t *hval, uint64_t hsz, int64_t *stamp, const vn_survivors *fb, const int32_t *fb_idx, int64_t fb_n,
    uint64_t *R, uint64_t *I, uint64_t *D1, int64_t **cand_io, int64_t *capc_io, sh_rec **rec_io, int64_t *nrec_io,
    int64_t *cap_io, uint64_t *count_out) {
    const vn__rect_children_geom G = *Gp;
    const int64_t W0 = G.whi[0] - G.wlo[0] + 1, W1 = G.whi[1] - G.wlo[1] + 1, W2 = G.whi[2] - G.wlo[2] + 1;
    const int64_t nE0 = n0 + W0 - 1, nE1 = n1 + W1 - 1, nE2 = n2 + W2 - 1;
    const int64_t Elo0 = G.g_lo[0] - G.whi[0], Elo1 = G.g_lo[1] - G.whi[1], Elo2 = G.g_lo[2] - G.whi[2];
    const int64_t wrE = (nE1 + 63) / 64, rowsE = nE0 * nE2, wr1 = (n1 + 63) / 64;
    int64_t *cand = *cand_io, ncand = 0, capc = *capc_io;
    vn_status st = VN_OK;

    if (want_mask) memset(R, 0, (size_t)(rowsE * wrE) * sizeof *R);
    /* I: positions r = c - w of every passing cell c in this strip */
    for (int64_t q = 0; q < fb_n; q++) {
        int32_t j = fb_idx ? fb_idx[q] : (int32_t)q;
        int64_t x0 = (int64_t)fb->t.c[0][j] - G.g_lo[0], x1 = (int64_t)(fb->t.c[1] ? fb->t.c[1][j] : 0) - G.g_lo[1],
                x2 = (int64_t)(fb->t.c[2] ? fb->t.c[2][j] : 0) - G.g_lo[2];
        for (int64_t s0 = 0; s0 < W0; s0++)
            for (int64_t s2 = 0; s2 < W2; s2++) {
                uint64_t *row = I + ((x0 + s0) * nE2 + (x2 + s2)) * wrE;
                for (int64_t s1 = 0; s1 < W1; s1++) {
                    int64_t b = x1 + s1;
                    row[b >> 6] |= 1ull << (b & 63);
                }
            }
    }
    {
        const double o0 = G.o[0], o1 = G.o[1], o2 = G.o[2], s0 = G.s[0], s1 = G.s[1], s2 = G.s[2];
        const double ig0 = G.ig[0], ig1 = G.ig[1], ig2 = G.ig[2];
        const double *pl0 = parents->t.lam[0], *pl1 = parents->t.lam[1], *pl2 = parents->t.lam[2];
        const uint32_t *pfl = parents->flags;
        const int nd = G.nd;
        const int64_t nloop = p_idx ? p_nidx : parents->t.n;
        const int check_I = (fb_n > 0);
        for (int64_t q = 0; q < nloop; q++) {
            const int64_t i = p_idx ? p_idx[q] : q;
            if (pfl && (pfl[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
            /* children.c children_rect_fast: identical operations */
            double y0 = (pl0[i] - o0) * ig0 - s0;
            int64_t x0 = (int64_t)floor(y0 + 0.5) - Elo0;
            if ((uint64_t)x0 >= (uint64_t)nE0) continue;
            int64_t x1 = -Elo1, x2 = -Elo2;
            if (nd >= 2) {
                double y1 = (pl1[i] - o1) * ig1 - s1;
                x1 = (int64_t)floor(y1 + 0.5) - Elo1;
            }
            if ((uint64_t)x1 >= (uint64_t)nE1) continue;
            if (nd >= 3) {
                double y2 = (pl2[i] - o2) * ig2 - s2;
                x2 = (int64_t)floor(y2 + 0.5) - Elo2;
            }
            if ((uint64_t)x2 >= (uint64_t)nE2) continue;
            const int64_t wi = (x0 * nE2 + x2) * wrE + (x1 >> 6);
            const uint64_t bit = 1ull << (x1 & 63);
            if (want_mask) R[wi] |= bit;
            if (check_I && __builtin_expect((I[wi] & bit) != 0, 0)) {
                if (ncand == capc) {
                    int64_t nc = capc ? 2 * capc : 4096;
                    int64_t *nn = realloc(cand, (size_t)nc * sizeof *nn);
                    if (!nn) { st = VN_ENOMEM; goto out; }
                    cand = nn;
                    capc = nc;
                }
                cand[ncand++] = i;
            }
        }
    }
    if (ncand > 0) {
        st = shared_parent_pass(Gp, parents, n0, n1, n2, bp, dedup, 0, W, hkey, hval, hsz, stamp, fb, rec_io, nrec_io, cap_io,
                                cand, ncand);
        if (st != VN_OK) goto out;
    }
    *count_out = 0;
    if (want_mask && n0 > 0 && n1 > 0 && n2 > 0) {
        /* D1 = R dilated along c1 (G columns), then OR over the (c0, c2) window rows, popcount on G */
        for (int64_t e = 0; e < rowsE; e++) {
            const uint64_t *row = R + e * wrE;
            uint64_t *d = D1 + e * wr1;
            for (int64_t j = 0; j < wr1; j++) {
                uint64_t acc = 0;
                for (int64_t s1 = 0; s1 < W1; s1++) acc |= sh_extract64(row, wrE, j * 64 + s1);
                d[j] = acc;
            }
        }
        const uint64_t last = (n1 & 63) ? ((1ull << (n1 & 63)) - 1u) : ~0ull;
        uint64_t cnt = 0;
        for (int64_t x0 = 0; x0 < n0; x0++)
            for (int64_t x2 = 0; x2 < n2; x2++)
                for (int64_t j = 0; j < wr1; j++) {
                    uint64_t acc = 0;
                    for (int64_t s0 = 0; s0 < W0; s0++)
                        for (int64_t s2 = 0; s2 < W2; s2++) acc |= D1[((x0 + s0) * nE2 + (x2 + s2)) * wr1 + j];
                    if (j == wr1 - 1) acc &= last;
                    cnt += (uint64_t)__builtin_popcountll(acc);
                }
        *count_out = cnt;
    }
out:
    /* Sparsely clear I so the next strip starts with a zeroed I bitmap without a full memset. */
    if (fb_n > 0) {
        if ((uint64_t)fb_n * (uint64_t)W0 * (uint64_t)W2 * 2u < (uint64_t)(rowsE * wrE)) {
            for (int64_t q = 0; q < fb_n; q++) {
                int32_t j = fb_idx ? fb_idx[q] : (int32_t)q;
                int64_t x0 = (int64_t)fb->t.c[0][j] - G.g_lo[0],
                        x1 = (int64_t)(fb->t.c[1] ? fb->t.c[1][j] : 0) - G.g_lo[1],
                        x2 = (int64_t)(fb->t.c[2] ? fb->t.c[2][j] : 0) - G.g_lo[2];
                for (int64_t s0 = 0; s0 < W0; s0++)
                    for (int64_t s2 = 0; s2 < W2; s2++) {
                        uint64_t *row = I + ((x0 + s0) * nE2 + (x2 + s2)) * wrE;
                        int64_t wa = x1 >> 6, wb = (x1 + W1 - 1) >> 6;
                        for (int64_t w = wa; w <= wb; w++) row[w] = 0;
                    }
            }
        } else {
            memset(I, 0, (size_t)(rowsE * wrE) * sizeof *I);
        }
    }
    *cand_io = cand;
    *capc_io = capc;
    return st;
}

static uint64_t shared_tile_cells_limit(void) {
    const char *e = getenv("VERNIER_SHARED_TILE_CELLS");
    if (e && e[0]) {
        char *end = NULL;
        unsigned long long v = strtoull(e, &end, 10);
        if (end != e && v >= 1ull) {
            if (v > (1ull << 32)) v = (1ull << 32);
            return (uint64_t)v;
        }
    }
    return 1ull << 27; /* 134M cells/strip -> ~80 MiB peak strip bitmaps */
}

static __attribute__((noinline)) vn_status shared_stage(exec_ctx *X, int k, const vn_bank_tile *bank, const vn_segspectra *sp_full,
                              const vn_survivors *parents, vn_survivors *out, vn_counters *C, vn_conformance *cf) {
    const vn_plan *p = X->p;
    const vn_stage_spec *S = &p->stages[k], *prev = &p->stages[k - 1];
    if (k < 1 || !sp_full || X->P != &vn_x_prims_real) return VN_ENOTIMPL;
    if (S->combine.kind != VN_COMB_INCOH_DIRECT || bank->kind != VN_BANK_FFTGRID) return VN_ENOTIMPL;
    if ((X->dev && X->dev->disallow_shared_stage) || vn_gpu_is_active_backend()) return VN_ENOTIMPL;
    vn__rect_children_geom G;
    if (!vn__children_rect_geom(S, bank, prev, &p->box, X->geom, &G)) return VN_ENOTIMPL;
    int empty = (G.g_lo[0] > G.g_hi[0] || G.g_lo[1] > G.g_hi[1] || G.g_lo[2] > G.g_hi[2]);

    const int64_t np = parents->t.n;
    const int64_t m = S->bank.m_max > 0 ? S->bank.m_max : 64;
    int64_t bp = VN_X_CHILD_TARGET / m;
    if (bp < 1) bp = 1;
    if (bp > VN_X_MAX_BATCH) bp = VN_X_MAX_BATCH;
    const uint32_t *pfl = parents->flags;
    int any_parent = 0;
    for (int64_t i = 0; i < np && !any_parent; i++)
        if (!(pfl && (pfl[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP)))) any_parent = 1;
    cf->evaluated[k] = 0;
    cf->max_children[k] = any_parent ? G.u_cnt : 0;
    X->stage_extra_peak = 0;
    if (any_parent && S->bank.m_max > 0 && G.u_cnt > S->bank.m_max) return VN_ECONFORM;
    if (!any_parent || empty) return vn_survivors_alloc(X->A, 0, k, out);

    /* Tighten G to the exact bounding box of children reachable from `parents` (intersected with G).
     * On interior stages of multi-tile plans, rect_clip_box_exact clips only to the global search box (I5: no tile
     * faces on interior stages), so G can span the entire search band (~10^12 cells) while all parents sit on one tile.
     * Intersecting with the parent-reachable box is mathematically exact: no cell outside it can belong to any parent
     * window. */
    {
        const double o0 = G.o[0], o1 = G.o[1], o2 = G.o[2], s0 = G.s[0], s1 = G.s[1], s2 = G.s[2];
        const double ig0 = G.ig[0], ig1 = G.ig[1], ig2 = G.ig[2];
        const double *pl0 = parents->t.lam[0], *pl1 = parents->t.lam[1], *pl2 = parents->t.lam[2];
        const int nd = G.nd;
        int64_t rlo[3] = {INT64_MAX, INT64_MAX, INT64_MAX};
        int64_t rhi[3] = {INT64_MIN, INT64_MIN, INT64_MIN};
        int any_reach = 0;
        for (int64_t i = 0; i < np; i++) {
            if (pfl && (pfl[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
            int64_t r0 = (int64_t)floor((pl0[i] - o0) * ig0 - s0 + 0.5);
            int64_t a0 = r0 + G.wlo[0], e0 = r0 + G.whi[0];
            if (a0 < G.g_lo[0]) a0 = G.g_lo[0];
            if (e0 > G.g_hi[0]) e0 = G.g_hi[0];
            if (a0 > e0) continue;
            int64_t a1 = 0, e1 = 0;
            if (nd >= 2) {
                int64_t r1 = (int64_t)floor((pl1[i] - o1) * ig1 - s1 + 0.5);
                a1 = r1 + G.wlo[1]; e1 = r1 + G.whi[1];
            }
            if (a1 < G.g_lo[1]) a1 = G.g_lo[1];
            if (e1 > G.g_hi[1]) e1 = G.g_hi[1];
            if (a1 > e1) continue;
            int64_t a2 = 0, e2 = 0;
            if (nd >= 3) {
                int64_t r2 = (int64_t)floor((pl2[i] - o2) * ig2 - s2 + 0.5);
                a2 = r2 + G.wlo[2]; e2 = r2 + G.whi[2];
            }
            if (a2 < G.g_lo[2]) a2 = G.g_lo[2];
            if (e2 > G.g_hi[2]) e2 = G.g_hi[2];
            if (a2 > e2) continue;
            if (a0 < rlo[0]) rlo[0] = a0;
            if (e0 > rhi[0]) rhi[0] = e0;
            if (a1 < rlo[1]) rlo[1] = a1;
            if (e1 > rhi[1]) rhi[1] = e1;
            if (a2 < rlo[2]) rlo[2] = a2;
            if (e2 > rhi[2]) rhi[2] = e2;
            any_reach = 1;
        }
        if (!any_reach) return vn_survivors_alloc(X->A, 0, k, out);
        for (int d = 0; d < 3; d++) {
            G.g_lo[d] = rlo[d];
            G.g_hi[d] = rhi[d];
        }
    }

    int64_t n0 = G.g_hi[0] - G.g_lo[0] + 1, n1 = G.g_hi[1] - G.g_lo[1] + 1, n2 = G.g_hi[2] - G.g_lo[2] + 1;
    for (int d = 0; d < 3; d++)
        if (G.g_lo[d] < INT32_MIN || G.g_hi[d] >= INT32_MAX) return VN_ENOTIMPL;
    uint64_t plane = 0, ncell = 0;
    if ((uint64_t)n1 > UINT64_MAX / (uint64_t)n2) return VN_ENOTIMPL;
    plane = (uint64_t)n1 * (uint64_t)n2;
    if (plane > (1ull << 32)) return VN_ENOTIMPL; /* single c0 plane exceeds 2^32 cells */
    if ((uint64_t)n0 > UINT64_MAX / plane) return VN_ENOTIMPL;
    ncell = (uint64_t)n0 * plane;

    vn_status st = VN_OK;
    /* 1. full-bank pass over G (64-bit clean in fg_incoh_direct_full; zero O(ncell) allocation) */
    vn_bank_tile b2 = *bank;
    for (int d = 0; d < 3; d++) {
        b2.lo[d] = (int32_t)G.g_lo[d];
        b2.hi[d] = (int32_t)(G.g_hi[d] + 1);
    }
    b2.lo[3] = 0;
    b2.hi[3] = 1;
    vn_combine_spec cs2 = S->combine;
    cs2.variant = VN_VAR_AUTO;
    cs2.impl = 0;
    vn_survivors fb;
    memset(&fb, 0, sizeof fb);
    double t0 = vn_x_now_ns();
    st = X->P->combine_full_bank(&cs2, sp_full, &b2, NULL, NULL, &S->select, X->A, &fb, C);
    C->ns[VN_P_COMBINE_FULL] += vn_x_now_ns() - t0;
    if (st != VN_OK) return st;
    t0 = vn_x_now_ns();
    const int64_t npass = fb.t.n;
    if (npass > INT32_MAX) return VN_ENOTIMPL;

    /* 2. Strip tiling: partition step 2 along c0 (frequency) into disjoint strips so bitmaps stay bounded (~80 MiB)
     * regardless of total grid size (supports grids > 2^32 cells with identical output and union count). */
    const int want_mask = shared_env_flag("VERNIER_SHARED_MASK", 1);
    const uint64_t tile_cells = shared_tile_cells_limit();
    const int64_t W0 = G.whi[0] - G.wlo[0] + 1, W1 = G.whi[1] - G.wlo[1] + 1, W2 = G.whi[2] - G.wlo[2] + 1;
    const int64_t nE1 = n1 + W1 - 1, nE2 = n2 + W2 - 1;
    const int64_t wrE = (nE1 + 63) / 64, wr1 = (n1 + 63) / 64;
    const int v2_geom_ok = !shared_env_flag("VERNIER_SHARED_PP", 0) && W1 <= 64 && W0 >= 1 && W1 >= 1 && W2 >= 1;

    int64_t n0_s = n0;
    if (ncell > tile_cells) {
        n0_s = (int64_t)(tile_cells / plane);
        if (n0_s < 1) n0_s = 1;
        if (n0_s > n0) n0_s = n0;
    }
    if (v2_geom_ok && n0_s > 1 && nE2 > 0 && wrE > 0) {
        uint64_t row_words = (uint64_t)nE2 * (uint64_t)wrE;
        /* Keep each v2 bitmap (R, I) <= 256 MiB (1<<25 uint64s) when tiling is possible. */
        uint64_t cap_words = (1ull << 25);
        if (row_words > 0 && (uint64_t)(n0_s + W0 - 1) > cap_words / row_words) {
            int64_t max_nE0 = (int64_t)(cap_words / row_words);
            int64_t lim = max_nE0 - (W0 - 1);
            if (lim < 1) lim = 1;
            if (lim < n0_s) n0_s = lim;
        }
    }
    const int64_t n_strips = (n0 + n0_s - 1) / n0_s;
    const int64_t max_sn0 = (n_strips == 1) ? n0 : n0_s;
    const uint64_t max_strip_cells = (uint64_t)max_sn0 * plane;
    const uint64_t max_nw = (max_strip_cells + 63u) / 64u;
    const int64_t max_rowsE = (max_sn0 + W0 - 1) * nE2;
    const int use_v2 = v2_geom_ok && ((uint64_t)max_rowsE * (uint64_t)wrE <= (1ull << 27));

    /* Validate all passing cells and (if n_strips > 1) partition fb and parents by strip. */
    int32_t *fb_idx = NULL;
    int64_t *fb_off = NULL, *p_off = NULL, *p_idx = NULL;
    uint16_t *p_sf = NULL, *p_sl = NULL;
    uint64_t *W = NULL, *R = NULL, *I_bm = NULL, *D1 = NULL, *hkey = NULL;
    int32_t *hval = NULL;
    int64_t *stamp = NULL, *cand = NULL;
    int64_t capc = 0;
    sh_rec *rec = NULL;
    int64_t nrec = 0, caprec = 0;
    size_t peak_bytes = 0, cur_bytes = 0;
    int64_t max_npass_s = npass;

    if (n_strips > 1) {
        fb_off = calloc((size_t)(n_strips + 1), sizeof *fb_off);
        p_off = calloc((size_t)(n_strips + 1), sizeof *p_off);
        if (!fb_off || !p_off) { st = VN_ENOMEM; goto out; }
        cur_bytes += (size_t)(n_strips + 1) * 16u;
        for (int64_t j = 0; j < npass; j++) {
            int64_t x0 = (int64_t)fb.t.c[0][j] - G.g_lo[0],
                    x1 = (int64_t)(fb.t.c[1] ? fb.t.c[1][j] : 0) - G.g_lo[1],
                    x2 = (int64_t)(fb.t.c[2] ? fb.t.c[2][j] : 0) - G.g_lo[2];
            if (x0 < 0 || x0 >= n0 || x1 < 0 || x1 >= n1 || x2 < 0 || x2 >= n2 || (fb.t.c[3] && fb.t.c[3][j] != 0)) {
                st = VN_EINTERNAL;
                goto out;
            }
            fb_off[x0 / n0_s + 1]++;
        }
        max_npass_s = 0;
        for (int64_t s = 0; s < n_strips; s++) {
            if (fb_off[s + 1] > max_npass_s) max_npass_s = fb_off[s + 1];
            fb_off[s + 1] += fb_off[s];
        }
        if (npass > 0) {
            fb_idx = malloc((size_t)npass * sizeof *fb_idx);
            int64_t *fb_pos = malloc((size_t)n_strips * sizeof *fb_pos);
            if (!fb_idx || !fb_pos) { free(fb_pos); st = VN_ENOMEM; goto out; }
            memcpy(fb_pos, fb_off, (size_t)n_strips * sizeof *fb_pos);
            for (int64_t j = 0; j < npass; j++) {
                int64_t s = ((int64_t)fb.t.c[0][j] - G.g_lo[0]) / n0_s;
                fb_idx[fb_pos[s]++] = (int32_t)j;
            }
            free(fb_pos);
            cur_bytes += (size_t)npass * sizeof *fb_idx;
        }
        /* Partition parents by intersected c0 strips, preserving ascending parent index i per strip. */
        const double o0 = G.o[0], s0 = G.s[0], ig0 = G.ig[0];
        const double *pl0 = parents->t.lam[0];
        const int64_t glo0 = G.g_lo[0], ghi0 = G.g_hi[0], wlo0 = G.wlo[0], whi0 = G.whi[0];
        const int cache_u16 = (n_strips <= 65534);
        if (cache_u16 && np > 0) {
            p_sf = malloc((size_t)np * sizeof *p_sf);
            p_sl = malloc((size_t)np * sizeof *p_sl);
            if (!p_sf || !p_sl) { st = VN_ENOMEM; goto out; }
        }
        for (int64_t i = 0; i < np; i++) {
            if (pfl && (pfl[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) {
                if (p_sf) p_sf[i] = 0xffffu;
                continue;
            }
            double y0 = (pl0[i] - o0) * ig0 - s0;
            int64_t r0 = (int64_t)floor(y0 + 0.5);
            int64_t a0 = r0 + wlo0, e0 = r0 + whi0;
            if (a0 < glo0) a0 = glo0;
            if (e0 > ghi0) e0 = ghi0;
            if (a0 > e0) {
                if (p_sf) p_sf[i] = 0xffffu;
                continue;
            }
            int64_t sf = (a0 - glo0) / n0_s, sl = (e0 - glo0) / n0_s;
            if (p_sf) { p_sf[i] = (uint16_t)sf; p_sl[i] = (uint16_t)sl; }
            for (int64_t s = sf; s <= sl; s++) p_off[s + 1]++;
        }
        for (int64_t s = 0; s < n_strips; s++) p_off[s + 1] += p_off[s];
        const int64_t total_prefs = p_off[n_strips];
        if (total_prefs > 0) {
            p_idx = malloc((size_t)total_prefs * sizeof *p_idx);
            int64_t *p_pos = malloc((size_t)n_strips * sizeof *p_pos);
            if (!p_idx || !p_pos) { free(p_pos); st = VN_ENOMEM; goto out; }
            memcpy(p_pos, p_off, (size_t)n_strips * sizeof *p_pos);
            if (p_sf) {
                for (int64_t i = 0; i < np; i++) {
                    uint16_t sf = p_sf[i];
                    if (sf == 0xffffu) continue;
                    uint16_t sl = p_sl[i];
                    for (uint16_t s = sf; s <= sl; s++) p_idx[p_pos[s]++] = i;
                }
            } else {
                for (int64_t i = 0; i < np; i++) {
                    if (pfl && (pfl[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) continue;
                    double y0 = (pl0[i] - o0) * ig0 - s0;
                    int64_t r0 = (int64_t)floor(y0 + 0.5);
                    int64_t a0 = r0 + wlo0, e0 = r0 + whi0;
                    if (a0 < glo0) a0 = glo0;
                    if (e0 > ghi0) e0 = ghi0;
                    if (a0 > e0) continue;
                    int64_t sf = (a0 - glo0) / n0_s, sl = (e0 - glo0) / n0_s;
                    for (int64_t s = sf; s <= sl; s++) p_idx[p_pos[s]++] = i;
                }
            }
            free(p_pos);
            cur_bytes += (size_t)total_prefs * sizeof *p_idx;
        }
        if (p_sf) {
            size_t tmp_pk = cur_bytes + (size_t)np * 4u;
            if (tmp_pk > peak_bytes) peak_bytes = tmp_pk;
            free(p_sf); p_sf = NULL;
            free(p_sl); p_sl = NULL;
        }
    }

    /* Allocate reusable strip bitmaps + hash once for the maximum strip size. */
    const int need_W = (!use_v2) || (npass > 0);
    if (need_W) {
        W = calloc((size_t)max_nw * 2u, sizeof *W);
        if (!W) { st = VN_ENOMEM; goto out; }
        cur_bytes += (size_t)max_nw * 16u;
    }
    uint64_t max_hsz = 64;
    while (max_hsz < 2u * (uint64_t)max_npass_s) max_hsz <<= 1;
    hkey = malloc((size_t)max_hsz * sizeof *hkey);
    hval = malloc((size_t)max_hsz * sizeof *hval);
    stamp = malloc((size_t)(npass > 0 ? npass : 1) * sizeof *stamp);
    if (!hkey || !hval || !stamp) { st = VN_ENOMEM; goto out; }
    cur_bytes += (size_t)max_hsz * 12u + (size_t)(npass > 0 ? npass : 1) * sizeof *stamp;
    if (use_v2) {
        size_t bm_words = (size_t)max_rowsE * (size_t)wrE;
        if (want_mask) {
            R = malloc(bm_words * sizeof *R);
            D1 = malloc((size_t)max_rowsE * (size_t)wr1 * sizeof *D1);
            if (!R || !D1) { st = VN_ENOMEM; goto out; }
            cur_bytes += bm_words * sizeof *R + (size_t)max_rowsE * (size_t)wr1 * sizeof *D1;
        }
        if (npass > 0) {
            I_bm = calloc(bm_words, sizeof *I_bm);
            if (!I_bm) { st = VN_ENOMEM; goto out; }
            cur_bytes += bm_words * sizeof *I_bm;
        }
    }
    if (cur_bytes > peak_bytes) peak_bytes = cur_bytes;

    double tq1 = vn_x_now_ns();
    const int dedup = vn_x_exec_global_surv_dedup();
    uint64_t total_eval = 0;
    for (int64_t s = 0; s < n_strips; s++) {
        const int64_t s_lo = G.g_lo[0] + s * n0_s;
        int64_t s_hi = s_lo + n0_s - 1;
        if (s_hi > G.g_hi[0]) s_hi = G.g_hi[0];
        const int64_t sn0 = s_hi - s_lo + 1;
        const int32_t *fb_s = (n_strips == 1) ? NULL : (fb_idx ? fb_idx + fb_off[s] : NULL);
        const int64_t npass_s = (n_strips == 1) ? npass : (fb_off[s + 1] - fb_off[s]);
        const int64_t *p_s = (n_strips == 1) ? NULL : (p_idx ? p_idx + p_off[s] : NULL);
        const int64_t np_s = (n_strips == 1) ? np : (p_off[s + 1] - p_off[s]);

        if (np_s == 0) continue;
        if (!want_mask && npass_s == 0) continue;

        vn__rect_children_geom Gs = G;
        Gs.g_lo[0] = s_lo;
        Gs.g_hi[0] = s_hi;

        const uint64_t strip_cells = (uint64_t)sn0 * plane;
        const uint64_t nw_s = (strip_cells + 63u) / 64u;
        uint64_t hsz_s = 64;
        while (hsz_s < 2u * (uint64_t)npass_s) hsz_s <<= 1;

        if (npass_s > 0) {
            memset(hkey, 0xff, (size_t)hsz_s * sizeof *hkey);
            for (int64_t q = 0; q < npass_s; q++) {
                int32_t j = fb_s ? fb_s[q] : (int32_t)q;
                int64_t x0 = (int64_t)fb.t.c[0][j] - s_lo,
                        x1 = (int64_t)(fb.t.c[1] ? fb.t.c[1][j] : 0) - G.g_lo[1],
                        x2 = (int64_t)(fb.t.c[2] ? fb.t.c[2][j] : 0) - G.g_lo[2];
                if (x0 < 0 || x0 >= sn0 || x1 < 0 || x1 >= n1 || x2 < 0 || x2 >= n2 ||
                    (fb.t.c[3] && fb.t.c[3][j] != 0)) {
                    st = VN_EINTERNAL;
                    goto out;
                }
                uint64_t L = ((uint64_t)x0 * (uint64_t)n2 + (uint64_t)x2) * (uint64_t)n1 + (uint64_t)x1;
                W[2 * (L >> 6) + 1] |= 1ull << (L & 63u);
                uint64_t h = (L * 0x9E3779B97F4A7C15ull) & (hsz_s - 1);
                while (hkey[h] != UINT64_MAX) h = (h + 1) & (hsz_s - 1);
                hkey[h] = L;
                hval[h] = j;
                stamp[j] = -1;
            }
        }

        if (use_v2) {
            uint64_t cnt_s = 0;
            st = shared_parent_pass_v2_strip(&Gs, parents, p_s, np_s, sn0, n1, n2, bp, dedup, want_mask, W, hkey, hval, hsz_s,
                                             stamp, &fb, fb_s, npass_s, R, I_bm, D1, &cand, &capc, &rec, &nrec, &caprec,
                                             &cnt_s);
            if (st != VN_OK) goto out;
            total_eval += cnt_s;
            /* Sparsely clear W pass bits before the next strip. */
            if (npass_s > 0 && s + 1 < n_strips) {
                for (int64_t q = 0; q < npass_s; q++) {
                    int32_t j = fb_s ? fb_s[q] : (int32_t)q;
                    int64_t x0 = (int64_t)fb.t.c[0][j] - s_lo,
                            x1 = (int64_t)(fb.t.c[1] ? fb.t.c[1][j] : 0) - G.g_lo[1],
                            x2 = (int64_t)(fb.t.c[2] ? fb.t.c[2][j] : 0) - G.g_lo[2];
                    uint64_t L = ((uint64_t)x0 * (uint64_t)n2 + (uint64_t)x2) * (uint64_t)n1 + (uint64_t)x1;
                    W[2 * (L >> 6) + 1] = 0;
                }
            }
        } else {
            st = shared_parent_pass(&Gs, parents, sn0, n1, n2, bp, dedup, want_mask, W, hkey, hval, hsz_s, stamp, &fb, &rec,
                                    &nrec, &caprec, p_s, np_s);
            if (st != VN_OK) goto out;
            if (want_mask) {
                for (uint64_t w = 0; w < nw_s; w++) total_eval += (uint64_t)__builtin_popcountll(W[2 * w]);
            }
            if (s + 1 < n_strips) memset(W, 0, (size_t)nw_s * 2u * sizeof *W);
        }
    }
    double tq2 = vn_x_now_ns();
    cf->evaluated[k] = (int64_t)(want_mask ? total_eval : ncell);

    if (nrec > 1) qsort(rec, (size_t)nrec, sizeof *rec, cmp_sh_rec);
    /* I5: final-stage children are clipped with the tile faces (per-cell predicate, as in children_stage) */
    if (k == p->n_stages - 1) {
        int64_t w = 0;
        for (int64_t j = 0; j < nrec; j++) {
            int32_t c[VN_NDIM] = {rec[j].c[0], rec[j].c[1], rec[j].c[2], 0};
            if (X->P->bank_contains(bank, &p->box, X->geom, c, 1)) rec[w++] = rec[j];
        }
        nrec = w;
    }
    /* 3. output in the list path's order; lam by children.c's diagonal formula */
    st = vn_survivors_alloc(X->A, nrec, k, out);
    if (st != VN_OK) goto out;
    {
        const double o0_s = G.o[0] + G.g[0] * G.s[0], o1_s = G.o[1] + G.g[1] * G.s[1], o2_s = G.o[2] + G.g[2] * G.s[2];
        for (int64_t j = 0; j < nrec; j++) {
            const sh_rec *r = &rec[j];
            out->t.c[0][j] = r->c[0];
            out->t.c[1][j] = r->c[1];
            out->t.c[2][j] = r->c[2];
            out->t.c[3][j] = 0;
            out->t.lam[0][j] = o0_s + G.g[0] * (double)r->c[0];
            out->t.lam[1][j] = o1_s + G.g[1] * (double)r->c[1];
            out->t.lam[2][j] = o2_s + G.g[2] * (double)r->c[2];
            out->t.parent[j] = r->parent;
            out->t.shift_id[j] = bank->shift_id;
            out->stat[j] = fb.stat[r->pidx];
            out->flags[j] = 0;
            out->cluster[j] = 0;
            if (out->aux) out->aux[j] = 0;
        }
        out->t.n = nrec;
    }
    {
        size_t tot_pk = cur_bytes + (size_t)capc * sizeof *cand + (size_t)caprec * sizeof *rec;
        if (tot_pk > peak_bytes) peak_bytes = tot_pk;
        X->stage_extra_peak = peak_bytes;
    }
    if (shared_env_flag("VERNIER_SHARED_PROF", 0))
        fprintf(stderr,
                "SHARED_PROF stage %d: cells %llu (%lldx%lldx%lld) strips %lld (n0_s %lld) pass %lld parents %lld "
                "rec %lld mem %.1f MiB | setup %.1f ms parents %.1f ms rest %.1f ms\n",
                k, (unsigned long long)ncell, (long long)n0, (long long)n1, (long long)n2, (long long)n_strips,
                (long long)n0_s, (long long)npass, (long long)np, (long long)nrec, (double)peak_bytes / (1024.0 * 1024.0),
                (tq1 - t0) * 1e-6, (tq2 - tq1) * 1e-6, (vn_x_now_ns() - tq2) * 1e-6);
out:
    C->ns[VN_P_CHILDREN] += vn_x_now_ns() - t0;
    free(fb_idx);
    free(fb_off);
    free(p_off);
    free(p_idx);
    free(p_sf);
    free(p_sl);
    free(W);
    free(R);
    free(I_bm);
    free(D1);
    free(hkey);
    free(hval);
    free(stamp);
    free(cand);
    free(rec);
    return st;
}

/* VERNIER_SHARED_CHECK: compare the list and shared outputs field by field (same order by construction). */
static void shared_check_report(int64_t tile, int k, const vn_survivors *a, const vn_survivors *b, int64_t ev_a,
                                int64_t ev_b, int64_t bp) {
    int64_t na = a->t.n, nb = b->t.n, i = 0, j = 0, same = 0, stat_diff = 0, field_diff = 0, only_a = 0, only_b = 0;
    const int dedup = vn_x_exec_global_surv_dedup();
    double maxd = 0.0;
    while (i < na || j < nb) {
        int cmp = 0;
        if (i >= na) cmp = 1;
        else if (j >= nb) cmp = -1;
        else {
            /* both in (c) order when dedup=1, else (batch, c) order; parent equality is checked as a field */
            int64_t ba = dedup ? 0 : (a->t.parent[i] / bp), bb = dedup ? 0 : (b->t.parent[j] / bp);
            if (ba != bb) cmp = ba < bb ? -1 : 1;
            for (int d = 0; d < 3 && !cmp; d++)
                if (a->t.c[d][i] != b->t.c[d][j]) cmp = a->t.c[d][i] < b->t.c[d][j] ? -1 : 1;
        }
        if (cmp == 0) {
            int fd = 0;
            for (int d = 0; d < VN_NPHYS; d++) fd |= memcmp(&a->t.lam[d][i], &b->t.lam[d][j], 8) != 0;
            fd |= a->t.shift_id[i] != b->t.shift_id[j] || a->t.c[3][i] != b->t.c[3][j] || a->t.parent[i] != b->t.parent[j];
            int sd = memcmp(&a->stat[i], &b->stat[j], 4) != 0;
            if (sd) {
                stat_diff++;
                double d = fabs((double)a->stat[i] - (double)b->stat[j]);
                if (d > maxd) maxd = d;
            }
            field_diff += fd;
            if (!sd && !fd) same++;
            i++;
            j++;
        } else if (cmp < 0) {
            if (only_a < 5)
                fprintf(stderr, "SHARED_CHECK tile %lld stage %d only list: c=(%d,%d,%d) parent %lld stat %.9g\n",
                        (long long)tile, k, a->t.c[0][i], a->t.c[1][i], a->t.c[2][i], (long long)a->t.parent[i],
                        (double)a->stat[i]);
            only_a++;
            i++;
        } else {
            if (only_b < 5)
                fprintf(stderr, "SHARED_CHECK tile %lld stage %d only shared: c=(%d,%d,%d) parent %lld stat %.9g\n",
                        (long long)tile, k, b->t.c[0][j], b->t.c[1][j], b->t.c[2][j], (long long)b->t.parent[j],
                        (double)b->stat[j]);
            only_b++;
            j++;
        }
    }
    int order_same = (na == nb);
    for (int64_t q = 0; order_same && q < na; q++)
        order_same = a->t.parent[q] == b->t.parent[q] && a->t.c[0][q] == b->t.c[0][q] && a->t.c[1][q] == b->t.c[1][q] &&
                     a->t.c[2][q] == b->t.c[2][q];
    fprintf(stderr,
            "SHARED_CHECK tile %lld stage %d: list %lld shared %lld identical %lld stat_diff %lld (max %.3g) "
            "field_diff %lld only_list %lld only_shared %lld order_same %d evaluated list %lld shared(union) %lld %s\n",
            (long long)tile, k, (long long)na, (long long)nb, (long long)same, (long long)stat_diff, maxd,
            (long long)field_diff, (long long)only_a, (long long)only_b, order_same, (long long)ev_a, (long long)ev_b,
            (same == na && na == nb && order_same) ? "EXACT" : "DIFF");
}

/* ---- candidates -------------------------------------------------------------------------------------------------- */
static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return x < y ? -1 : x > y;
}

/* A cluster declared by a cap overflow at a stage k < K-1 is emitted as
 * a flagged candidate (its head: VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP | VN_SF_CLUSTER_HEAD), so a loud signal whose
 * cluster overflows a cap is reported, never silently dropped. The row carries the head's parameters, stat = the
 * stage-k statistic, chain[0..k] = its lineage and chain[k+1..K-1] = NaN (the declaring stage is the last finite
 * chain entry), cluster = the stage-k cluster id and cluster_size = the declared cluster's size at stage k. Declared
 * clusters of the final stage are already in the final survivors (members are never dropped). */
static int is_declared_head(const vn_survivors *s, int64_t i) {
    return s->flags && (s->flags[i] & VN_SF_CLUSTER_HEAD) && (s->flags[i] & (VN_SF_CAP_DECLARED | VN_SF_DECL_KEPT));
}

/* Declare-follow: members of a declared cluster are not parents of the next stage (vn_children skips
 * VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP), so before this pass a loud signal whose cluster overflowed a cap at stage
 * k < K-1 ended as a declared candidate with no final-stage statistic. Now the n_keep loudest members of every
 * declared cluster (ties: lower index = coordinate order) are re-flagged VN_SF_DECL_KEPT and stay parents; the
 * cluster is still emitted as a declared candidate (its head is among the kept members, is_declared_head). The
 * other members stay declared. Next-stage work per declared cluster is <= n_keep m_{k+1} children (re-declared and
 * re-capped if it overflows again). Certificate: unchanged. Size: every run with an overflow is already charged to
 * alpha by the cap Markov term; the kept parents are stage-k survivors, inside every survivor / evaluated bound.
 * Runs without an overflow are bit-identical. n_keep = VERNIER_DECLARE_FOLLOW (default 25 = keep the 25 loudest
 * members per cluster; 0 = off, the old behaviour). */
#define VN_DECLARE_FOLLOW_DEFAULT 25
static int64_t declare_follow_n(void) {
    const char *e = getenv("VERNIER_DECLARE_FOLLOW");
    if (!e || !e[0]) return VN_DECLARE_FOLLOW_DEFAULT;
    long v = strtol(e, NULL, 10);
    return v > 0 ? (int64_t)v : 0;
}

typedef struct {
    uint32_t cl;
    float stat;
    int64_t i;
} decl_row;

static int decl_row_cmp(const void *a, const void *b) {
    const decl_row *x = (const decl_row *)a, *y = (const decl_row *)b;
    if (x->cl != y->cl) return x->cl < y->cl ? -1 : 1;
    if (x->stat != y->stat) return x->stat > y->stat ? -1 : 1;   /* louder first */
    return x->i < y->i ? -1 : (x->i > y->i);
}

static vn_status declare_follow(vn_survivors *s, int64_t n_keep) {
    if (n_keep <= 0 || !s->flags || !s->cluster || s->t.n <= 0) return VN_OK;
    int64_t n = s->t.n, nd = 0;
    for (int64_t i = 0; i < n; i++) nd += (s->flags[i] & VN_SF_CAP_DECLARED) != 0;
    if (nd == 0) return VN_OK;
    decl_row *r = (decl_row *)malloc(sizeof(decl_row) * (size_t)nd);
    if (!r) return VN_ENOMEM;
    int64_t m = 0;
    for (int64_t i = 0; i < n; i++)
        if (s->flags[i] & VN_SF_CAP_DECLARED) {
            r[m].cl = s->cluster[i];
            r[m].stat = isnan(s->stat[i]) ? -INFINITY : s->stat[i];
            r[m].i = i;
            m++;
        }
    qsort(r, (size_t)nd, sizeof *r, decl_row_cmp);
    int64_t run = 0;
    for (int64_t j = 0; j < nd; j++) {
        run = (j > 0 && r[j].cl == r[j - 1].cl) ? run + 1 : 0;
        if (run < n_keep) {
            uint32_t *f = &s->flags[r[j].i];
            *f = (*f & ~(uint32_t)(VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP)) | VN_SF_DECL_KEPT;
        }
    }
    free(r);
    return VN_OK;
}

int64_t vn_x_count_candidates(const vn_plan *p, const vn_survivors *surv) {
    int32_t K = p->n_stages;
    int64_t n = surv[K - 1].t.n;
    for (int32_t k = 0; k < K - 1; k++)
        for (int64_t i = 0; i < surv[k].t.n; i++) n += is_declared_head(&surv[k], i);
    return n;
}

static vn_status declared_candidates(const vn_plan *p, const vn_tile_geom *g, const vn_survivors *surv,
                                     vn_candidates *c, int64_t o) {
    int32_t K = p->n_stages;
    for (int32_t k = 0; k < K - 1; k++) {
        const vn_survivors *s = &surv[k];
        int64_t n = s->t.n, nh = 0;
        for (int64_t i = 0; i < n; i++) nh += is_declared_head(s, i);
        if (nh == 0) continue;
        uint32_t max_id = 0;
        for (int64_t i = 0; i < n; i++)
            if (s->cluster && s->cluster[i] > max_id) max_id = s->cluster[i];
        int64_t *cnt = calloc((size_t)max_id + 1u, sizeof *cnt);
        if (!cnt) return VN_ENOMEM;
        for (int64_t i = 0; i < n; i++)
            if (s->cluster) cnt[s->cluster[i]]++;
        for (int64_t i = 0; i < n; i++) {
            if (!is_declared_head(s, i)) continue;
            c->f[o] = g->f_c + s->t.lam[0][i];
            c->fd[o] = g->fd_c + s->t.lam[1][i];
            c->fdd[o] = g->fdd_c + s->t.lam[2][i];
            c->stat[o] = s->stat[i];
            c->cluster[o] = s->cluster ? s->cluster[i] : 0;
            c->flags[o] = s->flags[i] | VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP | VN_SF_CLUSTER_HEAD;
            c->shift_id[o] = s->t.shift_id ? s->t.shift_id[i] : 0;
            c->cluster_size[o] = (s->cluster && s->cluster[i] > 0) ? cnt[s->cluster[i]] : 1;
            for (int32_t kk = K - 1; kk > k; kk--) c->chain[o * K + kk] = NAN;
            int64_t j = i;
            for (int32_t kk = k; kk >= 0; kk--) {
                if (j < 0 || j >= surv[kk].t.n) { free(cnt); return VN_EINTERNAL; }
                c->chain[o * K + kk] = surv[kk].stat[j];
                j = surv[kk].t.parent[j];
            }
            o++;
        }
        free(cnt);
    }
    return VN_OK;
}

vn_status vn_x_build_candidates(const vn_plan *p, const vn_tile_geom *g, const vn_survivors *surv,
                                vn_tile_result *r) {
    int32_t K = p->n_stages;
    const vn_survivors *fin = &surv[K - 1];
    vn_candidates *c = &r->cand;
    int64_t n = fin->t.n;
    if (c->n != vn_x_count_candidates(p, surv)) return VN_EINTERNAL;
    for (int64_t i = 0; i < n; i++) {
        c->f[i] = g->f_c + fin->t.lam[0][i];
        c->fd[i] = g->fd_c + fin->t.lam[1][i];
        c->fdd[i] = g->fdd_c + fin->t.lam[2][i];
        c->stat[i] = fin->stat[i];
        c->cluster[i] = fin->cluster ? fin->cluster[i] : 0;
        c->flags[i] = fin->flags ? fin->flags[i] : 0;
        c->shift_id[i] = fin->t.shift_id ? fin->t.shift_id[i] : 0;
        int64_t j = i;
        for (int32_t k = K - 1; k >= 0; k--) {
            if (j < 0 || j >= surv[k].t.n) return VN_EINTERNAL;
            c->chain[i * K + k] = surv[k].stat[j];
            j = surv[k].t.parent[j];
        }
    }
    if (n > 0) {
        uint32_t max_id = 0;
        for (int64_t i = 0; i < n; i++)
            if (c->cluster[i] > max_id) max_id = c->cluster[i];
        if (max_id == 0) {
            for (int64_t i = 0; i < n; i++) c->cluster_size[i] = 1;
        } else if ((uint64_t)max_id <= (uint64_t)n) {
            /* O(n) dense histogram for 1-based sequential cluster IDs assigned by select.c. */
            int64_t *cnt = calloc((size_t)max_id + 1u, sizeof *cnt);
            if (!cnt) return VN_ENOMEM;
            for (int64_t i = 0; i < n; i++) {
                uint32_t id = c->cluster[i];
                if (id > 0) cnt[id]++;
            }
            for (int64_t i = 0; i < n; i++) {
                uint32_t id = c->cluster[i];
                c->cluster_size[i] = id > 0 ? cnt[id] : 1;
            }
            free(cnt);
        } else {
            uint32_t *ids = malloc((size_t)n * sizeof *ids);
            if (!ids) return VN_ENOMEM;
            memcpy(ids, c->cluster, (size_t)n * sizeof *ids);
            qsort(ids, (size_t)n, sizeof *ids, cmp_u32);
            for (int64_t i = 0; i < n; i++) {
                uint32_t id = c->cluster[i];
                if (id == 0) { c->cluster_size[i] = 1; continue; }
                int64_t lo = 0, hi = n; /* first >= id */
                while (lo < hi) { int64_t mid = (lo + hi) / 2; if (ids[mid] < id) lo = mid + 1; else hi = mid; }
                int64_t a = lo;
                hi = n;
                while (lo < hi) { int64_t mid = (lo + hi) / 2; if (ids[mid] <= id) lo = mid + 1; else hi = mid; }
                c->cluster_size[i] = lo - a;
            }
            free(ids);
        }
    }
    return declared_candidates(p, g, surv, c, n);
}

static void copy_survivors(vn_survivors *dst, const vn_survivors *src) {
    size_t n = (size_t)src->t.n;
    for (int d = 0; d < VN_NDIM; d++) memcpy(dst->t.c[d], src->t.c[d], n * 4);
    for (int d = 0; d < VN_NPHYS; d++) memcpy(dst->t.lam[d], src->t.lam[d], n * 8);
    memcpy(dst->t.parent, src->t.parent, n * 8);
    memcpy(dst->t.shift_id, src->t.shift_id, n * 4);
    memcpy(dst->stat, src->stat, n * 4);
    memcpy(dst->flags, src->flags, n * 4);
    memcpy(dst->cluster, src->cluster, n * 4);
    if (src->aux) memcpy(dst->aux, src->aux, n * 4);
    else memset(dst->aux, 0, n * 4);
    dst->t.n = src->t.n;
    dst->stage = src->stage;
}

/* Current live bytes across the long-lived tile arenas (survivors, band series, active spectra providers). */
static size_t live_tile_bytes(const vn_arena *A_surv, const vn_arena *A_bs, vn_arena *const A_sp[VN_MAX_SPECTRA]) {
    size_t u = vn_arena_used(A_surv) + vn_arena_used(A_bs);
    for (int i = 0; i < VN_MAX_SPECTRA; i++) u += vn_arena_used(A_sp[i]);
    return u;
}

static int bs_still_needed(const vn_plan *p, int32_t after_stage, const int have_sp[VN_MAX_SPECTRA]) {
    for (int32_t j = after_stage + 1; j < p->n_stages; j++) {
        int32_t sj = p->stages[j].spectra;
        if (!have_sp[sj] || p->spectra[sj].lazy) return 1;
    }
    return 0;
}

/* ---- W2: band-series pass cache (disk + 1-entry MRU RAM) and source-frame SSB injection -------------------------- */
typedef struct {
    char magic[8];
    uint32_t version, abi;
    char key_sha[VN_SHA256_HEX];
    char pad[7];
    int32_t n_det, n_chan, merged, reserved;
    int64_t n_samp, stride;
    vn_gps_t t0_gps, ref_time_gps;
    double dt, f_het;
    double scale[VN_MAX_DET];
    uint64_t re_bytes, w_bytes, v_bytes;
} bs_cache_hdr;

typedef struct {
    int valid;
    char key[VN_SHA256_HEX];
    vn_bandseries meta;
    size_t re_bytes, w_bytes, v_bytes;
    void *buf; /* contiguous copy: [re][im][weight][valid] */
} bs_mru_t;

static bs_mru_t g_bs_mru;
static pthread_mutex_t g_bs_mru_mu = PTHREAD_MUTEX_INITIALIZER;

void vn_x_prep_cache_clear(void) {
    pthread_mutex_lock(&g_bs_mru_mu);
    free(g_bs_mru.buf);
    memset(&g_bs_mru, 0, sizeof g_bs_mru);
    pthread_mutex_unlock(&g_bs_mru_mu);
}

static void bs_sizes(const vn_bandseries *bs, size_t *re_b, size_t *w_b, size_t *v_b) {
    size_t n_wrow = bs->merged ? 3u : 2u;
    size_t n_words = (size_t)((bs->n_samp + 63) / 64);
    *re_b = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    *w_b = sizeof(float) * (size_t)bs->n_det * n_wrow * (size_t)bs->stride;
    *v_b = sizeof(uint64_t) * (size_t)bs->n_det * n_words;
}

void vn_x_compute_span_window(double ref_t, double T_want, double d_lo, double d_hi,
                              double *lo_out, double *hi_out) {
    double lo = ref_t - 0.5 * T_want;
    double hi = ref_t + 0.5 * T_want;
    if (lo < d_lo) {
        lo = d_lo;
        hi = lo + T_want;
        if (hi > d_hi) hi = d_hi;
    } else if (hi > d_hi) {
        hi = d_hi;
        lo = hi - T_want;
        if (lo < d_lo) lo = d_lo;
    }
    *lo_out = lo;
    *hi_out = hi;
}

/* SSB interval [lo, hi] of the segments the non-zoom spectra providers select (vn_x_provider_partition: the planned
 * partition of the read span, the one stage_centre and the certificates use). 0 if none. */
int vn_x_plan_block_span(const vn_plan *p, double *lo, double *hi) {
    double a = INFINITY, b = -INFINITY;
    for (int32_t j = 0; j < p->n_spectra; j++) {
        const vn_spectra_spec *sj = &p->spectra[j];
        vn_x_partition q;
        if (sj->kind == VN_SPEC_ZOOM || p->spectra_info[j].first_stage < 0 || !vn_x_provider_partition(p, sj, &q)) continue;
        int64_t g0 = q.g0, g1 = q.g0 + q.n_sel; /* selected segments [g0, g1) */
        if (q.list) {
            g0 = q.n_total;
            g1 = 0;
            for (int64_t i = 0; i < q.n_sel; i++) {
                if (q.list[i] < g0) g0 = q.list[i];
                if (q.list[i] + 1 > g1) g1 = (int64_t)q.list[i] + 1;
            }
        }
        if (g1 <= g0) continue;
        const double t0 = p->box.ref_time_gps + q.x0;
        if (t0 + (double)g0 * sj->T_seg < a) a = t0 + (double)g0 * sj->T_seg;
        if (t0 + (double)g1 * sj->T_seg > b) b = t0 + (double)g1 * sj->T_seg;
    }
    if (!(b > a)) return 0;
    *lo = a;
    *hi = b;
    return 1;
}

void vn_x_data_base_span(const vn_x_prims *P, const vn_plan *p, const vn_data *d,
                         int *have_d_span, double *d_lo, double *d_hi,
                         int *base_sliced, double *base_lo, double *base_hi) {
    *have_d_span = 0;
    *base_sliced = 0;
    *d_lo = *d_hi = *base_lo = *base_hi = 0.0;
    const double t_sft_eff = p->T_sft > 0.0 ? p->T_sft : 1800.0;
    if (P == &vn_x_prims_real && d != NULL && vn_x_data_span(d, d_lo, d_hi) == VN_OK) {
        *have_d_span = 1;
        /* When the data spans significantly longer than the base read span T_read (e.g. a plan with a
         * read_factor > 1 zoom stage), restrict the base pass to the central T_read window so stages 0..k-1
         * run on T_read and only surviving zoom tiles read the extended span. */
        if (p->T_read > 0.0 && (*d_hi - *d_lo) > p->T_read + 2.5 * t_sft_eff) {
            *base_sliced = 1;
            vn_x_compute_span_window(p->box.ref_time_gps, p->T_read, *d_lo, *d_hi, base_lo, base_hi);
        }
        /* The plan partitions its read span (vn_x_provider_partition: floor(T_bs / T_seg) centred segments), the spectra
         * providers partition the band series, whose grid is the data's SSB span [t0 + delay(t0), t1 + delay(t1)].
         * Data covering exactly the window in detector time give an SSB span shorter than the window by
         * delay(t0) - delay(t1) (|delay| <= ~500 s), and gaps at the window edges shorten it further, so a provider
         * whose n_seg T_seg fills the window finds too few segments (spectra.c resolve_segments: VN_EINVAL). Only in
         * that case (runs that resolve all their segments are unchanged), extend the base band series to the blocks
         * the providers select (vn_x_plan_block_span; the whole window when they fill it) with zero-weight samples,
         * as far as the timing tables reach (vn_x_base_window_span; base_sliced = 2: vn_x_prep_bandseries_span_mode 1). */
        double tau_lo = 0.0, tau_hi = 0.0;
        const char *e_ext = getenv("VERNIER_BASE_EXTEND");   /* "0": off (diagnostics / A-B) */
        if (!(e_ext && e_ext[0] == '0') && !*base_sliced && p->window_gps[1] > p->window_gps[0] &&
            vn_x_data_ssb_span(d, &tau_lo, &tau_hi) == VN_OK) {
            const double W = p->window_gps[1] - p->window_gps[0];
            double need = 0.0;
            for (int32_t j = 0; j < p->n_spectra; j++) {
                const vn_spectra_spec *sj = &p->spectra[j];
                /* zoom providers re-prep their own read span; unused providers are never resolved */
                if (!(sj->T_seg > 0.0) || sj->kind == VN_SPEC_ZOOM || p->spectra_info[j].first_stage < 0) continue;
                int64_t n_req;
                if (sj->segments.kind == VN_SEGSEL_LIST) n_req = (int64_t)floor(W / sj->T_seg + 1e-9);
                else n_req = sj->segments.count > 0 ? sj->segments.count : sj->n_seg;
                if (n_req < 2) continue;   /* resolve_segments admits a single segment on any band series */
                if ((double)n_req * sj->T_seg > need) need = (double)n_req * sj->T_seg;
            }
            double lo = 0.0, hi = 0.0, c_lo = 0.0, c_hi = 0.0;
            if (need > 0.0 && (tau_hi - tau_lo) < need + 1.0 && vn_x_plan_block_span(p, &c_lo, &c_hi) &&
                vn_x_base_window_span(d, c_lo, c_hi, &lo, &hi) == VN_OK) {
                if (hi - lo > tau_hi - tau_lo) {
                    *base_sliced = 2;
                    *base_lo = lo;
                    *base_hi = hi;
                }
            }
        }
    }
}

/* GPS edges [t_lo[s], t_hi[s]) of the segments that spectra provider `spectra` resolves on the base band
 * series of `tile` (the executor's own geometry: vn_plan_tile, the I10 tile rate, vn_x_data_base_span and the band
 * series grid, without preparing it). Edges are the provider's sample ranges t0 + j dt. Returns n_seg (fills
 * min(n_seg, cap) entries) or -1 (bad arguments, a zoom / read_factor provider, or a geometry error). Lets
 * vernier.followup compute expected signal weights on the segments the engine uses (test hook, not in the ABI). */
int32_t vn_x_plan_segments(const vn_plan *p, const vn_data *d, int64_t tile, int32_t spectra, double *t_lo,
                           double *t_hi, int32_t cap) {
    if (!p || !d || spectra < 0 || spectra >= p->n_spectra || cap < 0 || (cap > 0 && (!t_lo || !t_hi))) return -1;
    const vn_spectra_spec *sp = &p->spectra[spectra];
    if (sp->kind == VN_SPEC_ZOOM) return -1;
    vn_tile_geom geom;
    if (vn_plan_tile(p, d, tile, &geom) != VN_OK) return -1;
    vn_prep_spec prep = p->prep;
    double tile_fs = vn_x_tile_fs(p, &geom);
    if (tile_fs < 0.0) return -1;
    if (geom.band_hz > 0.0) prep.fs_over_band = tile_fs / geom.band_hz;
    int have_d_span = 0, base_sliced = 0;
    double d_lo = 0.0, d_hi = 0.0, base_lo = 0.0, base_hi = 0.0;
    vn_x_data_base_span(&vn_x_prims_real, p, d, &have_d_span, &d_lo, &d_hi, &base_sliced, &base_lo, &base_hi);
    vn_bandseries bs;
    memset(&bs, 0, sizeof bs);
    if (vn_x_bandseries_grid(d, &prep, &p->box, &geom, base_sliced ? (base_sliced == 2) : -1, base_lo, base_hi,
                             &bs.t0_gps, &bs.n_samp, &bs.dt) != VN_OK)
        return -1;
    bs.ref_time_gps = p->box.ref_time_gps;
    bs.stride = bs.n_samp;
    bs.n_det = 1;
    bs.n_chan = 1;
    int64_t *j0 = NULL, *j1 = NULL;
    int32_t n = vn_x_spectra_segment_ranges(sp, &bs, NULL, NULL, 0);
    if (n < 0 || cap == 0) return n;
    int32_t m = n < cap ? n : cap;
    j0 = (int64_t *)malloc(sizeof(int64_t) * (size_t)m);
    j1 = (int64_t *)malloc(sizeof(int64_t) * (size_t)m);
    if (!j0 || !j1) {
        free(j0);
        free(j1);
        return -1;
    }
    if (vn_x_spectra_segment_ranges(sp, &bs, j0, j1, m) != n) n = -1;
    for (int32_t s = 0; n >= 0 && s < m; s++) {
        t_lo[s] = bs.t0_gps + (double)j0[s] * bs.dt;
        t_hi[s] = bs.t0_gps + (double)j1[s] * bs.dt;
    }
    free(j0);
    free(j1);
    return n;
}

vn_status vn_x_exec_validate_hdr(const vn_x_prims *P, const vn_plan *p, const vn_data *d,
                                 const vn_exec_opts *o, vn_x_exec_hdr *hdr) {
    memset(hdr, 0, sizeof *hdr);
    hdr->uncert = (o->flags & VN_EXEC_UNCERTIFIED) != 0;
    if (P->data_layout_sha256(d, hdr->dsha) != VN_OK) hdr->dsha[0] = '\0';
    hdr->plan_ok = o->cert_plan_sha256 && strcmp(o->cert_plan_sha256, p->sha256) == 0;
    hdr->data_ok = o->cert_data_sha256 && hdr->dsha[0] && strcmp(o->cert_data_sha256, hdr->dsha) == 0;
    if (hdr->data_ok && p->layout_sha256[0] && strcmp(p->layout_sha256, hdr->dsha) != 0) hdr->data_ok = 0;
    if (!hdr->uncert && !hdr->plan_ok) {
        vn_x_set_error("plan hash %s differs from the certificate's %s", p->sha256,
                       o->cert_plan_sha256 ? o->cert_plan_sha256 : "(none)");
        return VN_EHASH;
    }
    if (!hdr->uncert && !hdr->data_ok) {
        vn_x_set_error("data layout hash %s differs from the certificate's %s",
                       hdr->dsha[0] ? hdr->dsha : "(unavailable)",
                       o->cert_data_sha256 ? o->cert_data_sha256 : "(none)");
        return VN_EHASH;
    }
    if (o->data_content_sha256) {
        size_t lc = strlen(o->data_content_sha256);
        if (lc != 0 && lc != 64) {
            vn_x_set_error("data_content_sha256: expected 64 hex digits, got %zu characters", lc);
            return VN_EINVAL;
        }
        memcpy(hdr->csha, o->data_content_sha256, lc + 1);
    }
    hdr->use_ck = o->checkpoint_dir && !(o->flags & VN_EXEC_NO_CHECKPOINT);
    return VN_OK;
}

static void prep_cache_key(const vn_plan *p, const vn_prep_spec *prep, const vn_tile_geom *geom,
                           const char *dsha, const char *base_csha, int sliced, double span_lo, double span_hi,
                           char out[VN_SHA256_HEX]) {
    vn_sha256_ctx h;
    vn_sha256_init(&h);
    const char tag[] = "vernier-prep-cache/1\n";
    vn_sha256_update(&h, tag, sizeof(tag) - 1);
    vn_sha256_update(&h, dsha, strlen(dsha) + 1);
    vn_sha256_update(&h, base_csha, strlen(base_csha) + 1);
    vn_sha256_update(&h, &prep->resampler, sizeof prep->resampler);
    vn_sha256_update(&h, &prep->taps, sizeof prep->taps);
    vn_sha256_update(&h, &prep->fs_over_band, sizeof prep->fs_over_band);
    vn_sha256_update(&h, &prep->dechirp, sizeof prep->dechirp);
    vn_sha256_update(&h, &prep->merge_detectors, sizeof prep->merge_detectors);
    vn_sha256_update(&h, &prep->noise, sizeof prep->noise);
    vn_sha256_update(&h, &prep->median_bins, sizeof prep->median_bins);
    if (prep->median_bias != 0) vn_sha256_update(&h, &prep->median_bias, sizeof prep->median_bias); /* old keys kept */
    vn_sha256_update(&h, &prep->tile_df_hz, sizeof prep->tile_df_hz);
    vn_sha256_update(&h, &prep->tile_dfd, sizeof prep->tile_dfd);
    vn_sha256_update(&h, &prep->tile_dfdd, sizeof prep->tile_dfdd);
    vn_sha256_update(&h, &prep->halo_hz, sizeof prep->halo_hz);
    vn_sha256_update(&h, &prep->resampler_impl, sizeof prep->resampler_impl);
    vn_sha256_update(&h, p->box.sky, sizeof p->box.sky);
    vn_sha256_update(&h, &p->box.ref_time_gps, sizeof p->box.ref_time_gps);
    vn_sha256_update(&h, &p->T_sft, sizeof p->T_sft);
    vn_sha256_update(&h, &p->n_det, sizeof p->n_det);
    vn_sha256_update(&h, &geom->id, sizeof geom->id);
    vn_sha256_update(&h, &geom->f_c, sizeof geom->f_c);
    vn_sha256_update(&h, &geom->fd_c, sizeof geom->fd_c);
    vn_sha256_update(&h, &geom->fdd_c, sizeof geom->fdd_c);
    vn_sha256_update(&h, &geom->band_hz, sizeof geom->band_hz);
    vn_sha256_update(&h, &geom->read_lo_hz, sizeof geom->read_lo_hz);
    vn_sha256_update(&h, &geom->read_hi_hz, sizeof geom->read_hi_hz);
    if (sliced) {
        vn_sha256_update(&h, &span_lo, sizeof span_lo);
        vn_sha256_update(&h, &span_hi, sizeof span_hi);
    }
    if (prep->mask_fill != 0) { /* noise-filled masks give a different band series (zero fill: key unchanged) */
        const char ftag[] = "mask_fill=noise";
        vn_sha256_update(&h, ftag, sizeof ftag);
        vn_sha256_update(&h, &prep->mask_fill_seed, sizeof prep->mask_fill_seed);
    }
    unsigned char dg[32];
    vn_sha256_final(&h, dg);
    vn_sha256_tohex(dg, out);
}

static void prep_cache_path(const char *dir, const char *key, int64_t tile, char *out, size_t outlen) {
    snprintf(out, outlen, "%s/prep_%.24s_t%lld.vnbs", dir, key, (long long)tile);
}

static vn_status bs_alloc_in_arena(vn_arena *A, vn_bandseries *bs, size_t re_b, size_t w_b, size_t v_b) {
    bs->re = re_b ? vn_arena_alloc(A, re_b, 0) : NULL;
    bs->im = re_b ? vn_arena_alloc(A, re_b, 0) : NULL;
    bs->weight = w_b ? vn_arena_alloc(A, w_b, 0) : NULL;
    bs->valid = v_b ? vn_arena_alloc(A, v_b, 0) : NULL;
    if ((re_b && (!bs->re || !bs->im)) || (w_b && !bs->weight) || (v_b && !bs->valid)) return VN_ENOMEM;
    return VN_OK;
}

static void bs_mru_store(const char *key, const vn_bandseries *bs) {
    size_t re_b = 0, w_b = 0, v_b = 0;
    bs_sizes(bs, &re_b, &w_b, &v_b);
    size_t tot = 2 * re_b + w_b + v_b;
    if (tot == 0 || tot > VN_X_BS_RAM_MAX) return;
    unsigned char *buf = malloc(tot);
    if (!buf) return;
    if (re_b) {
        memcpy(buf, bs->re, re_b);
        memcpy(buf + re_b, bs->im, re_b);
    }
    if (w_b) memcpy(buf + 2 * re_b, bs->weight, w_b);
    if (v_b) memcpy(buf + 2 * re_b + w_b, bs->valid, v_b);
    pthread_mutex_lock(&g_bs_mru_mu);
    free(g_bs_mru.buf);
    g_bs_mru.valid = 1;
    memcpy(g_bs_mru.key, key, VN_SHA256_HEX);
    g_bs_mru.meta = *bs;
    g_bs_mru.meta.re = g_bs_mru.meta.im = g_bs_mru.meta.weight = NULL;
    g_bs_mru.meta.valid = NULL;
    g_bs_mru.re_bytes = re_b;
    g_bs_mru.w_bytes = w_b;
    g_bs_mru.v_bytes = v_b;
    g_bs_mru.buf = buf;
    pthread_mutex_unlock(&g_bs_mru_mu);
}

/* Returns VN_OK on MRU hit, VN_EIO on miss, VN_ENOMEM if arena limit reached. */
static vn_status bs_mru_load(const char *key, vn_arena *A, vn_bandseries *out) {
    vn_status st = VN_EIO;
    pthread_mutex_lock(&g_bs_mru_mu);
    if (g_bs_mru.valid && strcmp(g_bs_mru.key, key) == 0) {
        *out = g_bs_mru.meta;
        st = bs_alloc_in_arena(A, out, g_bs_mru.re_bytes, g_bs_mru.w_bytes, g_bs_mru.v_bytes);
        if (st == VN_OK) {
            const unsigned char *b = g_bs_mru.buf;
            if (g_bs_mru.re_bytes) {
                memcpy(out->re, b, g_bs_mru.re_bytes);
                memcpy(out->im, b + g_bs_mru.re_bytes, g_bs_mru.re_bytes);
            }
            if (g_bs_mru.w_bytes) memcpy(out->weight, b + 2 * g_bs_mru.re_bytes, g_bs_mru.w_bytes);
            if (g_bs_mru.v_bytes) memcpy(out->valid, b + 2 * g_bs_mru.re_bytes + g_bs_mru.w_bytes, g_bs_mru.v_bytes);
        }
    }
    pthread_mutex_unlock(&g_bs_mru_mu);
    return st;
}

static vn_status bs_disk_write(const char *dir, const char *key, int64_t tile, const vn_bandseries *bs) {
    char path[4096], tmp[4200];
    prep_cache_path(dir, key, tile, path, sizeof path);
    snprintf(tmp, sizeof tmp, "%s.tmp%ld.%d", path, (long)getpid(), omp_get_thread_num());
    int fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return VN_EIO;
    size_t re_b = 0, w_b = 0, v_b = 0;
    bs_sizes(bs, &re_b, &w_b, &v_b);
    bs_cache_hdr h;
    memset(&h, 0, sizeof h);
    memcpy(h.magic, VN_X_PREP_CACHE_MAGIC, 8);
    h.version = 1;
    h.abi = VN_ABI_VERSION;
    memcpy(h.key_sha, key, VN_SHA256_HEX);
    h.n_det = bs->n_det;
    h.n_chan = bs->n_chan;
    h.merged = bs->merged;
    h.n_samp = bs->n_samp;
    h.stride = bs->stride;
    h.t0_gps = bs->t0_gps;
    h.ref_time_gps = bs->ref_time_gps;
    h.dt = bs->dt;
    h.f_het = bs->f_het;
    memcpy(h.scale, bs->scale, sizeof h.scale);
    h.re_bytes = re_b;
    h.w_bytes = w_b;
    h.v_bytes = v_b;
    vn_sha256_ctx sc;
    vn_sha256_init(&sc);
    vn_status st = write_all(fd, &h, sizeof h, &sc);
    if (st == VN_OK && re_b) st = write_all(fd, bs->re, re_b, &sc);
    if (st == VN_OK && re_b) st = write_all(fd, bs->im, re_b, &sc);
    if (st == VN_OK && w_b) st = write_all(fd, bs->weight, w_b, &sc);
    if (st == VN_OK && v_b) st = write_all(fd, bs->valid, v_b, &sc);
    unsigned char dg[32];
    vn_sha256_final(&sc, dg);
    if (st == VN_OK) st = write_all(fd, dg, 32, NULL);
    if (close(fd) != 0 && st == VN_OK) st = VN_EIO;
    if (st == VN_OK && rename(tmp, path) != 0) st = VN_EIO;
    if (st != VN_OK) unlink(tmp);
    return st;
}

static vn_status bs_disk_read(const char *dir, const char *key, int64_t tile, vn_arena *A, vn_bandseries *out) {
    char path[4096];
    prep_cache_path(dir, key, tile, path, sizeof path);
    FILE *f = fopen(path, "rb");
    if (!f) return VN_EIO;
    vn_status st = VN_EFORMAT;
    bs_cache_hdr h;
    if (fread(&h, sizeof h, 1, f) != 1) goto done;
    if (memcmp(h.magic, VN_X_PREP_CACHE_MAGIC, 8) != 0 || h.version != 1 || h.abi != VN_ABI_VERSION) goto done;
    if (h.key_sha[64] != '\0' || strcmp(h.key_sha, key) != 0) goto done;
    if (h.n_det < 0 || h.n_chan < 0 || h.n_samp < 0 || h.stride < h.n_samp) goto done;
    memset(out, 0, sizeof *out);
    out->n_det = h.n_det;
    out->n_chan = h.n_chan;
    out->merged = h.merged;
    out->n_samp = h.n_samp;
    out->stride = h.stride;
    out->t0_gps = h.t0_gps;
    out->ref_time_gps = h.ref_time_gps;
    out->dt = h.dt;
    out->f_het = h.f_het;
    memcpy(out->scale, h.scale, sizeof out->scale);
    size_t re_b = 0, w_b = 0, v_b = 0;
    bs_sizes(out, &re_b, &w_b, &v_b);
    if (h.re_bytes != re_b || h.w_bytes != w_b || h.v_bytes != v_b) goto done;
    size_t mk = vn_arena_mark(A);
    if ((st = bs_alloc_in_arena(A, out, re_b, w_b, v_b)) != VN_OK) goto done;
    st = VN_EFORMAT;
    if (re_b && fread(out->re, re_b, 1, f) != 1) { vn_arena_release(A, mk); goto done; }
    if (re_b && fread(out->im, re_b, 1, f) != 1) { vn_arena_release(A, mk); goto done; }
    if (w_b && fread(out->weight, w_b, 1, f) != 1) { vn_arena_release(A, mk); goto done; }
    if (v_b && fread(out->valid, v_b, 1, f) != 1) { vn_arena_release(A, mk); goto done; }
    unsigned char want[32], dg[32];
    if (fread(want, 32, 1, f) != 1 || fgetc(f) != EOF) { vn_arena_release(A, mk); goto done; }
    vn_sha256_ctx sc;
    vn_sha256_init(&sc);
    vn_sha256_update(&sc, &h, sizeof h);
    if (re_b) vn_sha256_update(&sc, out->re, re_b);
    if (re_b) vn_sha256_update(&sc, out->im, re_b);
    if (w_b) vn_sha256_update(&sc, out->weight, w_b);
    if (v_b) vn_sha256_update(&sc, out->valid, v_b);
    vn_sha256_final(&sc, dg);
    if (memcmp(dg, want, 32) != 0) { vn_arena_release(A, mk); goto done; }
    st = VN_OK;
done:
    fclose(f);
    if (st != VN_OK) memset(out, 0, sizeof *out);
    return st;
}

static inline double frac_prod(double a, double b) {
    double p = a * b;
    double e = fma(a, b, -p);
    double f = p - floor(p);
    return f + e;
}

/* Source-frame SSB CW signal injection directly into a prepared vn_bandseries (W2):
 *   h_X(t) = Re[(C_a a_X(t) + C_b b_X(t)) exp(i Phi(tau))]
 *   z_X^sig(j) = sqrt(dt * mean_inv_Sn / 2) * (C_a a~_X(j) + C_b b~_X(j)) * exp(i DeltaPhi(tau_j))
 * Uses the exact per-sample weights (a~, b~) or merged norms (W0, W1, W2) already stored in bs->weight. */
void vn_x_inject_bandseries_host(vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                 const vn_x_injection *inj, int32_t n_inj, int nthr) {
    if (!bs || !inj || n_inj <= 0 || bs->n_samp <= 0 || !(bs->dt > 0.0) || !bs->re || !bs->im || !bs->weight) return;
    const int64_t n_samp = bs->n_samp, stride = bs->stride, n_words = (n_samp + 63) / 64;
    double mean_inv_sn = 0.0, w_tot = 0.0;
    for (int X = 0; X < p->n_det && X < VN_MAX_DET; X++) {
        if (bs->scale[X] > 0.0 && p->T_sft > 0.0) {
            double wt = 1.0;
            if (!bs->merged && bs->valid && X < bs->n_det) {
                uint64_t cnt = 0;
                const uint64_t *vb = bs->valid + (int64_t)X * n_words;
                for (int64_t w = 0; w < n_words; w++) cnt += (uint64_t)__builtin_popcountll(vb[w]);
                if (cnt > 0) wt = (double)cnt;
            }
            mean_inv_sn += wt * 0.5 * p->T_sft * bs->scale[X] * bs->scale[X];
            w_tot += wt;
        }
    }
    mean_inv_sn = w_tot > 0.0 ? (mean_inv_sn / w_tot) : 1.0;
    const double gamma = sqrt(0.5 * bs->dt * mean_inv_sn);
    const double fd_tr = (p->prep.dechirp == VN_DECHIRP_TILE_CENTRE) ? geom->fd_c : 0.0;
    const double fdd_tr = (p->prep.dechirp == VN_DECHIRP_TILE_CENTRE) ? geom->fdd_c : 0.0;
    const double t0_rel = bs->t0_gps - bs->ref_time_gps, dt = bs->dt;

    for (int32_t q = 0; q < n_inj; q++) {
        double h0 = inj[q].h0;
        if (!(h0 > 0.0)) continue;
        double ci = inj[q].cosi;
        double Ap = 0.5 * h0 * (1.0 + ci * ci), Ax = h0 * ci;
        double c2p = cos(2.0 * inj[q].psi), s2p = sin(2.0 * inj[q].psi);
        double cp0 = cos(inj[q].phi0), sp0 = sin(inj[q].phi0);
        double ar0 = Ap * c2p, ai0 = Ax * s2p;
        double br0 = Ap * s2p, bi0 = -Ax * c2p;
        double Car = gamma * (ar0 * cp0 - ai0 * sp0), Cai = gamma * (ar0 * sp0 + ai0 * cp0);
        double Cbr = gamma * (br0 * cp0 - bi0 * sp0), Cbi = gamma * (br0 * sp0 + bi0 * cp0);
        double df = inj[q].f - bs->f_het, dfd = inj[q].fd - fd_tr, dfdd = inj[q].fdd - fdd_tr;
        const double fddd24 = inj[q].fddd / 24.0;
        const double *dphi = (inj[q].dphi && inj[q].n_dphi > 0 && inj[q].dphi_dt > 0.0) ? inj[q].dphi : NULL;
        const int64_t n_dphi = inj[q].n_dphi;
        const double dphi_t0 = inj[q].dphi_t0, dphi_rdt = dphi ? 1.0 / inj[q].dphi_dt : 0.0;
#pragma omp parallel for num_threads(nthr) schedule(static) if (n_samp > 4096 && nthr > 1)
        for (int64_t j = 0; j < n_samp; j++) {
            if (bs->merged) {
                if (bs->valid && !((bs->valid[j >> 6] >> (j & 63)) & 1ULL)) continue;
            }
            double t = t0_rel + (double)j * dt;
            double cyc = frac_prod(df, t) + frac_prod(0.5 * dfd * t, t) + frac_prod(dfdd * t * t / 6.0, t);
            if (fddd24 != 0.0) cyc += frac_prod(fddd24 * t * t * t, t);
            if (dphi) {
                double u = (t - dphi_t0) * dphi_rdt, dp;
                if (u <= 0.0) dp = dphi[0];
                else if (u >= (double)(n_dphi - 1)) dp = dphi[n_dphi - 1];
                else {
                    int64_t i0 = (int64_t)u;
                    double w = u - (double)i0;
                    dp = dphi[i0] + w * (dphi[i0 + 1] - dphi[i0]);
                }
                cyc += dp * (0.5 / M_PI);
            }
            double ph = 2.0 * M_PI * (cyc - floor(cyc));
            double pr = cos(ph), pi_ = sin(ph);
            double er_a = Car * pr - Cai * pi_, ei_a = Car * pi_ + Cai * pr;
            double er_b = Cbr * pr - Cbi * pi_, ei_b = Cbr * pi_ + Cbi * pr;
            if (bs->merged) {
                float w0 = bs->weight[j], w1 = bs->weight[stride + j], w2 = bs->weight[2 * stride + j];
                bs->re[j] += (float)(w0 * er_a + w2 * er_b);
                bs->im[j] += (float)(w0 * ei_a + w2 * ei_b);
                bs->re[stride + j] += (float)(w2 * er_a + w1 * er_b);
                bs->im[stride + j] += (float)(w2 * ei_a + w1 * ei_b);
            } else {
                for (int32_t X = 0; X < bs->n_det; X++) {
                    if (bs->valid && !((bs->valid[(int64_t)X * n_words + (j >> 6)] >> (j & 63)) & 1ULL)) continue;
                    float wa = bs->weight[(int64_t)(2 * X) * stride + j];
                    float wb = bs->weight[(int64_t)(2 * X + 1) * stride + j];
                    bs->re[(int64_t)X * stride + j] += (float)(wa * er_a + wb * er_b);
                    bs->im[(int64_t)X * stride + j] += (float)(wa * ei_a + wb * ei_b);
                }
            }
        }
    }
}

/* ---- the tile ---------------------------------------------------------------------------------------------------- */
static vn_status execute_tile_impl(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                   vn_x_exec_w2 *w2, int in_tile_pool, vn_tile_result **out);

/* Worker threads run with FTZ/DAZ (prec.h R3), the caller's MXCSR and OpenMP thread count are restored
 * on every return path, so the calling thread (e.g. Python) does not inherit flush-to-zero. */
vn_status vn_x_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                               vn_x_exec_w2 *w2, vn_tile_result **out) {
    int old_threads = omp_get_max_threads();
    const unsigned int csr = vn_prec_save();
    vn_status st = execute_tile_impl(p, d, tile, opts, w2, 0, out);
    vn_prec_restore(csr);
    omp_set_num_threads(old_threads);
    return st;
}

vn_status vn_execute_tile(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                          vn_tile_result **out) {
    return vn_x_execute_tile_w2(p, d, tile, opts, NULL, out);
}

static size_t estimate_tile_bytes(const vn_plan *p, const vn_data *d, int64_t tile) {
    vn_tile_geom geom;
    if (vn_plan_tile(p, d, tile, &geom) != VN_OK) return 256ull << 20;
    double fs = vn_x_tile_fs(p, &geom);
    if (!(fs > 0.0)) fs = p->prep.fs_over_band * geom.band_hz;
    if (!(fs > 0.0)) return 256ull << 20;
    double T_read = p->T_read > 0.0 ? p->T_read : 86400.0;
    double nsamp = fs * T_read;
    int ndet = p->n_det > 0 ? p->n_det : 1;
    double bs_b = p->prep.merge_detectors ? (28.0 * nsamp) : (16.0 * (double)ndet * nsamp);
    double sp_b = 0.0;
    for (int32_t i = 0; i < p->n_spectra; i++) {
        const vn_spectra_spec *SS = &p->spectra[i];
        if (SS->lazy) continue;
        int64_t nbin = (int64_t)ceil((double)SS->P * SS->T_seg * geom.band_hz) + 2 * (int64_t)SS->pad_bins;
        if (nbin < 1) nbin = 1;
        int64_t nseg = SS->n_seg > 0 ? SS->n_seg : 1;
        int64_t ncol = (int64_t)(SS->n_col_fd > 0 ? SS->n_col_fd : 1) * (SS->n_col_fdd > 0 ? SS->n_col_fdd : 1);
        int64_t floats_per = (SS->emit == VN_EMIT_COMPLEX) ? (4 * (p->prep.merge_detectors ? 1 : ndet)) : 1;
        double sz = (double)nseg * (double)ncol * (double)nbin * (double)floats_per * 4.0;
        if (sz > sp_b) sp_b = sz;
    }
    double est = (bs_b + sp_b) * 1.1;
    if (est < (double)(64ull << 20)) est = (double)(64ull << 20);
    if (est > (double)(64ull << 30)) est = (double)(64ull << 30);
    return (size_t)est;
}

static size_t available_ram_bytes(void) {
    size_t avail = 0;
    long pages = sysconf(_SC_PHYS_PAGES), psz = sysconf(_SC_PAGESIZE);
    if (pages > 0 && psz > 0) avail = (size_t)pages * (size_t)psz;
    struct rlimit rl;
    if (getrlimit(RLIMIT_AS, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY && rl.rlim_cur > 0) {
        size_t cap = (size_t)rl.rlim_cur;
        if (avail == 0 || cap < avail) avail = cap;
    }
    return avail;
}

vn_status vn_x_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                             const vn_exec_opts *opts, const vn_x_exec_w2 *w2, int32_t tile_workers,
                             int32_t inner_threads, vn_tile_result **outs) {
    if (!p || !outs || n_tiles < 0 || (n_tiles > 0 && !tiles)) return VN_EINVAL;
    for (int64_t i = 0; i < n_tiles; i++) outs[i] = NULL;
    if (n_tiles == 0) return VN_OK;

    int total_t = (opts && opts->nthreads > 0) ? opts->nthreads : omp_get_max_threads();
    if (total_t < 1) total_t = 1;
    int W = tile_workers, I = inner_threads;
    if (W <= 0) {
        if (n_tiles <= 1 || total_t <= 1 ||
            (vn_x_prims_current() == &vn_x_prims_mock && vn_x_mock_crash_tile >= 0)) {
            W = 1;
        } else {
            W = (int)(n_tiles < (int64_t)total_t ? n_tiles : (int64_t)total_t);
            size_t avail = available_ram_bytes();
            size_t ws_cap = 6ull << 30; /* 6 GiB concurrent working-set target to bound L3/page-fault pressure */
            if (avail > 0) {
                size_t half_avail = avail / 2;
                if (half_avail < ws_cap) ws_cap = half_avail;
            }
            size_t est = estimate_tile_bytes(p, d, tiles[0]);
            size_t max_w = ws_cap / (est > 0 ? est : (64ull << 20));
            if (max_w < 1) max_w = 1;
            if ((size_t)W > max_w) W = (int)max_w;
            /* Prefer an exact divisor of total_t when n_tiles >= total_t so no threads sit idle. */
            if (n_tiles >= (int64_t)total_t && W < total_t) {
                while (W > 1 && (total_t % W) != 0) W--;
            }
            if (W < 1) W = 1;
        }
    }
    if (W > (int)n_tiles) W = (int)n_tiles;
    if (W < 1) W = 1;
    if (I <= 0) {
        I = total_t / W;
        if (I < 1) I = 1;
    }

    if (W == 1) {
        vn_exec_opts topt;
        memset(&topt, 0, sizeof topt);
        if (opts) topt = *opts;
        topt.nthreads = I;
        for (int64_t i = 0; i < n_tiles; i++) {
            vn_x_exec_w2 w2_loc;
            if (w2) w2_loc = *w2;
            vn_status st = vn_x_execute_tile_w2(p, d, tiles[i], &topt, w2 ? &w2_loc : NULL, &outs[i]);
            if (st != VN_OK) {
                for (int64_t j = 0; j < n_tiles; j++) { vn_tile_result_free(outs[j]); outs[j] = NULL; }
                return st;
            }
        }
        return VN_OK;
    }

    int old_threads = omp_get_max_threads();
    int old_levels = omp_get_max_active_levels();
    omp_set_max_active_levels(I > 1 ? 2 : 1);

    vn_status first_err = VN_OK;
    char err_msg[512] = "";
    int abort_flag = 0;
    pthread_mutex_t err_mu = PTHREAD_MUTEX_INITIALIZER;
    double proc_c0 = cpu_ns();

#pragma omp parallel for num_threads(W) schedule(dynamic, 1)
    for (int64_t i = 0; i < n_tiles; i++) {
        int abrt;
#pragma omp atomic read
        abrt = abort_flag;
        if (abrt) continue;

        vn_exec_opts topt;
        memset(&topt, 0, sizeof topt);
        if (opts) topt = *opts;
        topt.nthreads = I;
        vn_x_exec_w2 w2_loc;
        if (w2) w2_loc = *w2;

        const unsigned int csr = vn_prec_save();
        vn_status st = execute_tile_impl(p, d, tiles[i], &topt, w2 ? &w2_loc : NULL, 1, &outs[i]);
        vn_prec_restore(csr);
        if (st != VN_OK) {
            pthread_mutex_lock(&err_mu);
            if (first_err == VN_OK) {
                first_err = st;
                snprintf(err_msg, sizeof err_msg, "%s", vn_x_last_error());
            }
            pthread_mutex_unlock(&err_mu);
#pragma omp atomic write
            abort_flag = 1;
        }
    }

    double proc_cpu = cpu_ns() - proc_c0;
    pthread_mutex_destroy(&err_mu);
    omp_set_max_active_levels(old_levels);
    omp_set_num_threads(old_threads);

    if (first_err != VN_OK) {
        for (int64_t j = 0; j < n_tiles; j++) { vn_tile_result_free(outs[j]); outs[j] = NULL; }
        if (err_msg[0]) vn_x_set_error("%s", err_msg);
        return first_err;
    }
    if (I > 1) {
        /* Distribute exact process CPU time proportionally to non-resumed tile wall time when nested threads ran. */
        double sum_w = 0.0;
        for (int64_t i = 0; i < n_tiles; i++)
            if (outs[i] && !outs[i]->resumed) sum_w += outs[i]->cnt.wall_ns;
        if (sum_w > 0.0) {
            for (int64_t i = 0; i < n_tiles; i++)
                if (outs[i] && !outs[i]->resumed) outs[i]->cnt.cpu_ns = proc_cpu * (outs[i]->cnt.wall_ns / sum_w);
        }
    }
    return VN_OK;
}

/* Unified tile-stage orchestrator shared by CPU (dev == NULL) and GPU (dev != NULL).
 * Runs adapt_dof, eager/lazy spectra lifecycle, zoom read_factor > 1 re-prep, bank realisation,
 * stage-0 full-bank combine, stage-k shared/children combine + merge_stashes(), conformance checks,
 * out-of-box flagging, select/sort with single-counted VN_P_SELECT, survivor compaction, candidate export,
 * and atomic checkpointing ONCE for all backends. */
vn_status vn_x_run_tile_stages(const vn_x_prims *P, const vn_plan *p, const vn_data *d,
                               const vn_prep_spec *prep, const vn_tile_geom *geom, int64_t tile,
                               const vn_exec_opts *o, const vn_x_exec_w2 *w2,
                               const vn_x_exec_hdr *hdr,
                               int have_d_span, double d_lo, double d_hi,
                               int nthr, int in_tile_pool, size_t limit,
                               vn_arena **A_bs_io, vn_bandseries *bs,
                               vn_tile_counters *tc, double w0_ns, double c0_ns,
                               int pass_reused, size_t peak_init,
                               const vn_x_dev_ops *dev, void *dev_ctx,
                               vn_tile_result **out) {
    vn_plan *p_adapt = NULL; /* per-tile plan copy with adapted thresholds */
    int32_t dof_adapt[VN_MAX_STAGES] = {0};
    vn_arena *A_surv = NULL, *A_bs_zoom = NULL, *A_st = NULL;
    vn_arena *A_sp[VN_MAX_SPECTRA] = {NULL};
    vn_segspectra sp[VN_MAX_SPECTRA];
    memset(sp, 0, sizeof sp);
    int have_sp[VN_MAX_SPECTRA] = {0};
    int evicted_sp[VN_MAX_SPECTRA] = {0};
    vn_survivors surv[VN_MAX_STAGES];
    memset(surv, 0, sizeof surv);
    vn_bandseries bs_zoom;
    memset(&bs_zoom, 0, sizeof bs_zoom);
    vn_tile_result *r = NULL;
    int bs_evicted = 0;

    const int32_t K = p->n_stages;
    const double t_sft_eff = p->T_sft > 0.0 ? p->T_sft : 1800.0;
    vn_conformance cf;
    memset(&cf, 0, sizeof cf);
    cf.n_stages = K;
    cf.seed = p->seed;
    int counts_ok = 1;
    size_t peak_tile = peak_init;

    vn_status st = vn_arena_create(limit, &A_surv);
    if (st != VN_OK) goto done;

    /* adapt_dof: x_k = Q^-1_{chi2, d_act}(q_t) with d_act = 2 x the fft_seg (segment, detector) terms of the
     * stage's central N provider segments that hold data on this tile (the combiners take s_start = (n_seg - N) / 2).
     * Runs identically on CPU and GPU (if bs->valid is device-only, dev->bs_valid_for_host copies the small bitmap). */
    {
        int any_adapt = 0;
        for (int32_t k = 0; k < K; k++) any_adapt |= p->stages[k].select.adapt_dof != 0;
        if (any_adapt) {
            uint64_t *valid_copy = NULL;
            vn_bandseries bs_v = *bs;
            if (dev && dev->bs_valid_for_host) {
                st = dev->bs_valid_for_host(dev_ctx, bs, &valid_copy);
                if (st != VN_OK) goto done;
                if (valid_copy) bs_v.valid = valid_copy;
            }
            p_adapt = (vn_plan *)malloc(sizeof *p_adapt);
            if (!p_adapt) { free(valid_copy); st = VN_ENOMEM; goto done; }
            *p_adapt = *p;
            for (int32_t k = 0; k < K; k++) {
                vn_select_spec *sel = &p_adapt->stages[k].select;
                if (!sel->adapt_dof) continue;
                const vn_stage_spec *Sk = &p->stages[k];
                const vn_spectra_spec *Sp = &p->spectra[Sk->spectra];
                int32_t n_prov = vn_spectra_segments(Sp, &bs_v, NULL, 0);
                int32_t N = Sk->N;
                if (n_prov < N || N < 1) {
                    vn_x_set_error("tile %lld: stage %d adapt_dof: provider has %d segments < N = %d", (long long)tile,
                                   k, n_prov, N);
                    free(valid_copy);
                    st = VN_EINVAL;
                    goto done;
                }
                if (Sp->weight_n > 0) {
                    /* Weighted adapt_dof: x_k = the weighted chi2 quantile at q_t over the ACTIVE terms'
                     * weight levels (gapseg.c vn_x_wchi2_isf); the null law of the tile's statistic is exactly
                     * sum_l w_l chi2(d_l active), so every tile keeps the per-template tail q_t. */
                    double wl[VN_WCHI2_MAX_LEVELS];
                    int64_t dl[VN_WCHI2_MAX_LEVELS];
                    int nl = vn_x_spectra_active_levels(Sp, &bs_v, (n_prov - N) / 2, N, wl, dl, VN_WCHI2_MAX_LEVELS);
                    if (nl < 0) {
                        vn_x_set_error("tile %lld: stage %d adapt_dof: weighted levels unavailable (> %d distinct weights?)",
                                       (long long)tile, k, VN_WCHI2_MAX_LEVELS);
                        free(valid_copy);
                        st = VN_EINVAL;
                        goto done;
                    }
                    int64_t dof = 0;
                    for (int l = 0; l < nl; l++) dof += dl[l];
                    if (dof >= 1 && dof < (int64_t)sel->dof) {
                        double xa = vn_x_wchi2_isf(sel->q_t, wl, dl, nl);
                        if (!isfinite(xa)) { free(valid_copy); st = VN_EINVAL; goto done; }
                        float xf = (float)xa;
                        if ((double)xf < xa) xf = nextafterf(xf, INFINITY);
                        if (xf < sel->x) sel->x = xf;
                        dof_adapt[k] = (int32_t)dof;
                    }
                    continue;
                }
                int64_t terms = vn_x_spectra_active_terms(Sp, &bs_v, (n_prov - N) / 2, N);
                if (terms < 0) { free(valid_copy); st = VN_EINVAL; goto done; }
                int64_t dof = 2 * terms;
                if (dof >= 1 && dof < (int64_t)sel->dof) {
                    double xa = vn_x_chi2_isf(sel->q_t, (int32_t)dof);
                    if (!isfinite(xa)) { free(valid_copy); st = VN_EINVAL; goto done; }
                    float xf = (float)xa;
                    if ((double)xf < xa) xf = nextafterf(xf, INFINITY); /* round up: tail <= q_t */
                    if (xf < sel->x) sel->x = xf;                        /* never above the plan's threshold */
                    dof_adapt[k] = (int32_t)dof;
                }
            }
            free(valid_copy);
            p = p_adapt;
        }
    }

    for (int32_t k = 0; k < K; k++) {
        const vn_stage_spec *S = &p->stages[k];
        vn_counters *C = &tc->stage[k];
        int32_t si = S->spectra;
        const vn_spectra_spec *SS = &p->spectra[si];
        double t0;
        vn_arena *A_bs = A_bs_io ? *A_bs_io : NULL;

        /* Allocate each spectra provider in its own arena so it can be freed as soon as its last_stage ends.
         * Skip computing an eager spectra provider at k > 0 when stage k-1 produced zero survivors: no child
         * can be evaluated at stage k or any later stage, so the spectra output is never read (bit-identical).
         * The zero-parent skip also suppresses the group-streamed F-stat provider (nothing to stream). */
        const int no_parents = (k > 0 && surv[k - 1].t.n == 0 && zero_parent_skip_enabled());
        int want_stream = !have_sp[si] && !no_parents && fstat_stream_eligible(p, k, si, dev, P);
        int need = (k == 0 || (!SS->lazy && !no_parents)) && !have_sp[si] && !want_stream;
        if (need) {
            size_t live_before = live_tile_bytes(A_surv, A_bs, A_sp);
            if (limit && live_before >= limit) {
                vn_x_set_error("tile %lld: spectra %s: %s", (long long)tile, p->spectra_info[si].id,
                               vn_strerror(VN_ENOMEM));
                st = VN_ENOMEM;
                goto done;
            }
            size_t sp_lim = limit ? (limit - live_before) : 0;
            if ((st = vn_arena_create(sp_lim, &A_sp[si])) != VN_OK) goto done;
            if (dev && dev->before_spectra) {
                int any_segsel_list = 0;
                for (int32_t j = 0; j < K; j++) {
                    /* host-read spectra: a segment list, or a host-only combiner (shared block table,
                     * lmax2) whose stage the device executor hands to the host loop; device-only spectra would
                     * leave the host a 64-byte placeholder */
                    const vn_stage_spec *Sj = &p->stages[j];
                    if (Sj->spectra == si &&
                        (Sj->segments.kind == VN_SEGSEL_LIST ||
                         (Sj->combine.kind == VN_COMB_COH_SEGCOMB &&
                          (Sj->combine.bt_P > 0 || (Sj->combine.stat != 0 && Sj->combine.stat != 1))))) {
                        any_segsel_list = 1;
                        break;
                    }
                }
                st = dev->before_spectra(dev_ctx, p, k, si, bs, any_segsel_list);
                if (st != VN_OK) goto done;
            }
            vn_rng_stream rs = vn_rng_stream_make(p->seed, (uint32_t)si, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT,
                                                  SS->rng_stream);
            t0 = vn_x_now_ns();
            st = P->spectra(SS, bs, geom, &rs, A_sp[si], &sp[si], C);
            double dt_sp = vn_x_now_ns() - t0;
            C->ns[VN_P_SPECTRA] += dt_sp;
            if (dev && dev->after_spectra) {
                vn_status ast = dev->after_spectra(dev_ctx, p, k, si, st == VN_OK ? &sp[si] : NULL, dt_sp);
                if (st == VN_OK && ast != VN_OK) st = ast;
            }
            size_t sp_pk = live_before + vn_arena_peak(A_sp[si]);
            if (sp_pk > peak_tile) peak_tile = sp_pk;
            if (st != VN_OK) {
                exec_wrap_error(st, "tile %lld: spectra %s", (long long)tile, p->spectra_info[si].id);
                goto done;
            }
            have_sp[si] = 1;
            evicted_sp[si] = 0;
        }
        /* Overlap hook: right after stage-0 spectra completes, device backend may prefetch next tile. */
        if (k == 0 && dev && dev->after_stage0_spectra) {
            st = dev->after_stage0_spectra(dev_ctx);
            if (st != VN_OK) goto done;
        }

        /* Check whether this lazy stage requests a longer read span (read_factor > 1) and extra data is available. */
        int want_zoom_bs = 0;
        double z_lo = 0.0, z_hi = 0.0;
        if (k > 0 && P == &vn_x_prims_real && d != NULL && SS->lazy && !have_sp[si] &&
            SS->read_factor > 1.0 && surv[k - 1].t.n > 0 && have_d_span) {
            double T_want = p->T_read > 0.0 ? p->T_read * SS->read_factor : 0.0;
            double T_spec = (double)(SS->n_seg > 0 ? SS->n_seg : 1) * SS->T_seg;
            if (T_spec > T_want) T_want = T_spec;
            double T_cur = (double)bs->n_samp * bs->dt;
            if (T_want > 0.0 && T_cur < T_want * (1.0 - 1.0e-6) && (d_hi - d_lo) > T_cur + t_sft_eff) {
                want_zoom_bs = 1;
                vn_x_compute_span_window(p->box.ref_time_gps, T_want, d_lo, d_hi, &z_lo, &z_hi);
            }
        }
        /* Free/evict the base band series early once neither this stage nor later stages need it. */
        int stage_k_needs_bs = (k > 0 && (SS->lazy || want_stream) && !have_sp[si] && !want_zoom_bs && !no_parents);
        if (no_parents || (!stage_k_needs_bs && !bs_still_needed(p, k, have_sp))) {
            if (!bs_evicted) {
                if (dev && dev->evict_bandseries) dev->evict_bandseries(dev_ctx, bs, 0);
                bs_evicted = 1;
            }
            if (A_bs_io && *A_bs_io) {
                vn_arena_destroy(*A_bs_io);
                *A_bs_io = NULL;
                A_bs = NULL;
                memset(bs, 0, sizeof *bs);
            }
        }

        if (want_zoom_bs) {
            size_t live_z0 = live_tile_bytes(A_surv, A_bs, A_sp);
            if (limit && live_z0 >= limit) {
                vn_x_set_error("tile %lld: stage %d zoom prep: %s", (long long)tile, k, vn_strerror(VN_ENOMEM));
                st = VN_ENOMEM;
                goto done;
            }
            size_t z_lim = limit ? (limit - live_z0) : 0;
            if ((st = vn_arena_create(z_lim, &A_bs_zoom)) != VN_OK) goto done;
            st = (dev && dev->prep_bandseries_span)
                     ? dev->prep_bandseries_span(dev_ctx, p, d, tile, geom, prep, hdr->dsha, z_lo, z_hi, A_bs_zoom,
                                                 &bs_zoom, C)
                     : vn_x_prep_bandseries_span(d, prep, &p->box, geom, z_lo, z_hi, A_bs_zoom, &bs_zoom, C);
            size_t z_pk = live_z0 + vn_arena_peak(A_bs_zoom);
            if (z_pk > peak_tile) peak_tile = z_pk;
            if (st != VN_OK) {
                vn_x_set_error("tile %lld: stage %d zoom prep: %s", (long long)tile, k, vn_strerror(st));
                goto done;
            }
            if (w2 && w2->inject && w2->n_inject > 0) {
                double ti0 = vn_x_now_ns();
                if (dev && dev->inject_bandseries) {
                    st = dev->inject_bandseries(dev_ctx, &bs_zoom, p, geom, w2->inject, w2->n_inject, nthr);
                } else {
                    vn_x_inject_bandseries_host(&bs_zoom, p, geom, w2->inject, w2->n_inject, nthr);
                }
                C->ns[VN_P_EXEC] += vn_x_now_ns() - ti0;
                if (st != VN_OK) goto done;
            }
        }

        size_t live_stage = live_tile_bytes(A_surv, A_bs, A_sp) + vn_arena_used(A_bs_zoom);
        if (limit && live_stage >= limit) { st = VN_ENOMEM; goto done; }
        size_t st_lim = limit ? (limit - live_stage) : 0;
        if ((st = vn_arena_create(st_lim, &A_st)) != VN_OK) goto done;

        int64_t Kb = o->cert_K ? o->cert_K[k] : S->bank.K_max;
        cf.K_bound[k] = Kb > 0 ? Kb : 0;
        cf.m_bound[k] = k > 0 ? S->bank.m_max : 0;
        cf.x_used[k] = S->select.x;
        cf.dof_used[k] = dof_adapt[k];
        vn_bank_tile bank;
        memset(&bank, 0, sizeof bank);
        /* R7 streams; a nested shift (map_offset_coarse) reuses the coarse (parent) stage's draws */
        int ks = (S->bank.shift == VN_SHIFT_NESTED && k > 0) ? k - 1 : k;
        vn_rng_stream rb = vn_rng_stream_make(p->seed, (uint32_t)ks, VN_RNG_TILE_BOX,
                                              ks ? VN_RNG_CHILD_SHIFT : VN_RNG_BANK_SHIFT,
                                              p->stages[ks].bank.rng_stream);
        st = P->bank_realise(S, &p->box, geom, &rb, &bank);
        if (st != VN_OK) { vn_x_set_error("tile %lld: stage %d bank: %s", (long long)tile, k, vn_strerror(st)); goto done; }

        vn_survivors cur;
        memset(&cur, 0, sizeof cur);
        size_t extra_k = 0;
        if (k == 0) {
            int64_t nb = -1;
            st = P->bank_count(&bank, &p->box, geom, &nb);
            if (st != VN_OK) { vn_x_set_error("tile %lld: stage 0 bank count: %s", (long long)tile, vn_strerror(st)); goto done; }
            if (Kb > 0 && nb > Kb) {
                vn_x_set_error("tile %lld: stage 0 bank has %lld templates > certified K %lld", (long long)tile,
                               (long long)nb, (long long)Kb);
                st = VN_ECONFORM;
                goto done;
            }
            if (dev && dev->before_combine_full && have_sp[si]) {
                st = dev->before_combine_full(dev_ctx, &sp[si]);
                if (st != VN_OK) goto done;
            }
            uint64_t tmpl0 = C->u[VN_U_TEMPLATE];
            t0 = vn_x_now_ns();
            vn_segspectra v0;
            st = stage_view(p, S, &sp[si], A_st, nthr, &v0);
            if (st != VN_OK) goto done; /* message set by stage_view (or VN_ENOMEM) */
            st = P->combine_full_bank(&S->combine, &v0, &bank, &p->box, geom, &S->select, A_st, &cur, C);
            double dt_cb = vn_x_now_ns() - t0;
            C->ns[VN_P_COMBINE_FULL] += dt_cb;
            if (dev && dev->after_combine_full) dev->after_combine_full(dev_ctx, &v0, cur.t.n, dt_cb);
            if (st != VN_OK) { exec_wrap_error(st, "tile %lld: stage 0 combine", (long long)tile); goto done; }
            uint64_t counted = C->u[VN_U_TEMPLATE] - tmpl0;
            cf.evaluated[0] = counted > (uint64_t)nb ? (int64_t)counted : nb;
        } else {
            vn_segspectra vk;
            const vn_segspectra *full = NULL;
            if (have_sp[si] && !no_parents) {
                if (dev && dev->before_combine_list) {
                    st = dev->before_combine_list(dev_ctx, &sp[si]);
                    if (st != VN_OK) goto done;
                }
                st = stage_view(p, S, &sp[si], A_st, nthr, &vk);
                if (st != VN_OK) goto done; /* message set by stage_view (or VN_ENOMEM) */
                full = &vk;
            }
            const vn_bandseries *bs_use = A_bs_zoom ? &bs_zoom : bs;
            exec_ctx X = {P, p, geom, bs_use, A_st, live_stage, limit, nthr, in_tile_pool, 0, dev, dev_ctx};
            int streamed = 0;
            if (want_stream && !have_sp[si]) {
                st = children_stage_fstat_stream(&X, k, &bank, &surv[k - 1], &cur, C, &cf);
                if (st == VN_OK) {
                    streamed = 1;
                } else if (st == VN_ENOTIMPL) {
                    /* Seamless fallback to eager spectra + children_stage. */
                    st = VN_OK;
                    size_t live_fb = live_tile_bytes(A_surv, A_bs, A_sp) + vn_arena_used(A_st);
                    if (limit && live_fb >= limit) {
                        vn_x_set_error("tile %lld: spectra %s: %s", (long long)tile, p->spectra_info[si].id,
                                       vn_strerror(VN_ENOMEM));
                        st = VN_ENOMEM;
                        goto done;
                    }
                    size_t sp_lim = limit ? (limit - live_fb) : 0;
                    if ((st = vn_arena_create(sp_lim, &A_sp[si])) != VN_OK) goto done;
                    vn_rng_stream rs = vn_rng_stream_make(p->seed, (uint32_t)si, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT,
                                                          SS->rng_stream);
                    t0 = vn_x_now_ns();
                    st = P->spectra(SS, bs_use, geom, &rs, A_sp[si], &sp[si], C);
                    C->ns[VN_P_SPECTRA] += vn_x_now_ns() - t0;
                    size_t sp_pk = live_fb + vn_arena_peak(A_sp[si]);
                    if (sp_pk > peak_tile) peak_tile = sp_pk;
                    if (st != VN_OK) {
                        exec_wrap_error(st, "tile %lld: spectra %s", (long long)tile, p->spectra_info[si].id);
                        goto done;
                    }
                    have_sp[si] = 1;
                    evicted_sp[si] = 0;
                    st = stage_view(p, S, &sp[si], A_st, nthr, &vk);
                    if (st != VN_OK) goto done;
                    full = &vk;
                    X.live_other = live_tile_bytes(A_surv, A_bs, A_sp) + vn_arena_used(A_bs_zoom);
                }
            }
            if (!streamed && st == VN_OK) {
            /* Shared (full-bank) evaluation of an incoherent list stage, EXACT twin of children_stage.
             * Plan selects it (combine.variant "shared"); VERNIER_SHARED_STAGES=<k,...|all> adds stages,
             * VERNIER_SHARED_STAGES=none forces the list path (A/B). */
            const char *sh_env = getenv("VERNIER_SHARED_STAGES");
            int sh_none = sh_env && strcmp(sh_env, "none") == 0;
            int sh_allowed = !(dev && dev->disallow_shared_stage) && !vn_gpu_is_active_backend();
            int want_sh = full && sh_allowed && !sh_none && (S->combine.variant == VN_VAR_SHARED || shared_env_wants(k));
            int sh_check = want_sh && shared_env_flag("VERNIER_SHARED_CHECK", 0);
            vn_survivors cur_sh;
            memset(&cur_sh, 0, sizeof cur_sh);
            int64_t ev_sh = 0;
            if (want_sh && sh_check && getenv("VERNIER_SHARED_CHECK")[0] == '2') {
                vn_plan *pc = (vn_plan *)malloc(sizeof *pc);
                if (!pc) { st = VN_ENOMEM; goto done; }
                *pc = *p;
                pc->stages[k].select.x = -INFINITY;
                size_t mk2 = vn_arena_mark(A_st);
                exec_ctx X2 = X;
                X2.p = pc;
                vn_survivors a2, b2;
                memset(&a2, 0, sizeof a2);
                memset(&b2, 0, sizeof b2);
                vn_conformance cf2 = cf;
                vn_counters C2;
                memset(&C2, 0, sizeof C2);
                vn_status s2 = shared_stage(&X2, k, &bank, full, &surv[k - 1], &b2, &C2, &cf2);
                int64_t ev2 = cf2.evaluated[k];
                if (s2 == VN_OK) s2 = children_stage(&X2, k, &bank, full, &surv[k - 1], &a2, &C2, &cf2);
                if (s2 == VN_OK) {
                    int64_t mm = S->bank.m_max > 0 ? S->bank.m_max : 64, bpc = VN_X_CHILD_TARGET / mm;
                    if (bpc < 1) bpc = 1;
                    if (bpc > VN_X_MAX_BATCH) bpc = VN_X_MAX_BATCH;
                    fprintf(stderr, "SHARED_CHECK2 (threshold -inf, all children) ");
                    shared_check_report(tile, k, &a2, &b2, cf2.evaluated[k], ev2, bpc);
                } else {
                    fprintf(stderr, "SHARED_CHECK2 tile %lld stage %d: status %d\n", (long long)tile, k, (int)s2);
                }
                vn_arena_release(A_st, mk2);
                free(pc);
            }
            if (want_sh) {
                st = shared_stage(&X, k, &bank, full, &surv[k - 1], sh_check ? &cur_sh : &cur, C, &cf);
                ev_sh = cf.evaluated[k];
                if (st == VN_ENOTIMPL) {
                    want_sh = 0;
                    sh_check = 0;
                    st = VN_OK;
                }
            }
            if (st == VN_OK && (!want_sh || sh_check)) st = children_stage(&X, k, &bank, full, &surv[k - 1], &cur, C, &cf);
            if (st == VN_OK && sh_check) {
                int64_t mm = S->bank.m_max > 0 ? S->bank.m_max : 64, bpc = VN_X_CHILD_TARGET / mm;
                if (bpc < 1) bpc = 1;
                if (bpc > VN_X_MAX_BATCH) bpc = VN_X_MAX_BATCH;
                shared_check_report(tile, k, &cur, &cur_sh, cf.evaluated[k], ev_sh, bpc);
            }
            }
            extra_k = X.stage_extra_peak;
            if (A_bs_zoom) {
                if (dev && dev->evict_bandseries) dev->evict_bandseries(dev_ctx, &bs_zoom, 1);
                vn_arena_destroy(A_bs_zoom);
                A_bs_zoom = NULL;
                memset(&bs_zoom, 0, sizeof bs_zoom);
            }
            if (st != VN_OK) {
                if (st == VN_ECONFORM)
                    vn_x_set_error("tile %lld: stage %d: a parent has more than m_max = %lld children", (long long)tile,
                                   k, (long long)S->bank.m_max);
                goto done;
            }
            if (dev && dev->after_combine_list_stage && full) dev->after_combine_list_stage(dev_ctx, full);
        }

        /* Free/evict bs now if stage k was the last lazy consumer of bs. */
        if (!bs_still_needed(p, k, have_sp)) {
            if (!bs_evicted) {
                if (dev && dev->evict_bandseries) dev->evict_bandseries(dev_ctx, bs, 0);
                bs_evicted = 1;
            }
            if (A_bs_io && *A_bs_io) {
                vn_arena_destroy(*A_bs_io);
                *A_bs_io = NULL;
                A_bs = NULL;
                memset(bs, 0, sizeof *bs);
            }
        }
        if (Kb > 0 && cf.evaluated[k] > Kb) {
            vn_x_set_error("tile %lld: stage %d evaluated %lld templates > certified K %lld", (long long)tile, k,
                           (long long)cf.evaluated[k], (long long)Kb);
            st = VN_ECONFORM;
            goto done;
        }
        if (Kb <= 0) counts_ok = 0;
        if (k > 0 && S->bank.m_max <= 0) counts_ok = 0;

        /* Evict stage-local spectra from device VRAM immediately after combine (before select allocates). */
        if (dev && dev->evict_spectra) {
            for (int32_t j = 0; j < p->n_spectra; j++) {
                if (have_sp[j] && !evicted_sp[j] && p->spectra_info[j].last_stage <= k) {
                    dev->evict_spectra(dev_ctx, &sp[j]);
                    evicted_sp[j] = 1;
                }
            }
        }

        vn_select_stats ss;
        memset(&ss, 0, sizeof ss);
        double sel_ns_prev = C->ns[VN_P_SELECT];
        t0 = vn_x_now_ns();
        /* R3: survivors outside the padded box are flagged (vn_select_apply drops them).
         * Skipped for stage-0 full-bank INCOH_DIRECT on the real primitives:
         * that stage enumerates exactly the lattice points of
         * vn__region_make(bank, box, tile, tile_faces = 1) clamped to the bank's c box, with c[3] = 0 (CPU
         * vn_bank_column / incoh_column_fast, GPU id_column / k_id_enum with the bit-exact device mirror of
         * column_range_clamped); the box region below (tile_faces = 0) has the same anchor, tile offset and box
         * half-spaces minus the tile faces, so every such point satisfies vn__region_contains: the scan never flags one.
         * VERNIER_STAGE0_OOB_SCAN=1 restores the scan; VERNIER_STAGE0_OOB_CHECK=1 runs it and fails if it flags any. */
        int oob_skip = 0, oob_check = 0;
        if (k == 0 && S->combine.kind == VN_COMB_INCOH_DIRECT && P == &vn_x_prims_real && bank.kind != VN_BANK_CHILDREN) {
            const char *e_scan = getenv("VERNIER_STAGE0_OOB_SCAN");
            const char *e_chk = getenv("VERNIER_STAGE0_OOB_CHECK");
            oob_check = (e_chk && e_chk[0] == '1');
            oob_skip = !oob_check && !(e_scan && e_scan[0] == '1');
        }
        if (cur.flags && cur.t.n > 0 && !oob_skip) {
            int64_t n_cur = cur.t.n;
            vn__region box_reg;
            int fast_box = (P == &vn_x_prims_real && vn__region_make(&bank, &p->box, geom, 0, &box_reg) == VN_OK);
            if (fast_box) {
#pragma omp parallel for num_threads(nthr) if (n_cur > 4096 && nthr > 1)
                for (int64_t i = 0; i < n_cur; i++) {
                    int32_t c3 = cur.t.c[3] ? cur.t.c[3][i] : 0;
                    if (c3 != 0) { cur.flags[i] |= VN_SF_OUT_OF_BOX; continue; }
                    int64_t Npt[3] = {
                        (int64_t)(cur.t.c[0] ? cur.t.c[0][i] : 0) + box_reg.nt[0],
                        (int64_t)(cur.t.c[1] ? cur.t.c[1][i] : 0) + box_reg.nt[1],
                        (int64_t)(cur.t.c[2] ? cur.t.c[2][i] : 0) + box_reg.nt[2],
                    };
                    if (!vn__region_contains(&bank, &box_reg, Npt)) cur.flags[i] |= VN_SF_OUT_OF_BOX;
                }
            } else {
#pragma omp parallel for num_threads(nthr) if (n_cur > 4096 && nthr > 1)
                for (int64_t i = 0; i < n_cur; i++) {
                    int32_t c[VN_NDIM];
                    for (int d = 0; d < VN_NDIM; d++) c[d] = cur.t.c[d] ? cur.t.c[d][i] : 0;
                    if (!P->bank_contains(&bank, &p->box, geom, c, 0)) cur.flags[i] |= VN_SF_OUT_OF_BOX;
                }
            }
            if (oob_check) {
                int64_t n_flag = 0;
                for (int64_t i = 0; i < n_cur; i++) n_flag += (cur.flags[i] & VN_SF_OUT_OF_BOX) != 0;
                if (n_flag) {
                    vn_x_set_error("tile %lld: stage 0: %lld full-bank survivors outside the box region (internal invariant "
                                   "violated)", (long long)tile, (long long)n_flag);
                    st = VN_EINTERNAL;
                    goto done;
                }
            }
        }
        st = P->select_apply(&S->select, &cur, A_st, &ss, C);
        if (st == VN_OK && !(dev && dev->select_already_sorts)) st = P->survivors_sort(&cur, A_st);
        double dt_sel = vn_x_now_ns() - t0;
        /* Avoid double-counting: vn_select_apply / vn_gpu_select_apply already added to C->ns[VN_P_SELECT]. */
        C->ns[VN_P_SELECT] = sel_ns_prev + dt_sel;
        if (dev && dev->on_select_done) dev->on_select_done(dev_ctx, dt_sel);
        if (st != VN_OK) { exec_wrap_error(st, "tile %lld: stage %d select", (long long)tile, k); goto done; }
        cur.stage = k;
        if (k < K - 1 && ss.n_declared > 0) {
            st = declare_follow(&cur, declare_follow_n());
            if (st != VN_OK) { exec_wrap_error(st, "tile %lld: stage %d declare-follow", (long long)tile, k); goto done; }
        }

        size_t st_pk = live_stage + vn_arena_peak(A_st);
        if (live_stage + extra_k > st_pk) st_pk = live_stage + extra_k;
        if (st_pk > peak_tile) peak_tile = st_pk;

        /* Release spectra provider arena(s) whose last_stage <= k BEFORE copying compacted survivors into A_surv. */
        for (int32_t j = 0; j < p->n_spectra; j++) {
            if (have_sp[j] && p->spectra_info[j].last_stage <= k) {
                vn_arena_destroy(A_sp[j]);
                A_sp[j] = NULL;
                have_sp[j] = 0;
                evicted_sp[j] = 0;
                memset(&sp[j], 0, sizeof sp[j]);
            }
        }
        /* Copy only the post-select survivors into A_surv and release the entire stage arena A_st. */
        st = vn_survivors_alloc(A_surv, cur.t.n, k, &surv[k]);
        if (st != VN_OK) { vn_x_set_error("tile %lld: stage %d: compaction: %s", (long long)tile, k, vn_strerror(st)); goto done; }
        copy_survivors(&surv[k], &cur);
        {
            size_t now_pk = live_tile_bytes(A_surv, A_bs, A_sp) + vn_arena_used(A_st);
            if (now_pk > peak_tile) peak_tile = now_pk;
            if (limit && now_pk > limit) {
                vn_x_set_error("tile %lld: stage %d: compaction: %s", (long long)tile, k, vn_strerror(VN_ENOMEM));
                st = VN_ENOMEM;
                goto done;
            }
        }
        vn_arena_destroy(A_st);
        A_st = NULL;

        cf.survivors[k] = surv[k].t.n;
        cf.cap_overflows[k] = ss.n_overflows;
        cf.clusters_declared[k] = ss.n_declared;
    }

    {
        double t0 = vn_x_now_ns();
        r = vn_x_tile_result_new(tile, vn_x_count_candidates(p, surv), K);
        if (!r) { st = VN_ENOMEM; goto done; }
        st = vn_x_build_candidates(p, geom, surv, r);
        if (st != VN_OK) goto done;
        tc->stage[K - 1].ns[VN_P_EXEC] += vn_x_now_ns() - t0;
    }
    cf.plan_hash_ok = hdr->plan_ok;
    cf.data_hash_ok = hdr->data_ok;
    cf.counts_ok = counts_ok;
    cf.thresholds_ok = !p->uncertifiable; /* thresholds are the plan's; empirical / drop_lowest are not certifiable */
    cf.certified = cf.plan_hash_ok && cf.data_hash_ok && cf.counts_ok && cf.thresholds_ok;
    tc->wall_ns = vn_x_now_ns() - w0_ns;
    tc->cpu_ns = ((in_tile_pool && nthr == 1) ? thread_cpu_ns() : cpu_ns()) - c0_ns;
    tc->peak_bytes = (int64_t)peak_tile;
    r->cnt = *tc;
    r->conf = cf;
    r->pass_reused = pass_reused;
    memcpy(r->plan_sha, p->sha256, VN_SHA256_HEX);
    memcpy(r->data_sha, hdr->dsha, VN_SHA256_HEX);
    memcpy(r->content_sha, hdr->csha, VN_SHA256_HEX);
    if (hdr->use_ck) {
        st = vn_x_checkpoint_write(o->checkpoint_dir, r);
        if (st != VN_OK) vn_x_set_error("tile %lld: cannot write the checkpoint in %s", (long long)tile, o->checkpoint_dir);
    }

done:
    if (A_bs_zoom) {
        if (dev && dev->evict_bandseries) dev->evict_bandseries(dev_ctx, &bs_zoom, 1);
        vn_arena_destroy(A_bs_zoom);
    }
    if (!bs_evicted && dev && dev->evict_bandseries) dev->evict_bandseries(dev_ctx, bs, 0);
    for (int32_t j = 0; j < p->n_spectra; j++) {
        if (have_sp[j] && !evicted_sp[j] && dev && dev->evict_spectra) dev->evict_spectra(dev_ctx, &sp[j]);
        vn_arena_destroy(A_sp[j]);
    }
    if (dev && dev->tile_stages_done) dev->tile_stages_done(dev_ctx);
    vn_arena_destroy(A_st);
    vn_arena_destroy(A_surv);
    free(p_adapt);
    if (st != VN_OK) {
        vn_tile_result_free(r);
        return st;
    }
    *out = r;
    return VN_OK;
}

static vn_status execute_tile_impl(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                   vn_x_exec_w2 *w2, int in_tile_pool, vn_tile_result **out) {
    vn_x_clear_error();
    if (out) *out = NULL;
    if (!p || !out) return VN_EINVAL;
    vn_exec_opts o;
    memset(&o, 0, sizeof o);
    if (opts) o = *opts;
    /* The curved braking region (box.fdd.region "curved") is CPU-only: a GPU request runs on the CPU */
    if (o.backend == VN_BACKEND_GPU && p->box.fdd_curved) o.backend = VN_BACKEND_AUTO;
    const vn_x_prims *P = vn_x_prims_current();
    if (!d && P == &vn_x_prims_real) {
        vn_x_set_error("vn_execute_tile: no data set");
        return VN_EINVAL;
    }
    /* ABI 5: binary_circ plans run through the separate binary module, not this executor */
    if (p->box.source != VN_SOURCE_ISOLATED) {
        vn_x_set_error("vn_execute_tile: box.source binary_circ is executed by the binary module (vernier.binary)");
        return VN_ENOTIMPL;
    }
    int64_t nt;
    vn_status st = vn_plan_n_tiles(p, d, &nt);
    if (st != VN_OK) return st;
    if (tile < 0 || tile >= nt) return VN_EINVAL;
    vn_tile_geom geom;
    if ((st = vn_plan_tile(p, d, tile, &geom)) != VN_OK) return st;

    vn_x_exec_hdr hdr;
    if ((st = vn_x_exec_validate_hdr(P, p, d, &o, &hdr)) != VN_OK) return st;
    if (hdr.use_ck) {
        vn_tile_result *r = NULL;
        vn_status cs = vn_x_checkpoint_read(o.checkpoint_dir, p, tile, hdr.dsha, hdr.csha, &r);
        if (cs == VN_EHASH) return VN_EHASH; /* message set by checkpoint_read */
        if (cs == VN_OK) {
            r->conf.plan_hash_ok = hdr.plan_ok;
            r->conf.data_hash_ok = hdr.data_ok;
            r->conf.certified = hdr.plan_ok && hdr.data_ok && r->conf.counts_ok && r->conf.thresholds_ok;
            *out = r;
            return VN_OK;
        }
    }

    /* Eligible GPU plans: route to the GPU prep/multi-tile wrapper (which calls back into vn_x_run_tile_stages). */
    if (o.backend == VN_BACKEND_GPU && P == &vn_x_prims_real &&
        (!w2 || !w2->prep_cache_dir) &&
        vn_gpu_plan_eligible(p)) {
        int gmode = vn_gpu_exec_get_mode();
        if (gmode == VN_GPU_EXEC_KERNEL_BY_KERNEL) {
            return vn_gpu_execute_tile_kbk_w2(p, d, tile, opts, w2, out);
        }
        return vn_gpu_execute_tile_w2(p, d, tile, opts, w2, out);
    }

    double w0 = vn_x_now_ns();
    size_t limit = o.arena_bytes ? o.arena_bytes : (size_t)p->max_ram_bytes;
    int nthr = o.nthreads > 0 ? o.nthreads : omp_get_max_threads();
    double c0 = (in_tile_pool && nthr == 1) ? thread_cpu_ns() : cpu_ns();
    int old_threads = omp_get_max_threads();

    const vn_x_dev_ops *dev = NULL;
    void *dev_ctx = NULL;
    if (o.backend == VN_BACKEND_GPU) {
        int gmode = vn_gpu_exec_get_mode();
        st = vn_gpu_mixed_begin(gmode == VN_GPU_EXEC_KERNEL_BY_KERNEL ? 1 : 0, &dev, &dev_ctx);
        if (st != VN_OK) return st;
        nthr = 1;
    }

    omp_set_num_threads(nthr);
    vn_prec_thread_init();

    const int use_tile_pool = (o.backend != VN_BACKEND_GPU);
    if (use_tile_pool) vn_x_arena_tile_begin(limit);

    vn_arena *A_bs = NULL;
    if ((st = vn_arena_create(limit, &A_bs)) != VN_OK) {
        if (use_tile_pool) vn_x_arena_tile_end();
        if (dev_ctx) vn_gpu_mixed_end(dev_ctx);
        omp_set_num_threads(old_threads);
        return st;
    }
    vn_tile_counters tc;
    memset(&tc, 0, sizeof tc);
    tc.n_stages = p->n_stages;
    vn_bandseries bs;
    memset(&bs, 0, sizeof bs);
    size_t peak_init = 0;

    /* I10: pass the decoder-derived class-aligned output rate fs for this tile to prep. */
    vn_prep_spec prep = p->prep;
    double tile_fs = vn_x_tile_fs(p, &geom);
    if (tile_fs < 0.0) {
        vn_x_set_error("tile %lld: spectra providers have no compatible FFT size class rate (I10)", (long long)tile);
        st = VN_ECONFORM;
        goto done;
    }
    if (geom.band_hz > 0.0) prep.fs_over_band = tile_fs / geom.band_hz;

    int have_d_span = 0, base_sliced = 0;
    double d_lo = 0.0, d_hi = 0.0, base_lo = 0.0, base_hi = 0.0;
    vn_x_data_base_span(P, p, d, &have_d_span, &d_lo, &d_hi, &base_sliced, &base_lo, &base_hi);

    int pass_reused = 0;
    const char *bcsha = (w2 && w2->base_content_sha && w2->base_content_sha[0]) ? w2->base_content_sha : hdr.csha;
    if (w2 && w2->prep_cache_dir && w2->prep_cache_dir[0] && bcsha && bcsha[0]) {
        char pkey[VN_SHA256_HEX];
        prep_cache_key(p, &prep, &geom, hdr.dsha, bcsha, base_sliced, base_lo, base_hi, pkey);
        double tp0 = vn_x_now_ns();
        vn_status cs = bs_mru_load(pkey, A_bs, &bs);
        if (cs == VN_EIO) {
            cs = bs_disk_read(w2->prep_cache_dir, pkey, tile, A_bs, &bs);
            if (cs == VN_OK) bs_mru_store(pkey, &bs);
        }
        if (cs == VN_ENOMEM) {
            st = VN_ENOMEM;
            vn_x_set_error("tile %lld: prep cache: %s", (long long)tile, vn_strerror(st));
            goto done;
        }
        if (cs == VN_OK) {
            pass_reused = 1;
            tc.prep.ns[VN_P_EXEC] += vn_x_now_ns() - tp0;
        } else {
            st = base_sliced ? vn_x_prep_bandseries_span_mode(d, &prep, &p->box, &geom, base_lo, base_hi, base_sliced == 2,
                                                              A_bs, &bs, &tc.prep)
                             : P->prep_bandseries(d, &prep, &p->box, &geom, A_bs, &bs, &tc.prep);
            if (vn_arena_peak(A_bs) > peak_init) peak_init = vn_arena_peak(A_bs);
            if (st != VN_OK) { exec_wrap_error(st, "tile %lld: prep", (long long)tile); goto done; }
            if (dev && dev->ensure_bandseries_host) dev->ensure_bandseries_host(dev_ctx, &bs);
            (void)bs_disk_write(w2->prep_cache_dir, pkey, tile, &bs);
            bs_mru_store(pkey, &bs);
        }
    } else {
        st = base_sliced ? vn_x_prep_bandseries_span_mode(d, &prep, &p->box, &geom, base_lo, base_hi, base_sliced == 2,
                                                          A_bs, &bs, &tc.prep)
                         : P->prep_bandseries(d, &prep, &p->box, &geom, A_bs, &bs, &tc.prep);
        if (st != VN_OK) { exec_wrap_error(st, "tile %lld: prep", (long long)tile); goto done; }
    }
    if (vn_arena_peak(A_bs) > peak_init) peak_init = vn_arena_peak(A_bs);
    if (w2 && w2->inject && w2->n_inject > 0) {
        double ti0 = vn_x_now_ns();
        if (dev && dev->inject_bandseries) {
            st = dev->inject_bandseries(dev_ctx, &bs, p, &geom, w2->inject, w2->n_inject, nthr);
        } else {
            vn_x_inject_bandseries_host(&bs, p, &geom, w2->inject, w2->n_inject, nthr);
        }
        tc.prep.ns[VN_P_EXEC] += vn_x_now_ns() - ti0;
        if (st != VN_OK) goto done;
    }
    if (w2) w2->pass_reused = pass_reused;

    st = vn_x_run_tile_stages(P, p, d, &prep, &geom, tile, &o, w2, &hdr,
                              have_d_span, d_lo, d_hi, nthr, in_tile_pool, limit,
                              &A_bs, &bs, &tc, w0, c0, pass_reused, peak_init,
                              dev, dev_ctx, out);

done:
    vn_arena_destroy(A_bs);
    if (use_tile_pool) vn_x_arena_tile_end();
    if (dev_ctx) vn_gpu_mixed_end(dev_ctx);
    omp_set_num_threads(old_threads);
    return st;
}
