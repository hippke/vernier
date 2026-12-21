/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * sft_v3.c -- native reader of LAL SFT files, versions 2 and 3 (no LAL at run time).
 *
 * Block layout (little endian, LIGO-T040164 v2 / LALSuite 7 v3): REAL8 version, INT4 gps_sec, INT4 gps_nsec, REAL8 tbase,
 * INT4 first_frequency_index, INT4 nsamples, UINT8 crc64, CHAR detector[2], UINT2 windowspec (v3; padding in v2),
 * INT4 comment_length; then the comment (comment_length bytes) and nsamples COMPLEX8 bins. A file holds one or more
 * blocks (merged SFT files). Bins are returned as stored (LAL normalisation E|X|^2 = T_sft S_n / 2); the fp64
 * ingress rescaling (prec.h R3) is done by the pass.
 */
#include <errno.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "prep_internal.h"

static int rd(FILE *f, int64_t off, void *dst, size_t n) {
    if (fseeko(f, (off_t)off, SEEK_SET) != 0) return -1;
    return fread(dst, 1, n, f) == n ? 0 : -1;
}

static vn_status parse_header(const uint8_t *h, vn_sft_entry *e) {
    double ver, tb;
    int32_t sec, nsec, fi, ns, cl;
    uint64_t crc;
    uint16_t ws;
    memcpy(&ver, h, 8); memcpy(&sec, h + 8, 4); memcpy(&nsec, h + 12, 4); memcpy(&tb, h + 16, 8);
    memcpy(&fi, h + 24, 4); memcpy(&ns, h + 28, 4); memcpy(&crc, h + 32, 8); memcpy(&ws, h + 42, 2);
    memcpy(&cl, h + 44, 4);
    if (!(ver == 2.0 || ver == 3.0)) return VN_EFORMAT;
    if (!(tb > 0.0) || ns <= 0 || fi < 0 || cl < 0 || nsec < 0 || nsec >= 1000000000) return VN_EFORMAT;
    e->t_start = (double)sec + 1e-9 * (double)nsec;
    e->T_sft = tb;
    e->k0 = fi;
    e->n_bins = ns;
    e->comment_len = cl;
    e->crc = crc;
    e->detector[0] = (char)h[40];
    e->detector[1] = (char)h[41];
    e->detector[2] = e->detector[3] = '\0';
    e->windowspec = ver == 3.0 ? ws : 0;
    return VN_OK;
}

vn_status vn__sft_scan(const char *const *paths, int64_t n_paths, vn_sft_entry **out, int64_t *n_out) {
    if (!paths || n_paths <= 0 || !out || !n_out) return VN_EINVAL;
    *out = NULL;
    *n_out = 0;
    int64_t cap = 64, n = 0;
    vn_sft_entry *v = (vn_sft_entry *)malloc(sizeof(vn_sft_entry) * (size_t)cap);
    if (!v) return VN_ENOMEM;
    for (int64_t p = 0; p < n_paths; p++) {
        if (!paths[p]) { free(v); return VN_EINVAL; }
        FILE *f = fopen(paths[p], "rb");
        if (!f) { free(v); return VN_EIO; }
        fseeko(f, 0, SEEK_END);
        int64_t size = (int64_t)ftello(f), off = 0;
        while (off < size) {
            uint8_t h[VN_SFT_HEADER_BYTES];
            vn_sft_entry e;
            vn_status st = VN_OK;
            if (off + VN_SFT_HEADER_BYTES > size || rd(f, off, h, sizeof h) != 0) st = VN_EFORMAT;
            if (st == VN_OK) st = parse_header(h, &e);
            if (st == VN_OK && off + VN_SFT_HEADER_BYTES + e.comment_len + 8 * (int64_t)e.n_bins > size)
                st = VN_EFORMAT;
            if (st != VN_OK) { fclose(f); free(v); return st; }
            e.path = (int32_t)p;
            e.offset = off;
            if (n == cap) {
                cap *= 2;
                vn_sft_entry *w = (vn_sft_entry *)realloc(v, sizeof(vn_sft_entry) * (size_t)cap);
                if (!w) { fclose(f); free(v); return VN_ENOMEM; }
                v = w;
            }
            v[n++] = e;
            off += VN_SFT_HEADER_BYTES + e.comment_len + 8 * (int64_t)e.n_bins;
        }
        fclose(f);
    }
    *out = v;
    *n_out = n;
    return VN_OK;
}

vn_status vn__sft_read_bins(FILE *f, const vn_sft_entry *e, int64_t k_lo, int32_t n, vn_cf32 *dst) {
    if (k_lo < e->k0 || k_lo + n > e->k0 + e->n_bins || n < 0) return VN_EFORMAT;
    int64_t off = e->offset + VN_SFT_HEADER_BYTES + e->comment_len + 8 * (k_lo - e->k0);
    if (rd(f, off, dst, 8 * (size_t)n) != 0) return VN_EIO;
    for (int32_t i = 0; i < n; i++) {
        if (!isfinite(dst[i].re) || !isfinite(dst[i].im)) {
            vn_x_set_error("vn_sft_read: non-finite SFT bin for detector %.2s at bin %d (k=%lld)",
                           e->detector, (int)i, (long long)(k_lo + i));
            return VN_EINVAL;
        }
    }
    return VN_OK;
}

vn_status vn__sft_check_crc(const char *path, int64_t offset) {
    if (!path) return VN_EINVAL;
    FILE *f = fopen(path, "rb");
    if (!f) return VN_EIO;
    uint8_t h[VN_SFT_HEADER_BYTES];
    vn_sft_entry e;
    vn_status st = rd(f, offset, h, sizeof h) == 0 ? parse_header(h, &e) : VN_EIO;
    if (st == VN_OK) {
        size_t nb = (size_t)e.comment_len + 8 * (size_t)e.n_bins;
        uint8_t *buf = (uint8_t *)malloc(nb ? nb : 1);
        if (!buf) st = VN_ENOMEM;
        else if (rd(f, offset + VN_SFT_HEADER_BYTES, buf, nb) != 0) st = VN_EIO;
        else {
            memset(h + 32, 0, 8);
            uint64_t c = vn__crc64(h, sizeof h, ~0ULL);
            c = vn__crc64(buf, nb, c);
            st = c == e.crc ? VN_OK : VN_EFORMAT;
        }
        free(buf);
    }
    fclose(f);
    return st;
}

static int cmp_entry_time(const void *a, const void *b) {
    double x = ((const vn_sft_entry *)a)->t_start, y = ((const vn_sft_entry *)b)->t_start;
    return (x > y) - (x < y);
}

vn_status vn_sft_read(const char *const *paths, int64_t n_paths, const char *detector, double f_lo, double f_hi,
                      vn_arena *arena, vn_sft_read_result *out, vn_counters *cnt) {
    vn_x_clear_error();
    if (!paths || n_paths <= 0 || !detector || !arena || !out || !(f_hi >= f_lo) || !isfinite(f_lo) ||
        !isfinite(f_hi) || f_lo < 0) {
        vn_x_set_error("vn_sft_read: invalid arguments or frequency band");
        return VN_EINVAL;
    }
    double t_start_ns = vn__now_ns();
    memset(out, 0, sizeof *out);
    vn_sft_entry *all = NULL;
    int64_t n_all = 0;
    vn_status st = vn__sft_scan(paths, n_paths, &all, &n_all);
    if (st != VN_OK) return st;
    int64_t n = 0;
    for (int64_t i = 0; i < n_all; i++)
        if (strncmp(all[i].detector, detector, 2) == 0) all[n++] = all[i];
    if (n == 0) { free(all); return VN_EINVAL; }
    qsort(all, (size_t)n, sizeof *all, cmp_entry_time);
    double T = all[0].T_sft;
    for (int64_t i = 1; i < n; i++)
        if (all[i].T_sft != T || all[i].t_start == all[i - 1].t_start) { free(all); return VN_EFORMAT; }
    if (f_hi * T > (double)INT64_MAX * 0.5) {
        free(all);
        vn_x_set_error("vn_sft_read: frequency range exceeds int64 bin index");
        return VN_EINVAL;
    }
    int64_t k_lo = (int64_t)ceil(f_lo * T - 1e-9), k_hi = (int64_t)floor(f_hi * T + 1e-9);
    if (k_hi < k_lo) { free(all); vn_x_set_error("vn_sft_read: empty frequency bin range"); return VN_EINVAL; }
    int64_t nb64 = k_hi - k_lo + 1;
    if (nb64 > INT32_MAX) {
        free(all);
        vn_x_set_error("vn_sft_read: requested bin count %lld exceeds INT32_MAX", (long long)nb64);
        return VN_EINVAL;
    }
    int32_t nb = (int32_t)nb64;
    if ((uint64_t)n > (uint64_t)(SIZE_MAX / sizeof(vn_gps_t)) ||
        (uint64_t)n > (uint64_t)(SIZE_MAX / (sizeof(vn_cf32) * (size_t)nb))) {
        free(all);
        return VN_ENOMEM;
    }
    vn_gps_t *ts = (vn_gps_t *)vn_arena_alloc(arena, sizeof(vn_gps_t) * (size_t)n, 0);
    vn_cf32 *bins = (vn_cf32 *)vn_arena_alloc(arena, sizeof(vn_cf32) * (size_t)n * (size_t)nb, 0);
    if (!ts || !bins) { free(all); return VN_ENOMEM; }
    vn_sha256_ctx sha;
    vn__sha256_init(&sha);
    int32_t cur = -1;
    FILE *f = NULL;
    for (int64_t i = 0; i < n && st == VN_OK; i++) {
        if (all[i].path != cur) {
            if (f) fclose(f);
            cur = all[i].path;
            f = fopen(paths[cur], "rb");
            if (!f) { st = VN_EIO; break; }
        }
        ts[i] = all[i].t_start;
        st = vn__sft_read_bins(f, &all[i], k_lo, nb, bins + (size_t)i * (size_t)nb);
        if (st == VN_OK) {
            uint8_t h[VN_SFT_HEADER_BYTES];
            if (rd(f, all[i].offset, h, sizeof h) != 0) st = VN_EIO;
            vn__sha256_update(&sha, h, sizeof h);
            vn__sha256_update(&sha, bins + (size_t)i * (size_t)nb, 8 * (size_t)nb);
        }
    }
    if (f) fclose(f);
    free(all);
    if (st != VN_OK) return st;
    vn_sft_block *b = &out->block;
    b->detector[0] = detector[0];
    b->detector[1] = detector[1];
    b->detector[2] = b->detector[3] = '\0';
    b->n_sft = n;
    b->T_sft = T;
    b->df = 1.0 / T;
    b->k0 = k_lo;
    b->n_bins = nb;
    b->t_start = ts;
    b->bins = bins;
    b->sqrt_sn = NULL;
    vn__sha256_hex(&sha, out->path_sha256);
    if (cnt) {
        vn_count(cnt, VN_U_SFT_BIN_READ, (uint64_t)n * (uint64_t)nb);
        cnt->ns[VN_P_SFT_READ] += vn__now_ns() - t_start_ns;
    }
    return VN_OK;
}
