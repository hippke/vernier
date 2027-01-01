/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Internal header of the executor package: SHA-256, JSON reader, decoded plan, primitive table, tile results.
 * Not included by other packages. Symbols with the prefix vn_x_ are exported for tests and the Python layer only;
 * they are not part of the frozen ABI (include/vernier.h). */
#ifndef VN_EXEC_INTERNAL_H
#define VN_EXEC_INTERNAL_H

#include <stddef.h>
#include <stdint.h>

#include "vernier.h"

/* ---- SHA-256: src/core (one copy for the library) -------------------------------------------------------------- */
#include "../core/vn_sha256.h"

/* ---- JSON (RFC 8259 reader; DOM in a pool freed at once) ------------------------------------------------------ */
typedef enum { VJ_NULL = 0, VJ_BOOL, VJ_NUM, VJ_STR, VJ_ARR, VJ_OBJ } vj_type;

typedef struct vj_node {
    vj_type type;
    int b;                 /* VJ_BOOL */
    double num;            /* VJ_NUM: value (correctly rounded, C locale) */
    int is_int;            /* VJ_NUM: token without fraction/exponent and |value| < 2^64 */
    int neg;               /* VJ_NUM, is_int: sign */
    uint64_t mag;          /* VJ_NUM, is_int: magnitude */
    const char *str;       /* VJ_STR: NUL-terminated UTF-8 (may contain NUL from \u0000: len is authoritative) */
    size_t len;
    struct vj_node *kids;  /* VJ_ARR, VJ_OBJ: [n] */
    const char **keys;     /* VJ_OBJ: [n] */
    int n;
} vj_node;

typedef struct vj_pool vj_pool;

/* Parses json[0..n); VN_EFORMAT with a message in err on malformed input (duplicate keys included). */
vn_status vj_parse(const char *json, size_t n, vj_pool **pool, const vj_node **root, char *err, size_t errlen);
void vj_free(vj_pool *pool);
const vj_node *vj_get(const vj_node *obj, const char *key);

/* ---- decoded plan ---------------------------------------------------------------------------------------------- */
typedef struct {
    char id[64];
    int32_t first_stage, last_stage;   /* stages using the provider (-1: unused) */
} vn_x_spectra_info;

struct vn_plan {
    char sha256[VN_SHA256_HEX];
    vn_box box;
    vn_prep_spec prep;
    int32_t n_spectra, n_stages;
    vn_spectra_spec spectra[VN_MAX_SPECTRA];
    vn_x_spectra_info spectra_info[VN_MAX_SPECTRA];
    vn_stage_spec stages[VN_MAX_STAGES];
    uint64_t seed;
    /* data section */
    int32_t n_det;
    char detectors[VN_MAX_DET][4];
    double window_gps[2];
    double T_read, T_sft;
    char layout_sha256[VN_SHA256_HEX];     /* "" if null */
    char line_mask_sha256[VN_SHA256_HEX];  /* "" if null */
    int64_t max_ram_bytes;                 /* cost.max_ram_bytes, 0 if absent */
    int32_t uncertifiable;                 /* empirical selector or drop_lowest cap */
    int32_t *seglists;                     /* storage of every segments.list (owned) */
    /* Per-tile boxes with fd tiling cut each f tile's own fd range into n_fd(i_f) = ceil(H(i_f) / dfd) cells,
       so tile ids are f-major with a variable cell count: pt_off[i_f] = first tile id of f tile i_f (n_f + 1 entries,
       owned; NULL when the tiling is the regular grid) */
    int64_t *pt_off;
    int64_t pt_nf;
};
/* Per-tile boxes: build p->pt_off (plan decoder, after derive); VN_OK also when not needed */
vn_status vn_x_per_tile_offsets(vn_plan *p);

/* Thread-local message of the last plan or execution error (empty if none). Not part of the frozen ABI. */
const char *vn_x_last_error(void);
void vn_x_set_error(const char *fmt, ...);
void vn_x_clear_error(void);

/* Intra-tile arena chunk pool bracket (CPU-only, 100% drained on tile exit; src/core/arena.c). */
void vn_x_arena_tile_begin(size_t max_bytes);
void vn_x_arena_tile_end(void);

/* ---- primitive table ------------------------------------------------------------------------------------------- */
typedef struct {
    const char *name;
    vn_status (*data_layout_sha256)(const vn_data *, char *);
    vn_status (*prep_bandseries)(const vn_data *, const vn_prep_spec *, const vn_box *, const vn_tile_geom *,
                                 vn_arena *, vn_bandseries *, vn_counters *);
    vn_status (*spectra)(const vn_spectra_spec *, const vn_bandseries *, const vn_tile_geom *, const vn_rng_stream *,
                         vn_arena *, vn_segspectra *, vn_counters *);
    vn_status (*spectra_lazy)(const vn_spectra_spec *, const vn_bandseries *, const vn_tile_geom *,
                              const vn_spectra_request *, int64_t, vn_arena *, vn_segspectra *, vn_counters *);
    /* Full bank enumerated with vn_bank_column on (box, tile) */
    vn_status (*combine_full_bank)(const vn_combine_spec *, const vn_segspectra *, const vn_bank_tile *,
                                   const vn_box *, const vn_tile_geom *,
                                   const vn_select_spec *, vn_arena *, vn_survivors *, vn_counters *);
    vn_status (*combine_list)(const vn_combine_spec *, const vn_segspectra *, const vn_templates *, float *,
                              vn_counters *);
    vn_status (*bank_realise)(const vn_stage_spec *, const vn_box *, const vn_tile_geom *, const vn_rng_stream *,
                              vn_bank_tile *);
    vn_status (*bank_count)(const vn_bank_tile *, const vn_box *, const vn_tile_geom *, int64_t *);
    /* ABI 3 (R4): children clipped to the padded box, max children of one parent before the clip */
    vn_status (*children)(const vn_stage_spec *, const vn_bank_tile *, const vn_stage_spec *, const vn_survivors *,
                          int64_t, int64_t, const vn_box *, const vn_tile_geom *, vn_arena *, vn_templates *,
                          vn_counters *, int64_t *);
    /* ABI 3 (R3): padded-box membership for the out-of-box flag */
    int (*bank_contains)(const vn_bank_tile *, const vn_box *, const vn_tile_geom *, const int32_t *, int);
    vn_status (*select_apply)(const vn_select_spec *, vn_survivors *, vn_arena *, vn_select_stats *, vn_counters *);
    /* ABI 3 (R6): sort with scratch from the stage arena */
    vn_status (*survivors_sort)(vn_survivors *, vn_arena *);
} vn_x_prims;

extern const vn_x_prims vn_x_prims_real;
extern const vn_x_prims vn_x_prims_mock;
const vn_x_prims *vn_x_prims_current(void);

/* Test hook (exported, not in vernier.h): on = 1 selects the synthetic mock primitives (src/exec/mock.c) for every
 * later vn_execute_tile of this process, on = 0 the real ones. crash_tile >= 0 makes the mock prep _exit(77) when it
 * prepares that tile (killed-tile tests). Returns the previous setting. Not thread-safe: call before running tiles. */
int vn_x_exec_mock(int on, int64_t crash_tile);
extern int64_t vn_x_mock_crash_tile;

/* Global survivor-deduplication capability flag (internal): returns 1 when the executor globally
 * de-duplicates stage survivors across parent batches (default ON; 0 only when VERNIER_SURV_DEDUP=0). */
int vn_x_exec_global_surv_dedup(void);

/* Mock injection: stage-0 lattice cell of the synthetic signal in every tile, and its strength per segment. */
#define VN_X_MOCK_NB0 48
#define VN_X_MOCK_NC0 8
#define VN_X_MOCK_J0 17
#define VN_X_MOCK_C0 5
#define VN_X_MOCK_AMP 12.0f
#define VN_X_MOCK_TAG 0x80000000u

/* ---- helpers shared by exec.c and mock.c ----------------------------------------------------------------------- */
/* Sorts survivors by (c[0..3], shift_id) with a stable merge order (deterministic); scratch from malloc. */
vn_status vn_x_survivors_sort_coords(vn_survivors *s);
/* Applies a permutation: new[i] = old[perm[i]] for all survivor arrays; keeps the first n_keep entries. */
vn_status vn_x_survivors_permute(vn_survivors *s, const int64_t *perm, int64_t n_keep);

double vn_x_now_ns(void);

/* Exported for tests and Python: the number of the checkpoint format, and whether a result came from a checkpoint. */
#define VN_X_CKPT_MAGIC "VNTILE01"
#define VN_X_PREP_CACHE_MAGIC "VNBS0001"
int vn_x_tile_result_resumed(const vn_tile_result *r);
int vn_x_tile_result_pass_reused(const vn_tile_result *r);
/* Checkpoint file name of a tile inside dir (buffer >= strlen(dir) + 32). */
void vn_x_checkpoint_path(const char *dir, int64_t tile, char *out, size_t outlen);

/* W2: band-series pass cache across injection windows and source-frame SSB injection.
 * Kept as vn_x_* until promoted to vernier.h (ABI 4). */
typedef struct {
    double f, fd, fdd;  /* frequency and spin-downs at plan box.ref_time_gps [Hz, Hz/s, Hz/s^2] */
    double h0;          /* GW strain amplitude */
    double cosi;        /* cos(iota) in [-1, 1] */
    double psi;         /* polarisation angle [rad] */
    double phi0;        /* initial phase at ref_time_gps [rad] */
    /* Test/injection-only signal-model extensions (opt-in): fddd = 0 and n_dphi = 0 reproduce the
     * cubic injector bit for bit.  The search phase model stays cubic; these terms only perturb injected signals. */
    double fddd;        /* third spin-down at ref_time_gps [Hz/s^3]: adds fddd t^4 / 24 cycles */
    const double *dphi; /* optional extra GW phase [rad] tabulated on t = dphi_t0 + i dphi_dt (t relative to
                         * ref_time_gps, SSB time), linear interpolation, clamped to the end values */
    int64_t n_dphi;
    double dphi_t0, dphi_dt;
} vn_x_injection;

/* 1 if any injection uses the test-only extensions (fddd or a phase table). */
static inline int vn_x_injection_extended(const vn_x_injection *inj, int32_t n_inj) {
    for (int32_t q = 0; inj && q < n_inj; q++)
        if (inj[q].fddd != 0.0 || (inj[q].dphi && inj[q].n_dphi > 0)) return 1;
    return 0;
}

typedef struct {
    const char *prep_cache_dir;   /* NULL = off; directory storing tile band-series cache files */
    const char *base_content_sha; /* optional content SHA of the underlying noise data (defaults to opts->data_content_sha256) */
    const vn_x_injection *inject; /* optional source-frame SSB signals added to the tile band series */
    int32_t n_inject;
    int32_t pass_reused;          /* out: 1 if the tile's band series was reused from the pass cache */
} vn_x_exec_w2;

vn_status vn_x_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                               vn_x_exec_w2 *w2, vn_tile_result **out);
vn_status vn_x_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                             const vn_exec_opts *opts, const vn_x_exec_w2 *w2, int32_t tile_workers,
                             int32_t inner_threads, vn_tile_result **outs);
void vn_x_prep_cache_clear(void);

/* Concrete tile result layout + internal executor helpers shared with src/gpu/gpu_exec.cu. */
struct vn_tile_result {
    int64_t tile;
    int32_t resumed;
    int32_t pass_reused;
    char plan_sha[VN_SHA256_HEX], data_sha[VN_SHA256_HEX], content_sha[VN_SHA256_HEX];
    vn_candidates cand;
    vn_tile_counters cnt;
    vn_conformance conf;
    void *mem;
    size_t mem_bytes;
};

vn_tile_result *vn_x_tile_result_new(int64_t tile, int64_t n, int32_t K);
int64_t vn_x_count_candidates(const vn_plan *p, const vn_survivors *surv); /* final + declared heads (E-1) */
vn_status vn_x_build_candidates(const vn_plan *p, const vn_tile_geom *g, const vn_survivors *surv, vn_tile_result *r);
vn_status vn_x_checkpoint_write(const char *dir, const vn_tile_result *r);
vn_status vn_x_checkpoint_read(const char *dir, const vn_plan *p, int64_t tile, const char *data_sha,
                               const char *content_sha, vn_tile_result **out);
vn_status vn_x_stage_view(const vn_plan *p, const vn_stage_spec *S, const vn_segspectra *in, vn_arena *A,
                          vn_segspectra *out);

/* ---- Unified CPU/GPU tile-stage orchestration interface (src/exec/exec.c <-> src/gpu/gpu_exec.cu) --------------- */
/* Per-batch survivor stash (identical layout for CPU parent batches and GPU device-compacted batches;
 * Global survivor deduplication hooks into merge_stashes() in src/exec/exec.c ONCE for both CPU and GPU). */
typedef struct vn_x_stash {
    int64_t n;
    int32_t *c[VN_NDIM];
    double *lam[VN_NPHYS];
    int64_t *parent;
    uint32_t *shift_id;
    float *stat;
    void *mem;
    size_t bytes;
} vn_x_stash;

/* Validated tile-execution header (plan/data/content SHAs and checkpoint policy). */
typedef struct vn_x_exec_hdr {
    int uncert;
    int plan_ok;
    int data_ok;
    int use_ck;
    char dsha[VN_SHA256_HEX];
    char csha[VN_SHA256_HEX];
} vn_x_exec_hdr;

/* Device backend hooks for vn_x_run_tile_stages(). CPU passes NULL (zero indirect-call overhead). */
typedef struct vn_x_dev_ops {
    vn_status (*before_spectra)(void *dev_ctx, const vn_plan *p, int32_t k, int32_t si,
                                const vn_bandseries *bs, int any_segsel_list);
    vn_status (*after_spectra)(void *dev_ctx, const vn_plan *p, int32_t k, int32_t si,
                               const vn_segspectra *sp, double dt_ns);
    vn_status (*after_stage0_spectra)(void *dev_ctx);

    /* Copy bs->valid to a malloc'd host buffer when bs->valid is device-only (for adapt_dof).
     * Sets *valid_copy_out = NULL if bs->valid is already host-readable; caller frees *valid_copy_out. */
    vn_status (*bs_valid_for_host)(void *dev_ctx, const vn_bandseries *bs, uint64_t **valid_copy_out);
    /* Ensure host buffers of bs are synchronized from device (used before host-side prep-cache writes). */
    void (*ensure_bandseries_host)(void *dev_ctx, const vn_bandseries *bs);

    vn_status (*prep_bandseries_span)(void *dev_ctx, const vn_plan *p, const vn_data *d, int64_t tile,
                                      const vn_tile_geom *geom, const vn_prep_spec *prep, const char *dsha,
                                      double span_lo, double span_hi, vn_arena *A, vn_bandseries *out,
                                      vn_counters *C);
    vn_status (*inject_bandseries)(void *dev_ctx, vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                   const vn_x_injection *inj, int32_t n_inj, int nthr);
    void (*evict_bandseries)(void *dev_ctx, const vn_bandseries *bs, int is_zoom);
    void (*evict_spectra)(void *dev_ctx, const vn_segspectra *sp);

    vn_status (*before_combine_full)(void *dev_ctx, const vn_segspectra *sp);
    void (*after_combine_full)(void *dev_ctx, const vn_segspectra *sp, int64_t n_surv, double dt_ns);
    vn_status (*before_combine_list)(void *dev_ctx, const vn_segspectra *sp);
    void (*after_combine_list_stage)(void *dev_ctx, const vn_segspectra *sp);

    /* Device-resident children batch evaluator producing per-batch stashes sts[0..nb-1] for shared merge_stashes().
     * Returns VN_ENOTIMPL to use the unified host/lazy children_stage() loop. */
    vn_status (*children_batches)(void *dev_ctx, const vn_plan *p, const vn_tile_geom *geom, int32_t k,
                                  const vn_bank_tile *bank, const vn_segspectra *sp_full,
                                  const vn_survivors *parents, vn_counters *C,
                                  vn_x_stash **sts_out, int64_t *nb_out,
                                  int64_t *eval_out, int64_t *max_ch_out, size_t *stash_bytes_out);

    void (*on_children_time)(void *dev_ctx, double dt_ns);
    void (*on_lazy_spectra_done)(void *dev_ctx, const vn_segspectra *lsp, double dt_ns);
    void (*on_combine_list_done)(void *dev_ctx, const vn_segspectra *sp, int64_t n_tpl, int is_lazy, double dt_ns);
    void (*on_select_done)(void *dev_ctx, double dt_ns);

    int select_already_sorts;
    int disallow_shared_stage;
    void (*tile_stages_done)(void *dev_ctx);
} vn_x_dev_ops;

vn_status vn_x_exec_validate_hdr(const vn_x_prims *P, const vn_plan *p, const vn_data *d,
                                 const vn_exec_opts *o, vn_x_exec_hdr *hdr);
void vn_x_compute_span_window(double ref_t, double T_want, double d_lo, double d_hi,
                              double *lo_out, double *hi_out);
void vn_x_data_base_span(const vn_x_prims *P, const vn_plan *p, const vn_data *d,
                         int *have_d_span, double *d_lo, double *d_hi,
                         int *base_sliced, double *base_lo, double *base_hi);
void vn_x_inject_bandseries_host(vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                 const vn_x_injection *inj, int32_t n_inj, int nthr);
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
                               vn_tile_result **out);

/* I10: derived band-series output rate fs [Hz] on a tile, the smallest fs >= fs_over_band * band_hz such that every
 * eager FFT provider on the band series lands on an exact FFT size class (N = P_fft * T_seg * fs, N % P_fft == 0);
 * -1.0 if the providers on one band series are mutually incompatible. */
/* Multi-harmonic emission for MAXPLUS_TRACK (internal). out = power spectra on sp[0]'s bins with
 * out[s][c][j] = sum_h sp[h][s][c][bin of harm[h] f_j] (bin-exact mapping required, harm[0] = 1, segment midpoints
 * equal to 1e-5 T_seg); metadata alias sp[0].
 * *n_uncovered (may be NULL): interior fundamental bins whose harmonic bin lies outside some sp[h]. EXACT. */
vn_status vn_segspectra_harmonic_sum(const vn_segspectra *const *sp, const int32_t *harm, int32_t n_h,
                                     vn_arena *arena, vn_segspectra *out, int64_t *n_uncovered, vn_counters *cnt);
/* Multi-harmonic MAXPLUS_TRACK stage 0 on one tile (src/exec/harmonic.c). */
vn_status vn_x_track_harmonics(const vn_plan *const *plans, const vn_data *const *datas, const int32_t *harm,
                               int32_t n_h, int64_t tile, int32_t nthreads, float *best_stat, double *best_f,
                               double *path_f, int64_t *n_surv, double *ns_phase);
double vn_x_tile_fs(const vn_plan *p, const vn_tile_geom *tile);
/* Nominal FFT size of a spectra provider on a tile at its derived rate vn_x_tile_fs; -1 if no class fits. */
int64_t vn_x_fft_size(const vn_plan *p, int32_t spectra, const vn_tile_geom *tile);
/* Tile extent (f, fd, fdd) of the plan's tiling (all tiles are equal slices of the box's bounding rectangle). */
void vn_x_plan_tile_size(const vn_plan *p, double size[3]);
/* Bounding rectangle of the box (as the tiler computes it). */
void vn_x_plan_box_bounds(const vn_plan *p, double lo[3], double hi[3]);

/* Internal span-sliced prep helpers (src/prep/data.c, src/prep/bandseries.c) for read_factor > 1. */
vn_status vn_x_data_span(const vn_data *d, double *t_lo, double *t_hi);
vn_status vn_x_prep_bandseries_span(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                    const vn_tile_geom *tile, double t_lo_gps, double t_hi_gps,
                                    vn_arena *arena, vn_bandseries *out, vn_counters *cnt);
vn_status vn_x_prep_bandseries_span_mode(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                         const vn_tile_geom *tile, double t_lo_gps, double t_hi_gps, int mode,
                                         vn_arena *arena, vn_bandseries *out, vn_counters *cnt);
vn_status vn_x_data_ssb_span(const vn_data *d, double *tau_lo, double *tau_hi);
vn_status vn_x_base_window_span(const vn_data *d, double w_lo, double w_hi, double *lo, double *hi);
int vn_x_plan_block_span(const vn_plan *p, double *lo, double *hi);
/* Planned partition of a provider: segments [x0 + g T_seg, x0 + (g + 1) T_seg) relative to refTime, g < n_total, on a band
 * series [t0, t0 + T_bs] (GPS); selected: list[0 .. n_sel) or g0 .. g0 + n_sel - 1; full = one segment over the whole
 * series (plan.c). The single C derivation of this geometry from the plan. 0 on a plan without window / T_seg. */
typedef struct {
    double T_bs, t0, x0;
    int64_t n_total, n_sel, g0;
    const int32_t *list;
    int full;
} vn_x_partition;
int vn_x_provider_partition(const vn_plan *p, const vn_spectra_spec *sp, vn_x_partition *q);
/* Band-series grid without preparing it (bandseries.c), resolved segment sample ranges (spectra.c), and the
 * GPS edges of a provider's segments on a tile's base band series (exec.c). */
vn_status vn_x_bandseries_grid(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                               int mode, double t_lo_gps, double t_hi_gps, double *t0_out, int64_t *n_samp_out,
                               double *dt_out);
int32_t vn_x_spectra_segment_ranges(const vn_spectra_spec *spec, const vn_bandseries *bs, int64_t *j0, int64_t *j1,
                                    int32_t cap);
int32_t vn_x_plan_segments(const vn_plan *p, const vn_data *d, int64_t tile, int32_t spectra, double *t_lo,
                           double *t_hi, int32_t cap);
/* Internal lazy spectra with explicit per-column (fd, fdd) offsets (src/spectra/spectra.c). */
vn_status vn_x_spectra_lazy_cols(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                 const vn_spectra_request *req, int64_t n_req,
                                 const double *col_fd, const double *col_fdd, int32_t n_col_override,
                                 vn_arena *arena, vn_segspectra *out, vn_counters *cnt);

/* F-stat stream: group-streamed fstat_seg spectra in L3 + streamed COH_SEGCOMB/rec. */
typedef struct vn_fstat_stream_ctx vn_fstat_stream_ctx;
typedef vn_status (*vn_seg_stream_fill_fn)(void *fill_ctx, int32_t s_lo, int32_t s_hi,
                                           const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                           const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                           float *blk_data, vn_counters *cnt);
vn_status vn_spec_fstat_stream_init(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_tile_geom *tile,
                                    const vn_rng_stream *rng, vn_arena *meta_arena, vn_segspectra *sp_meta,
                                    int32_t max_blk_segs, vn_fstat_stream_ctx **ctx_out,
                                    float **blk_data_out, size_t *blk_bytes_out);
vn_status vn_spec_fstat_stream_fill(vn_fstat_stream_ctx *ctx, int32_t s_lo, int32_t s_hi,
                                    const uint8_t *col_mask, const int64_t *slot_lo, const int64_t *slot_hi,
                                    const uint64_t *bin_mask_all, int64_t bin_mask_words,
                                    float *blk_data, vn_counters *cnt);
void vn_spec_fstat_stream_free(vn_fstat_stream_ctx *ctx);
vn_status vn_x_coh_segcomb_list_stream(const vn_combine_spec *spec, const vn_segspectra *sp_meta,
                                       const vn_templates *tpl, const int64_t *batch_offs, int64_t n_batches,
                                       float *stat, vn_seg_stream_fill_fn fill_fn, void *fill_ctx,
                                       float *blk_data, int32_t blk_seg_cap, int prune_en,
                                       vn_counters *cnt, double *sp_ns_out, double *cb_ns_out);

#endif /* VN_EXEC_INTERNAL_H */
