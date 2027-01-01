/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_internal.h -- internal interface for Vernier's CUDA backend (workstream G, package G1).
 *
 * Included by src/gpu/ sources and by thin dispatch hooks in spectra / combine / prep / exec.
 * When built without GPU=1 (VN_HAVE_CUDA undefined), all CUDA entry points resolve to lightweight
 * stubs in src/gpu/gpu_impl.c returning VN_EBACKEND.
 */
#ifndef VN_GPU_INTERNAL_H
#define VN_GPU_INTERNAL_H

#include <stddef.h>
#include <stdint.h>

#include "vernier.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Leave 256 MiB free VRAM headroom so desktop/co-resident processes are never disturbed.
 * Live device free memory is queried via cudaMemGetInfo(); VERNIER_GPU_BUDGET_MB optionally caps it at runtime. */
#define VN_GPU_HEADROOM_BYTES    ((size_t)268435456ULL)

/* APPROXIMATE centred fp16 storage + fp32 accumulator CUDA variants (prec.h R4/R5):
 * Registered with impl id 11 (cuda_*_fp16) and also triggered by spectra.storage == VN_STORE_F16C. */
#define VN_GPU_IMPL_FP16_ID 11
#define VN_GPU_FP16_CENTRE  4.0f
#define VN_GPU_FP16_MAX     65504.0f
#define VN_GPU_FP16_MIN    (-65504.0f)

/* Runtime / residency controls. Not in the frozen public header (vernier.h): the Python layer declares them as
 * extras (lowlevel._EXTRA_CDEF), like the vn_x_* internal hooks. */
int vn_gpu_available(void);
void vn_gpu_set_resident_mode(int on);
void vn_gpu_tile_begin(void);
void vn_gpu_tile_end(void);
size_t vn_gpu_vram_used(void);
size_t vn_gpu_vram_peak(void);
size_t vn_gpu_vram_budget(void);
/* cuFFT slab cap on >= 12 GiB cards (default 64 MiB); VERNIER_GPU_SLAB_MB overrides it (A/B knob). */
size_t vn_gpu_slab_cap_high(void);
int vn_gpu_sm_count(void);

/* Active backend / impl selection (process-wide atomic; GPU access is serialized on one card). */
void vn_gpu_set_active_backend(vn_backend b);
vn_backend vn_gpu_get_active_backend(void);
void vn_gpu_set_active_impl(const char *kernel, int32_t impl_id);
int32_t vn_gpu_get_active_impl(const char *kernel);

/* Shared enum -> P1 registry string helpers (single source of truth across gpu_impl.c and gpu_exec_shim.c). */
const char *vn_gpu_spec_kind_str(vn_spectra_kind kind);
const char *vn_gpu_comb_kind_str(vn_combiner_kind kind);
const char *vn_gpu_comb_var_str(vn_combiner_variant var);
int vn_gpu_has_cuda_impl(const char *kernel, const char *variant);

/* Check whether a spectra / combine / prep call should dispatch to CUDA (and whether centred fp16 storage applies). */
int vn_gpu_should_use_spectra(const vn_spectra_spec *spec);
int vn_gpu_should_use_combine(const vn_combine_spec *spec);
int vn_gpu_should_use_prep(const vn_prep_spec *spec);
int vn_gpu_should_use_fp16_spectra(const vn_spectra_spec *spec);
int vn_gpu_should_use_fp16_combine(const vn_combine_spec *spec, const vn_segspectra *sp);

/* Context & memory management (implemented in gpu_ctx.cu when VN_HAVE_CUDA, stubs in gpu_impl.c). */
vn_status vn_gpu_ensure_init(void);
void vn_gpu_shutdown(void);

/* Thread-local error reporting for CUDA / cuFFT failures (writes into vn_x_set_error / vn_last_error()). */
void vn_x_set_error(const char *fmt, ...);
void vn_x_clear_error(void);
const char *vn_gpu_cufft_strerror(int cufft_err);
vn_status vn_gpu_report_cuda_err(const char *where, int cuda_err, vn_status fallback_st);
vn_status vn_gpu_report_cufft_err(const char *where, int cufft_err);

/* Tracked device memory allocation obeying the live device VRAM budget + cudaMemGetInfo headroom. */
vn_status vn_gpu_alloc(size_t bytes, void **dev_ptr);
void vn_gpu_free(void *dev_ptr, size_t bytes);
/* Persistent reusable scratch slots (0..11): zero cudaMalloc/cudaFree overhead in hot paths. */
vn_status vn_gpu_scratch_get(int slot, size_t bytes, void **dev_ptr);
void vn_gpu_scratch_release_slot(int slot);
void vn_gpu_scratch_release_all(void);
/* Allocation generation of a scratch slot: changes whenever the slot gets a new device buffer (0 = none). Lets a
 * caller initialise a buffer once per allocation instead of once per use. */
uint64_t vn_gpu_scratch_gen(int slot);

/* Tile-scoped / resident buffer cache mapping host pointers -> device pointers.
 * - vn_gpu_res_get_ro: ensure immutable host buffer [host_ptr, host_ptr + bytes) is resident on GPU.
 *   Uses a fast content sample hash so modified host buffers are re-uploaded automatically.
 * - vn_gpu_res_alloc_out: allocate/reuse a device output buffer associated with host_ptr (bytes).
 *   When resident_mode == 0, caller copies dev_ptr -> host_ptr before returning;
 *   when resident_mode == 1, data stays on GPU and is registered as valid for downstream stages.
 * - vn_gpu_res_mark_valid: record host_ptr's content hash after D2H sync (or mark device-only valid).
 * - vn_gpu_res_find: look up an existing device buffer for host_ptr (returns NULL if absent or stale).
 * - vn_gpu_res_invalidate: remove an entry if host_ptr is reused/freed. */
vn_status vn_gpu_res_get_ro(const void *host_ptr, size_t bytes, void **dev_ptr_out);
vn_status vn_gpu_res_get_ro_fullhash(const void *host_ptr, size_t bytes, void **dev_ptr_out);
vn_status vn_gpu_res_alloc_out(const void *host_ptr, size_t bytes, void **dev_ptr_out);
void vn_gpu_res_commit_out(const void *host_ptr, size_t bytes, void *dev_ptr, int synced_to_host);
vn_status vn_gpu_res_ensure_host(void *host_ptr, size_t bytes);
void *vn_gpu_res_find(const void *host_ptr, size_t bytes);
int vn_gpu_res_is_host_valid(const void *host_ptr, size_t bytes);
uint64_t vn_gpu_res_gen(const void *host_ptr);
void vn_gpu_res_set_pin(const void *host_ptr, int delta);
void vn_gpu_res_invalidate(const void *host_ptr);
int vn_gpu_is_resident_mode(void);

/* Centred fp16 storage residency helpers (prec.h R4: 2 bytes/element, stores val - centre, clamped to +-65504). */
vn_status vn_gpu_res_alloc_out_fp16(const void *host_ptr, size_t n_elems, float centre, void **dev_ptr_out);
void vn_gpu_res_commit_out_fp16(const void *host_ptr, size_t n_elems, float centre, void *dev_ptr, int synced_to_host);
vn_status vn_gpu_res_get_ro_fp16(const void *host_ptr, size_t n_elems, float centre, void **dev_fp16_out,
                                 float *centre_out);
vn_status vn_gpu_res_dequant_to_host(void *host_ptr, const void *dev_fp16, size_t n_elems, float centre);
vn_status vn_gpu_fill_fp16(void *dev_fp16, size_t n_elems, float val);
int vn_gpu_res_is_fp16(const void *host_ptr);
float vn_gpu_res_fp16_centre(const void *host_ptr);

/* Pinned host staging buffer (at least `bytes`, capped at 64 MiB; falls back to pageable if larger). */
void *vn_gpu_staging_get(size_t bytes);

/* CUDA streams (opaque void* in C headers; cast to cudaStream_t in .cu files). */
void *vn_gpu_stream_compute(void);
void *vn_gpu_stream_xfer(void);
vn_status vn_gpu_sync(void);

/* GPU kernel entry points (called from spectra / combine / prep dispatch hooks). */
/* Forward declaration of internal spectra geometry struct (defined in src/spectra/spectra_internal.h). */
typedef struct vn_gpu_spec_geom {
    int32_t n_seg;
    int32_t n_col;
    int32_t n_col_fd;
    int32_t n_col_fdd;
    int32_t out_P;
    int32_t pad_bins;
    int32_t n_bins;
    int64_t stride;
    int64_t n_seg_samp;
    int64_t Nf;
    double df_fft;
    double df_out;
    const int64_t *j0;
    const int64_t *j1;
    const double *u_fft;
    double col_dfd;          /* fd width of one drift column (vn_spec_geom.col_dfd) */
} vn_gpu_spec_geom;

/* Lever 1: fstat_seg spectra on CUDA (cuFFT). */
vn_status vn_gpu_spec_fstat_seg(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt);

/* Lever 2: COH_SEGCOMB on CUDA. */
vn_status vn_gpu_coh_segcomb_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                  const vn_templates *tpl, float *stat, vn_counters *cnt);
vn_status vn_gpu_coh_segcomb_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                  const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                  const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt);
void vn_gpu_coh_segcomb_invalidate_cache(void);

/* Lever 3: INCOH_DIRECT on CUDA (sliding sums + sorted child gathers). */
vn_status vn_gpu_incoh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                   const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                   const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_gpu_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                   const vn_templates *tpl, float *stat, vn_counters *cnt);
void vn_gpu_incoh_direct_invalidate_cache(void);

/* Lever 4: barycentring pass resampler (WLS) on CUDA. */
vn_status vn_gpu_prep_bandseries(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                 const vn_tile_geom *tile, vn_arena *arena, vn_bandseries *out, vn_counters *cnt);
vn_status vn_gpu_prep_bandseries_opts(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                      const vn_tile_geom *tile, int has_t0, double t0_gps, int has_n,
                                      int64_t n_samp, vn_arena *arena, vn_bandseries *out, vn_counters *cnt);
void vn_gpu_prep_invalidate_cache(void);

/* Lever 5: additional spectra providers (fft_seg, dib, h4, sc_a) and combiners on CUDA. */
vn_status vn_gpu_spec_fft_seg(const vn_spectra_spec *spec, const vn_bandseries *bs,
                              const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt);
vn_status vn_gpu_spec_dib_h4(const vn_spectra_spec *spec, const vn_bandseries *bs,
                             const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt);
vn_status vn_gpu_spec_sc_a(const vn_spectra_spec *spec, const vn_bandseries *bs,
                           const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt);
vn_status vn_gpu_incoh_tree_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                 const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                 const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_gpu_maxplus_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                              const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                              const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt);
vn_status vn_gpu_spec_zoom_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                const vn_gpu_spec_geom *g, const vn_spectra_request *req, int64_t n_req,
                                vn_segspectra *out, vn_counters *cnt);
void vn_gpu_zoom_invalidate_cache(void);

/* Select/caps (compaction, 4096-bin radix histogram top-k, deterministic sort, clustering & caps). */
vn_status vn_gpu_compact_threshold(const float *stat, const uint32_t *flags, int64_t n, float x,
                                   int32_t *idx_out, int64_t *n_pass_out, int64_t *n_keep_out);
vn_status vn_gpu_topk_hist(const float *stat, int64_t n, int64_t K, int32_t *idx_out);
vn_status vn_gpu_survivors_sort(vn_survivors *s, vn_arena *scratch);
vn_status vn_gpu_survivors_sort_dedup(vn_survivors *s, vn_arena *scratch); /* also in gpu_exec.h */
vn_status vn_gpu_select_apply(const vn_select_spec *spec, vn_survivors *s, vn_arena *arena,
                              vn_select_stats *st, vn_counters *cnt);

/* Sorted child gathers (power list, maxplus cone list) & GPU children enumeration/dedup/sort. */
vn_status vn_gpu_child_gather_power_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                       const vn_templates *tpl, float *stat, int do_sort,
                                       vn_counters *cnt);
vn_status vn_gpu_incoh_tree_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                 const vn_templates *tpl, float *stat, vn_counters *cnt);
vn_status vn_gpu_maxplus_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                              const vn_templates *tpl, float *stat, vn_counters *cnt);
vn_status vn_gpu_children_box(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                              const vn_survivors *P, int64_t i0, int64_t i1, const vn_box *box,
                              const vn_tile_geom *tile, vn_arena *arena, vn_templates *out,
                              vn_counters *cnt, int64_t *max_children);

/* Fully device-resident children -> sort -> gather -> threshold-compact pipeline (whole-tile path).
 * Uses scratch slots 8 (stage parents + ctx) and 9 (batch unique children SoA + d_stat), never aliasing slots 0..6. */
typedef struct vn_gpu_children_stage {
    void *d_ctx;            /* device vn_gpu_ch_ctx_t (in slot 8) */
    const double *d_pl0;    /* device parent lam[0][0..np-1] (in slot 8) */
    const double *d_pl1;    /* device parent lam[1][0..np-1] */
    const double *d_pl2;    /* device parent lam[2][0..np-1] */
    const uint32_t *d_pfl;  /* device parent flags[0..np-1] (or NULL) */
    int64_t np;             /* total parents uploaded */
    int64_t m_max;          /* stage bank m_max (0 if unset) */
    int64_t lo[3];          /* child bank lo[0..2] */
    int64_t hi[3];          /* child bank hi[0..2] */
    int bits[3];            /* bit widths for span[0..2] */
    int use_u64_key;        /* 1 iff bits[0]+bits[1]+bits[2] <= 64 */
    int clip_tile_faces;    /* 1 iff final-stage I5 tile_faces=1 clipping enabled on device */
    int bank_fdd_zero;      /* 1 iff bank guarantees lam[2] == 0.0 for every child */
    int bank_fd_const;      /* 1 iff bank guarantees lam[1] == bank_fd_val for every child */
    int locality_order;     /* 1 iff caller prefers (c1,c2,c0) fd-outer/f-inner order (skips combiner re-sort!) */
    double bank_fd_val;
    uint32_t shift_id;
} vn_gpu_children_stage_t;

typedef struct vn_gpu_dev_children {
    int32_t m;              /* unique (and tile-face clipped if enabled) children on device */
    int32_t total_raw;      /* pre-dedup kept children count (for VN_U_CHILD) */
    int64_t max_unclipped;  /* max unclipped children of any single parent in [i0, i1) */
    int32_t *d_c0;          /* [m] in slot 9 */
    int32_t *d_c1;          /* [m] in slot 9 */
    int32_t *d_c2;          /* [m] in slot 9 */
    int64_t *d_par;         /* [m] in slot 9 */
    double  *d_l0;          /* [m] in slot 9 */
    double  *d_l1;          /* [m] in slot 9 */
    double  *d_l2;          /* [m] in slot 9 */
    float   *d_stat;        /* [m] in slot 9 (output target for *_list_dev) */
    uint32_t shift_id;
    int all_fdd_zero;
    int all_fd_eq;
    int locality_sorted;    /* 1 iff output children are already sorted by (c1, c2, c0) */
    double fd_const;
} vn_gpu_dev_children_t;

typedef struct vn_gpu_compact_surv {
    int64_t n;
    int32_t *c[VN_NDIM];
    double *lam[VN_NPHYS];
    int64_t *parent;
    uint32_t *shift_id;
    float *stat;
    void *mem;
    size_t bytes;
} vn_gpu_compact_surv_t;

vn_status vn_gpu_children_stage_prepare(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                                        const vn_survivors *P, const vn_box *box, const vn_tile_geom *tile,
                                        int clip_tile_faces, vn_gpu_children_stage_t *st_out);
vn_status vn_gpu_children_box_dev(const vn_gpu_children_stage_t *stage, int64_t i0, int64_t i1,
                                  vn_gpu_dev_children_t *out, vn_counters *cnt);
vn_status vn_gpu_children_compact_survivors_dev(const vn_gpu_dev_children_t *dc, float thresh_x,
                                                vn_gpu_compact_surv_t *out, uint64_t *d2h_bytes_out);

/* Device-resident list combiners (take d_l0..d_l2 on GPU, write d_stat on GPU; zero H2D/D2H of children/stats). */
vn_status vn_gpu_incoh_direct_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                       const double *d_f, const double *d_fd, const double *d_fdd,
                                       int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                       float *d_stat, vn_counters *cnt);
vn_status vn_gpu_incoh_direct_list_dev_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                          const double *d_f, const double *d_fd, const double *d_fdd,
                                          int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                          int already_sorted, float *d_stat, vn_counters *cnt);
vn_status vn_gpu_coh_segcomb_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                      const double *d_f, const double *d_fd, const double *d_fdd,
                                      int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                      float *d_stat, vn_counters *cnt);
vn_status vn_gpu_coh_segcomb_list_dev_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                         const double *d_f, const double *d_fd, const double *d_fdd,
                                         int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                         int already_sorted, float *d_stat, vn_counters *cnt);
vn_status vn_gpu_incoh_tree_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                     const double *d_f, const double *d_fd, const double *d_fdd,
                                     int64_t n_tpl, float *d_stat, vn_counters *cnt);
vn_status vn_gpu_maxplus_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                  const double *d_f, const double *d_fd, const double *d_fdd,
                                  int64_t n_tpl, float *d_stat, vn_counters *cnt);

#ifdef __cplusplus
}
#endif

#endif /* VN_GPU_INTERNAL_H */
