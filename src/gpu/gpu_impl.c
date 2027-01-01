/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_impl.c -- Active CUDA dispatch helpers and non-CUDA build stubs (workstream G, G1).
 *
 * Compiled into both CPU (GPU=0) and GPU (GPU=1) builds. The P1 kernel implementation registry
 * lives in src/core/impl.c. When VN_HAVE_CUDA is not defined, the GPU runtime and kernel entry
 * points return VN_EBACKEND so CPU builds have zero CUDA dependencies.
 */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "gpu_internal.h"

/* ---- Active GPU dispatch state (process-wide atomic; GPU access is serialized on one card) ---------------------- */
static vn_backend g_active_backend = VN_BACKEND_AUTO;
static int32_t g_active_impl_spectra = 0;
static int32_t g_active_impl_combine = 0;
static int32_t g_active_impl_prep = 0;

void vn_gpu_set_active_backend(vn_backend b) { __atomic_store_n(&g_active_backend, b, __ATOMIC_RELAXED); }
vn_backend vn_gpu_get_active_backend(void) { return __atomic_load_n(&g_active_backend, __ATOMIC_RELAXED); }

void vn_gpu_set_active_impl(const char *kernel, int32_t impl_id) {
    if (!kernel) return;
    if (strcmp(kernel, "spectra") == 0) __atomic_store_n(&g_active_impl_spectra, impl_id, __ATOMIC_RELAXED);
    else if (strcmp(kernel, "pass") == 0) __atomic_store_n(&g_active_impl_prep, impl_id, __ATOMIC_RELAXED);
    else __atomic_store_n(&g_active_impl_combine, impl_id, __ATOMIC_RELAXED);
}

int32_t vn_gpu_get_active_impl(const char *kernel) {
    if (!kernel) return 0;
    if (strcmp(kernel, "spectra") == 0) return __atomic_load_n(&g_active_impl_spectra, __ATOMIC_RELAXED);
    if (strcmp(kernel, "pass") == 0) return __atomic_load_n(&g_active_impl_prep, __ATOMIC_RELAXED);
    return __atomic_load_n(&g_active_impl_combine, __ATOMIC_RELAXED);
}

const char *vn_gpu_spec_kind_str(vn_spectra_kind kind) {
    switch (kind) {
    case VN_SPEC_FFT_SEG:   return "fft_seg";
    case VN_SPEC_DIB:       return "dib";
    case VN_SPEC_H4:        return "h4";
    case VN_SPEC_SC_A:      return "sc_a";
    case VN_SPEC_FSTAT_SEG: return "fstat_seg";
    case VN_SPEC_ZOOM:      return "zoom";
    case VN_SPEC_COH_SPAN:  return "coh_span";
    default:                return NULL;
    }
}

const char *vn_gpu_comb_kind_str(vn_combiner_kind kind) {
    switch (kind) {
    case VN_COMB_INCOH_DIRECT:  return "INCOH_DIRECT";
    case VN_COMB_INCOH_TREE:    return "INCOH_TREE";
    case VN_COMB_COH_SEGCOMB:   return "COH_SEGCOMB";
    case VN_COMB_COH_DIRECT:    return "COH_DIRECT";
    case VN_COMB_MAXPLUS_TRACK: return "MAXPLUS_TRACK";
    default:                    return NULL;
    }
}

const char *vn_gpu_comb_var_str(vn_combiner_variant var) {
    switch (var) {
    case VN_VAR_AUTO:          return "auto";
    case VN_VAR_ROW:           return "row";
    case VN_VAR_BLK64:         return "blk64";
    case VN_VAR_BCC:           return "bcc";
    case VN_VAR_CHILD_BATCH:   return "child_batch";
    case VN_VAR_SHARED:        return "shared";
    case VN_VAR_FDMT:          return "fdmt";
    case VN_VAR_MC_FDMT:       return "mc_fdmt";
    case VN_VAR_CS_FDMT:       return "cs_fdmt";
    case VN_VAR_SEG_REC:       return "rec";
    case VN_VAR_SEG_SINCOS:    return "sincos";
    case VN_VAR_SEG_D4:        return "d4";
    case VN_VAR_XFFT:          return "xfft";
    case VN_VAR_SPAN_FFT:      return "span_fft";
    case VN_VAR_ZOOM:          return "zoom";
    case VN_VAR_SPAN_DFT:      return "dft";
    case VN_VAR_VANHERK:       return "vanherk";
    case VN_VAR_MAXPLUS_NAIVE: return "naive";
    default:                   return NULL;
    }
}

int vn_gpu_has_cuda_impl(const char *kernel, const char *variant) {
    if (!kernel || !variant) return 0;
    int32_t n = vn_impl_registry(-1, NULL, NULL, NULL, NULL, NULL);
    for (int32_t i = 0; i < n; i++) {
        const char *k = NULL, *v = NULL, *im = NULL;
        int32_t dev = 0, id = 0;
        vn_impl_registry(i, &k, &v, &im, &dev, &id);
        if (dev == 1 && k && v && strcmp(k, kernel) == 0 && strcmp(v, variant) == 0) return 1;
    }
    return 0;
}

int vn_gpu_should_use_spectra(const vn_spectra_spec *spec) {
#ifdef VN_HAVE_CUDA
    if (!spec) return 0;
    /* antenna 'ab': CPU only; antenna 'f': cuda_sc_a (f32 power) */
    if (spec->antenna != VN_ANT_PER_DETECTOR &&
        !(spec->antenna == VN_ANT_F && spec->kind == VN_SPEC_SC_A && spec->emit == VN_EMIT_POWER)) return 0;
    if (spec->keep_n > 0) return 0;                       /* term keep mask: CPU only */
    if (spec->weight_n > 0) return 0;                     /* term weights: CPU only */
    /* col_shift is supported by cuda_fstat_seg (the only spectra kind allowed by plan/spectra validation). */
    if (spec->col_shift != VN_SHIFT_NONE && spec->kind != VN_SPEC_FSTAT_SEG) return 0;
    /* min_valid_frac is supported by cuda_fft_seg and cuda_sc_a (power mode); fail closed for any other kind. */
    if (spec->min_valid_frac > 0.0 &&
        ((spec->kind != VN_SPEC_FFT_SEG && spec->kind != VN_SPEC_SC_A) || spec->emit != VN_EMIT_POWER))
        return 0;
    if (spec->impl > 0) {
        const char *k = vn_gpu_spec_kind_str(spec->kind);
        return (k && vn_impl_device("spectra", k, spec->impl) == 1) ? 1 : 0;
    }
    return (vn_gpu_get_active_backend() == VN_BACKEND_GPU ||
            __atomic_load_n(&g_active_impl_spectra, __ATOMIC_RELAXED) > 0) ? 1 : 0;
#else
    (void)spec;
    return 0;
#endif
}

int vn_gpu_should_use_combine(const vn_combine_spec *spec) {
#ifdef VN_HAVE_CUDA
    if (!spec) return 0;
    const char *k = vn_gpu_comb_kind_str(spec->kind);
    const char *v = vn_gpu_comb_var_str(spec->variant);
    if (spec->backend == VN_BACKEND_GPU) return 1;
    if (spec->impl > 0) {
        return (k && v && vn_impl_device(k, v, spec->impl) == 1) ? 1 : 0;
    }
    if (!k || !v || !vn_gpu_has_cuda_impl(k, v)) return 0;
    if (spec->backend == VN_BACKEND_AUTO &&
        (vn_gpu_get_active_backend() == VN_BACKEND_GPU ||
         __atomic_load_n(&g_active_impl_combine, __ATOMIC_RELAXED) > 0))
        return 1;
    return 0;
#else
    (void)spec;
    return 0;
#endif
}

int vn_gpu_should_use_prep(const vn_prep_spec *spec) {
#ifdef VN_HAVE_CUDA
    if (!spec) return 0;
    if (spec->resampler != VN_RESAMP_WLS) return 0;
    if (spec->resampler_impl > 0) {
        return (vn_impl_device("pass", "wls", spec->resampler_impl) == 1) ? 1 : 0;
    }
    return (vn_gpu_get_active_backend() == VN_BACKEND_GPU ||
            __atomic_load_n(&g_active_impl_prep, __ATOMIC_RELAXED) > 0) ? 1 : 0;
#else
    (void)spec;
    return 0;
#endif
}

int vn_gpu_should_use_fp16_spectra(const vn_spectra_spec *spec) {
#ifdef VN_HAVE_CUDA
    if (!spec || spec->emit != VN_EMIT_POWER) return 0;
    if (spec->storage == VN_STORE_F16C) return 1;
    if (spec->impl == VN_GPU_IMPL_FP16_ID) return 1;
    if (spec->impl == 0 && __atomic_load_n(&g_active_impl_spectra, __ATOMIC_RELAXED) == VN_GPU_IMPL_FP16_ID) return 1;
    return 0;
#else
    (void)spec;
    return 0;
#endif
}

int vn_gpu_should_use_fp16_combine(const vn_combine_spec *spec, const vn_segspectra *sp) {
#ifdef VN_HAVE_CUDA
    if (!spec || !sp || sp->emit != VN_EMIT_POWER) return 0;
    if (sp->centred != 0) return 1;
    if (spec->impl == VN_GPU_IMPL_FP16_ID) return 1;
    if (spec->impl == 0 && __atomic_load_n(&g_active_impl_combine, __ATOMIC_RELAXED) == VN_GPU_IMPL_FP16_ID) return 1;
    if (sp->data && vn_gpu_res_is_fp16(sp->data)) return 1;
    return 0;
#else
    (void)spec; (void)sp;
    return 0;
#endif
}

/* ---- Stubs for non-CUDA builds (GPU=0) -------------------------------------------------------------------------- */
#ifndef VN_HAVE_CUDA
int vn_gpu_available(void) { return 0; }
void vn_gpu_set_resident_mode(int on) { (void)on; }
int vn_gpu_is_resident_mode(void) { return 0; }
void vn_gpu_tile_begin(void) {}
void vn_gpu_tile_end(void) {}
size_t vn_gpu_vram_used(void) { return 0; }
size_t vn_gpu_vram_peak(void) { return 0; }
size_t vn_gpu_vram_budget(void) { return 0; }
int vn_gpu_sm_count(void) { return 0; }
vn_status vn_gpu_ensure_init(void) { return VN_EBACKEND; }
void vn_gpu_shutdown(void) {}
vn_status vn_gpu_alloc(size_t bytes, void **dev_ptr) {
    (void)bytes;
    if (dev_ptr) *dev_ptr = NULL;
    return VN_EBACKEND;
}
void vn_gpu_free(void *dev_ptr, size_t bytes) { (void)dev_ptr; (void)bytes; }
vn_status vn_gpu_scratch_get(int slot, size_t bytes, void **dev_ptr) {
    (void)slot; (void)bytes;
    if (dev_ptr) *dev_ptr = NULL;
    return VN_EBACKEND;
}
void vn_gpu_scratch_release_slot(int slot) { (void)slot; }
void vn_gpu_scratch_release_all(void) {}
vn_status vn_gpu_res_get_ro(const void *host_ptr, size_t bytes, void **dev_ptr_out) {
    (void)host_ptr; (void)bytes;
    if (dev_ptr_out) *dev_ptr_out = NULL;
    return VN_EBACKEND;
}
vn_status vn_gpu_res_get_ro_fullhash(const void *host_ptr, size_t bytes, void **dev_ptr_out) {
    (void)host_ptr; (void)bytes;
    if (dev_ptr_out) *dev_ptr_out = NULL;
    return VN_EBACKEND;
}
vn_status vn_gpu_res_alloc_out(const void *host_ptr, size_t bytes, void **dev_ptr_out) {
    (void)host_ptr; (void)bytes;
    if (dev_ptr_out) *dev_ptr_out = NULL;
    return VN_EBACKEND;
}
void vn_gpu_res_commit_out(const void *host_ptr, size_t bytes, void *dev_ptr, int synced_to_host) {
    (void)host_ptr; (void)bytes; (void)dev_ptr; (void)synced_to_host;
}
vn_status vn_gpu_res_ensure_host(void *host_ptr, size_t bytes) {
    (void)host_ptr; (void)bytes;
    return VN_OK;
}
void *vn_gpu_res_find(const void *host_ptr, size_t bytes) { (void)host_ptr; (void)bytes; return NULL; }
int vn_gpu_res_is_host_valid(const void *host_ptr, size_t bytes) { (void)host_ptr; (void)bytes; return 1; }
uint64_t vn_gpu_res_gen(const void *host_ptr) { (void)host_ptr; return 0; }
void vn_gpu_res_set_pin(const void *host_ptr, int delta) { (void)host_ptr; (void)delta; }
void vn_gpu_res_invalidate(const void *host_ptr) { (void)host_ptr; }
vn_status vn_gpu_res_alloc_out_fp16(const void *host_ptr, size_t n_elems, float centre, void **dev_ptr_out) {
    (void)host_ptr; (void)n_elems; (void)centre;
    if (dev_ptr_out) *dev_ptr_out = NULL;
    return VN_EBACKEND;
}
void vn_gpu_res_commit_out_fp16(const void *host_ptr, size_t n_elems, float centre, void *dev_ptr, int synced_to_host) {
    (void)host_ptr; (void)n_elems; (void)centre; (void)dev_ptr; (void)synced_to_host;
}
vn_status vn_gpu_res_get_ro_fp16(const void *host_ptr, size_t n_elems, float centre, void **dev_fp16_out,
                                 float *centre_out) {
    (void)host_ptr; (void)n_elems; (void)centre;
    if (dev_fp16_out) *dev_fp16_out = NULL;
    if (centre_out) *centre_out = 0.0f;
    return VN_EBACKEND;
}
vn_status vn_gpu_res_dequant_to_host(void *host_ptr, const void *dev_fp16, size_t n_elems, float centre) {
    (void)host_ptr; (void)dev_fp16; (void)n_elems; (void)centre;
    return VN_EBACKEND;
}
vn_status vn_gpu_fill_fp16(void *dev_fp16, size_t n_elems, float val) {
    (void)dev_fp16; (void)n_elems; (void)val;
    return VN_EBACKEND;
}
int vn_gpu_res_is_fp16(const void *host_ptr) { (void)host_ptr; return 0; }
float vn_gpu_res_fp16_centre(const void *host_ptr) { (void)host_ptr; return 0.0f; }
void *vn_gpu_staging_get(size_t bytes) { (void)bytes; return NULL; }
void *vn_gpu_stream_compute(void) { return NULL; }
void *vn_gpu_stream_xfer(void) { return NULL; }
vn_status vn_gpu_sync(void) { return VN_EBACKEND; }
const char *vn_gpu_cufft_strerror(int cufft_err) { (void)cufft_err; return "CUFFT_UNAVAILABLE"; }
vn_status vn_gpu_report_cuda_err(const char *where, int cuda_err, vn_status fallback_st) {
    (void)where; (void)cuda_err;
    return fallback_st;
}
vn_status vn_gpu_report_cufft_err(const char *where, int cufft_err) {
    (void)where; (void)cufft_err;
    return VN_EBACKEND;
}

vn_status vn_gpu_spec_fstat_seg(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_coh_segcomb_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                  const vn_templates *tpl, float *stat, vn_counters *cnt) {
    (void)spec; (void)sp; (void)tpl; (void)stat; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_coh_segcomb_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                  const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                  const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    (void)spec; (void)sp; (void)bank; (void)box; (void)tile; (void)sel; (void)arena; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_incoh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                   const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                   const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    (void)spec; (void)sp; (void)bank; (void)box; (void)tile; (void)sel; (void)arena; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                   const vn_templates *tpl, float *stat, vn_counters *cnt) {
    (void)spec; (void)sp; (void)tpl; (void)stat; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_prep_bandseries(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                 const vn_tile_geom *tile, vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    (void)d; (void)spec; (void)box; (void)tile; (void)arena; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_prep_bandseries_opts(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                      const vn_tile_geom *tile, int has_t0, double t0_gps, int has_n,
                                      int64_t n_samp, vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    (void)d; (void)spec; (void)box; (void)tile; (void)has_t0; (void)t0_gps; (void)has_n; (void)n_samp;
    (void)arena; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_spec_fft_seg(const vn_spectra_spec *spec, const vn_bandseries *bs,
                              const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_spec_dib_h4(const vn_spectra_spec *spec, const vn_bandseries *bs,
                             const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_spec_sc_a(const vn_spectra_spec *spec, const vn_bandseries *bs,
                           const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    (void)spec; (void)bs; (void)g; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_incoh_tree_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                 const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                 const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    (void)spec; (void)sp; (void)bank; (void)box; (void)tile; (void)sel; (void)arena; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_maxplus_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                              const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                              const vn_select_spec *sel, vn_arena *arena, vn_survivors *out, vn_counters *cnt) {
    (void)spec; (void)sp; (void)bank; (void)box; (void)tile; (void)sel; (void)arena; (void)out; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_spec_zoom_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                const vn_gpu_spec_geom *g, const vn_spectra_request *req, int64_t n_req,
                                vn_segspectra *out, vn_counters *cnt) {
    (void)spec; (void)bs; (void)g; (void)req; (void)n_req; (void)out; (void)cnt;
    return VN_EBACKEND;
}
void vn_gpu_zoom_invalidate_cache(void) {}
vn_status vn_gpu_compact_threshold(const float *stat, const uint32_t *flags, int64_t n, float x,
                                   int32_t *idx_out, int64_t *n_pass_out, int64_t *n_keep_out) {
    (void)stat; (void)flags; (void)n; (void)x; (void)idx_out; (void)n_pass_out; (void)n_keep_out;
    return VN_EBACKEND;
}
vn_status vn_gpu_topk_hist(const float *stat, int64_t n, int64_t K, int32_t *idx_out) {
    (void)stat; (void)n; (void)K; (void)idx_out;
    return VN_EBACKEND;
}
vn_status vn_gpu_survivors_sort(vn_survivors *s, vn_arena *scratch) {
    (void)s; (void)scratch;
    return VN_EBACKEND;
}
vn_status vn_gpu_survivors_sort_dedup(vn_survivors *s, vn_arena *scratch) {
    (void)s; (void)scratch;
    return VN_EBACKEND;
}
vn_status vn_gpu_select_apply(const vn_select_spec *spec, vn_survivors *s, vn_arena *arena,
                              vn_select_stats *st, vn_counters *cnt) {
    (void)spec; (void)s; (void)arena; (void)st; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_child_gather_power_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                       const vn_templates *tpl, float *stat, int do_sort,
                                       vn_counters *cnt) {
    (void)spec; (void)sp; (void)tpl; (void)stat; (void)do_sort; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_incoh_tree_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                 const vn_templates *tpl, float *stat, vn_counters *cnt) {
    (void)spec; (void)sp; (void)tpl; (void)stat; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_maxplus_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                              const vn_templates *tpl, float *stat, vn_counters *cnt) {
    (void)spec; (void)sp; (void)tpl; (void)stat; (void)cnt;
    return VN_EBACKEND;
}
vn_status vn_gpu_children_box(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                              const vn_survivors *P, int64_t i0, int64_t i1, const vn_box *box,
                              const vn_tile_geom *tile, vn_arena *arena, vn_templates *out,
                              vn_counters *cnt, int64_t *max_children) {
    (void)cs; (void)cb; (void)ps; (void)P; (void)i0; (void)i1; (void)box; (void)tile;
    (void)arena; (void)out; (void)cnt; (void)max_children;
    return VN_EBACKEND;
}
#endif
