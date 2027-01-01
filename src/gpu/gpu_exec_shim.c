/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_exec_shim.c -- Mode control, registry plan eligibility check, and GPU=0 stubs.
 *
 * Compiled into both CPU (GPU=0) and GPU (GPU=1) builds without modifying any G1 scaffold files.
 */
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_exec.h"
#include "gpu_internal.h"
#include "../exec/exec_internal.h"

static int g_gpu_exec_mode = -1;
#ifdef VN_HAVE_CUDA
static int g_gpu_device_only_alloc = 0;
#endif
static vn_gpu_exec_stats g_last_stats = {0};
static pthread_mutex_t g_stats_mu = PTHREAD_MUTEX_INITIALIZER;

int vn_gpu_exec_device_only_alloc(void) {
#ifdef VN_HAVE_CUDA
    return __atomic_load_n(&g_gpu_device_only_alloc, __ATOMIC_RELAXED);
#else
    return 0;
#endif
}

void vn_gpu_exec_set_device_only_alloc(int on) {
#ifdef VN_HAVE_CUDA
    __atomic_store_n(&g_gpu_device_only_alloc, on ? 1 : 0, __ATOMIC_RELAXED);
#else
    (void)on;
#endif
}

static int init_mode_from_env(void) {
    const char *env = getenv("VERNIER_GPU_EXEC");
    if (env && env[0] != '\0') {
        int v = atoi(env);
        if (v >= VN_GPU_EXEC_KERNEL_BY_KERNEL && v <= VN_GPU_EXEC_WHOLE_TILE) return v;
    }
    return VN_GPU_EXEC_WHOLE_TILE;
}

void vn_gpu_exec_set_mode(int mode) {
    if (mode < VN_GPU_EXEC_KERNEL_BY_KERNEL) mode = VN_GPU_EXEC_KERNEL_BY_KERNEL;
    if (mode > VN_GPU_EXEC_WHOLE_TILE) mode = VN_GPU_EXEC_WHOLE_TILE;
    __atomic_store_n(&g_gpu_exec_mode, mode, __ATOMIC_RELAXED);
}

int vn_gpu_exec_get_mode(void) {
    int m = __atomic_load_n(&g_gpu_exec_mode, __ATOMIC_RELAXED);
    if (m < 0) {
        m = init_mode_from_env();
        __atomic_store_n(&g_gpu_exec_mode, m, __ATOMIC_RELAXED);
    }
    return m;
}

void vn_gpu_exec_last_stats(vn_gpu_exec_stats *out) {
    if (!out) return;
    pthread_mutex_lock(&g_stats_mu);
    *out = g_last_stats;
    pthread_mutex_unlock(&g_stats_mu);
}

void vn_gpu_exec_record_stats(const vn_gpu_exec_stats *st) {
    if (!st) return;
    pthread_mutex_lock(&g_stats_mu);
    g_last_stats = *st;
    pthread_mutex_unlock(&g_stats_mu);
}

int vn_gpu_plan_eligible(const vn_plan *p) {
#ifndef VN_HAVE_CUDA
    (void)p;
    return 0;
#else
    if (!p || !vn_gpu_available()) return 0;
    if (p->n_stages < 1 || p->n_spectra < 1) return 0;
    if (p->box.fdd_curved) return 0; /* the curved braking region is CPU-only */

    /* Prep may be WLS (runs on GPU) or sinc_ref (CPU prep, bandseries uploaded once per tile).
     * However, if an explicit CPU-only impl was requested on WLS, honor it. */
    if (p->prep.resampler == VN_RESAMP_WLS && p->prep.resampler_impl > 0) {
        if (vn_impl_device("pass", "wls", p->prep.resampler_impl) != 1) return 0;
    }

    /* Every stage's spectra provider and combiner must have a CUDA implementation (and no explicit CPU-only impl). */
    for (int32_t k = 0; k < p->n_stages; k++) {
        const vn_stage_spec *S = &p->stages[k];
        if (S->spectra < 0 || S->spectra >= p->n_spectra) return 0;
        const vn_spectra_spec *SS = &p->spectra[S->spectra];
        /* min_valid_frac is supported on fft_seg / sc_a power providers; adapt_dof runs in unified exec.c. */
        if (SS->min_valid_frac > 0.0 &&
            ((SS->kind != VN_SPEC_FFT_SEG && SS->kind != VN_SPEC_SC_A) || SS->emit != VN_EMIT_POWER))
            return 0;
        /* Antenna 'ab': CPU only. Antenna 'f': cuda_sc_a (sc_a power, f32, unmerged detectors, fixed sc_R within the
         * GPU tap limit), so that the whole-tile executor never needs the host fallback for it. */
        if (SS->antenna != VN_ANT_PER_DETECTOR &&
            !(SS->antenna == VN_ANT_F && SS->kind == VN_SPEC_SC_A && SS->emit == VN_EMIT_POWER &&
              SS->storage == VN_STORE_F32 && !p->prep.merge_detectors && SS->sc_R >= 1 && SS->sc_R <= 32)) return 0;
        if (SS->keep_n > 0) return 0;                       /* term keep mask: CPU only */
        if (SS->weight_n > 0) return 0;                     /* term weights: CPU only */
        if (SS->storage != VN_STORE_F32 && !(SS->storage == VN_STORE_F16C && SS->emit == VN_EMIT_POWER)) return 0;
        const char *sk = vn_gpu_spec_kind_str(SS->kind);
        if (!vn_gpu_has_cuda_impl("spectra", sk)) return 0;
        if (SS->impl > 0 && vn_impl_device("spectra", sk, SS->impl) != 1) return 0;

        if (S->combine.stat != 0 &&
            !(S->combine.stat == 1 && S->combine.kind == VN_COMB_COH_SEGCOMB && S->combine.bt_P == 0 &&
              (S->combine.variant == VN_VAR_AUTO || S->combine.variant == VN_VAR_SEG_REC)))
            return 0;
        const char *ck = vn_gpu_comb_kind_str(S->combine.kind);
        const char *cv = vn_gpu_comb_var_str(S->combine.variant);
        if (!vn_gpu_has_cuda_impl(ck, cv)) return 0;
        if (S->combine.backend != VN_BACKEND_AUTO && S->combine.backend != VN_BACKEND_GPU) return 0;
        if (S->combine.impl > 0 && vn_impl_device(ck, cv, S->combine.impl) != 1) return 0;
    }
    return 1;
#endif
}

int vn_gpu_is_active_backend(void) {
#ifdef VN_HAVE_CUDA
    return vn_gpu_get_active_backend() == VN_BACKEND_GPU ? 1 : 0;
#else
    return 0;
#endif
}

/* ---- Non-CUDA (GPU=0) build stubs ------------------------------------------------------------------------------- */
#ifndef VN_HAVE_CUDA
vn_status vn_gpu_plan_tile_vram_est(const vn_plan *p, const vn_data *d, int64_t tile, vn_gpu_vram_est *out) {
    (void)p; (void)d; (void)tile;
    if (out) memset(out, 0, sizeof *out);
    return VN_EBACKEND;
}

vn_status vn_gpu_execute_tile(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                              vn_tile_result **out) {
    (void)p; (void)d; (void)tile; (void)opts;
    if (out) *out = NULL;
    return VN_EBACKEND;
}

vn_status vn_gpu_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                 const void *w2_ptr, vn_tile_result **out) {
    (void)p; (void)d; (void)tile; (void)opts; (void)w2_ptr;
    if (out) *out = NULL;
    return VN_EBACKEND;
}

vn_status vn_gpu_execute_tile_kbk(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                  vn_tile_result **out) {
    (void)p; (void)d; (void)tile; (void)opts;
    if (out) *out = NULL;
    return VN_EBACKEND;
}

vn_status vn_gpu_execute_tile_kbk_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                     const void *w2_ptr, vn_tile_result **out) {
    (void)p; (void)d; (void)tile; (void)opts; (void)w2_ptr;
    if (out) *out = NULL;
    return VN_EBACKEND;
}

vn_status vn_gpu_mixed_begin(int kbk_mode, const struct vn_x_dev_ops **ops_out, void **ctx_out) {
    (void)kbk_mode;
    if (ops_out) *ops_out = NULL;
    if (ctx_out) *ctx_out = NULL;
    return VN_EBACKEND;
}

void vn_gpu_mixed_end(void *ctx) { (void)ctx; }

vn_status vn_gpu_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                               const vn_exec_opts *opts, vn_tile_result **outs, vn_gpu_exec_stats *stats_out) {
    (void)p; (void)d; (void)tiles; (void)n_tiles; (void)opts; (void)outs;
    if (stats_out) memset(stats_out, 0, sizeof *stats_out);
    return VN_EBACKEND;
}

void vn_gpu_exec_cleanup(void) {}
#endif
