/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_child_gather.cu -- CUDA sorted child gathers & GPU child enumeration:
 *   1. GPU sorted child gather for power spectra (`vn_gpu_child_gather_power_ex`, `vn_gpu_incoh_tree_list`):
 *      - CUB radix sort of arbitrary child lists by `(fd_order << 32 | f_bin_u32)` eliminating the
 *        19x uncoalesced random-gather DRAM penalty (measured);
 *      - Adaptive 1D / 2D segment-chunked coalesced gather saturating all 30 SMs;
 *      - Supports `do_sort = 0` vs `do_sort = 1` for direct unsorted-vs-sorted A/B benchmarking.
 *   2. GPU sorted child gather + shared-memory cone Viterbi (`vn_gpu_maxplus_list`) for MAXPLUS_TRACK lists.
 *   3. GPU child enumeration, deduplication, and locality sorting (`vn_gpu_children_box`):
 *      - Parallel per-parent enumeration for `rect_window` and `minkowski_ellipsoid` on `fftgrid`,
 *        `rect_fmean`, `a2star`, and `a3star` with exact padded-box region clipping;
 *      - Exact `m_max` conformance check, stable CUB radix sort by `(c0, c1, c2)` preserving
 *        first-parent-wins deduplication via `cub::DeviceSelect::Flagged`, and parallel `lam` eval.
 */
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <cub/cub.cuh>
#include <thrust/iterator/counting_iterator.h>

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "gpu_internal.h"
extern "C" {
#include "../combine/combine_internal.h"
#include "../bank/bank_internal.h"
}

static double cg_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

/* =================================================================================================================
 * 1. Sorted Child Gather on Power Spectra (INCOH_TREE list & generic sorted power child gather)
 * ================================================================================================================= */
typedef struct {
    double t_mid;
    double t2;
    double u_s;
    int64_t k0;
    int32_t s;
    int32_t _pad;
} vn_cg_seg_t;

typedef struct {
    int32_t n_col;
    int32_t uniform_1d;
    double fd0;
    double inv_dfd;
    double inv_scale_fd;
    double inv_scale_fdd;
    const double *col_fd;
    const double *col_fdd;
} vn_cg_col_lk_t;

__device__ __forceinline__ int32_t cg_col_find(const vn_cg_col_lk_t *lk, double fd_loc, double fdd) {
    if (lk->n_col <= 1 || !lk->col_fd) return 0;
    if (lk->uniform_1d) {
        int32_t ci = (int32_t)floor((fd_loc - lk->fd0) * lk->inv_dfd + 0.5);
        if (ci < 0) ci = 0;
        if (ci >= lk->n_col) ci = lk->n_col - 1;
        return ci;
    }
    int32_t best = 0;
    double best_d2 = DBL_MAX;
    for (int32_t c = 0; c < lk->n_col; c++) {
        double d1 = (fd_loc - lk->col_fd[c]) * lk->inv_scale_fd;
        double d2 = lk->col_fdd ? ((fdd - lk->col_fdd[c]) * lk->inv_scale_fdd) : 0.0;
        double dist2 = d1 * d1 + d2 * d2;
        if (dist2 < best_d2) { best_d2 = dist2; best = c; }
    }
    return best;
}

__global__ void k_cg_build_keys(const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                int32_t n_tpl, double inv_df, double fd_bucket_scale, int64_t k0_ref,
                                int32_t pad_bins, uint64_t *__restrict__ keys_out, int32_t *__restrict__ idx_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n_tpl) return;
    /* Coarse drift bucket (4-bin span resolution) in high bits + bin index in low bits:
     * keeps warp lanes within 1-2 cache lines across all segments even for continuous A3* / A2* fd values. */
    int64_t fdb = (int64_t)floor(lam_fd[i] * fd_bucket_scale + 0.5);
    uint32_t hi = (uint32_t)((int32_t)fdb) ^ 0x80000000u;
    int64_t b = (int64_t)floor(lam_f[i] * inv_df + 0.5) - k0_ref + (int64_t)pad_bins;
    uint32_t lo = (b < 0) ? 0u : ((b > 0x7FFFFFFFLL) ? 0x7FFFFFFFu : (uint32_t)b);
    keys_out[i] = ((uint64_t)hi << 32) | (uint64_t)lo;
    idx_out[i] = i;
}

template <typename SpT>
__device__ __forceinline__ float cg_load_sp(const SpT *p);

template <>
__device__ __forceinline__ float cg_load_sp<float>(const float *p) { return __ldg(p); }

template <>
__device__ __forceinline__ float cg_load_sp<__half>(const __half *p) { return __half2float(__ldg(p)); }

template <typename SpT>
__global__ void k_cg_gather_power_1d(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                                     int64_t row_len, int32_t pad_bins, double inv_df,
                                     const vn_cg_seg_t *__restrict__ aseg, int32_t M_act,
                                     vn_cg_col_lk_t lk,
                                     const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                     const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                                     int32_t n_tpl, float fp16_centre, float *__restrict__ stat_out) {
    int32_t pos = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (pos >= n_tpl) return;
    int32_t orig = perm ? perm[pos] : pos;
    double f = lam_f[orig], fd = lam_fd[orig], fdd = lam_fdd[orig];
    double fb = __dmul_rn(f, inv_df);
    double fi_d = floor(fb);
    double ff = fb - fi_d;
    if (ff < 0.0) ff = 0.0;
    if (ff >= 1.0) { fi_d += 1.0; ff = 0.0; }
    int64_t fi = (int64_t)fi_d;
    int32_t fq = (int32_t)floor(ff * 1073741824.0);
    if (fq >= (1 << 30)) fq = (1 << 30) - 1;
    if (fq < 0) fq = 0;
    const int single_col = (lk.n_col <= 1);
    const int has_fdd = (fdd != 0.0);
    float sum = 0.0f;
    int32_t hit = 0;
    if (single_col && !has_fdd) {
        for (int32_t m = 0; m < M_act; m++) {
            vn_cg_seg_t S = aseg[m];
            double db = __dadd_rn(__dadd_rn(__dmul_rn(__dmul_rn(fd, S.t_mid), inv_df), -S.u_s), 0.5);
            double di_d = floor(db);
            double df_m = db - di_d;
            if (df_m < 0.0) df_m = 0.0;
            if (df_m >= 1.0) { di_d += 1.0; df_m = 0.0; }
            int32_t tq = (int32_t)ceil((1.0 - df_m) * 1073741824.0);
            if (tq < 1) tq = 1;
            if (tq > (1 << 30)) tq = (1 << 30);
            int64_t idx = fi + (int64_t)di_d + ((fq > tq - 1) ? 1 : 0) - S.k0 + (int64_t)pad_bins;
            if ((uint64_t)idx < (uint64_t)row_len) {
                sum += cg_load_sp<SpT>(sp_data + (size_t)S.s * seg_stride + (size_t)idx);
                hit++;
            }
        }
    } else {
        for (int32_t m = 0; m < M_act; m++) {
            vn_cg_seg_t S = aseg[m];
            double t = S.t_mid;
            int32_t ci = single_col ? 0 : cg_col_find(&lk, fd + fdd * t, fdd);
            double dnu = __dadd_rn(__dmul_rn(fd, t), __dmul_rn(__dmul_rn(0.5, fdd), S.t2));
            double db = __dadd_rn(__dadd_rn(__dmul_rn(dnu, inv_df), -S.u_s), 0.5);
            double di_d = floor(db);
            double df_m = db - di_d;
            if (df_m < 0.0) df_m = 0.0;
            if (df_m >= 1.0) { di_d += 1.0; df_m = 0.0; }
            int32_t tq = (int32_t)ceil((1.0 - df_m) * 1073741824.0);
            if (tq < 1) tq = 1;
            if (tq > (1 << 30)) tq = (1 << 30);
            int64_t idx = fi + (int64_t)di_d + ((fq > tq - 1) ? 1 : 0) - S.k0 + (int64_t)pad_bins;
            if ((uint64_t)idx < (uint64_t)row_len) {
                sum += cg_load_sp<SpT>(sp_data + (size_t)S.s * seg_stride + (size_t)ci * sp_stride + (size_t)idx);
                hit++;
            }
        }
    }
    if (fp16_centre != 0.0f) sum += (float)hit * fp16_centre;
    stat_out[orig] = sum;
}

template <typename SpT>
__global__ void k_cg_gather_power_2d(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                                     int64_t row_len, int32_t pad_bins, double inv_df,
                                     const vn_cg_seg_t *__restrict__ aseg, int32_t M_act, int32_t seg_chunk,
                                     vn_cg_col_lk_t lk,
                                     const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                     const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                                     int32_t n_tpl, float fp16_centre, float *__restrict__ stat_out) {
    int32_t pos = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (pos >= n_tpl) return;
    int32_t m0 = (int32_t)blockIdx.y * seg_chunk;
    int32_t m1 = m0 + seg_chunk;
    if (m1 > M_act) m1 = M_act;
    if (m0 >= m1) return;

    int32_t orig = perm ? perm[pos] : pos;
    double f = lam_f[orig], fd = lam_fd[orig], fdd = lam_fdd[orig];
    double fb = __dmul_rn(f, inv_df);
    double fi_d = floor(fb);
    double ff = fb - fi_d;
    if (ff < 0.0) ff = 0.0;
    if (ff >= 1.0) { fi_d += 1.0; ff = 0.0; }
    int64_t fi = (int64_t)fi_d;
    int32_t fq = (int32_t)floor(ff * 1073741824.0);
    if (fq >= (1 << 30)) fq = (1 << 30) - 1;
    if (fq < 0) fq = 0;
    const int single_col = (lk.n_col <= 1);
    const int has_fdd = (fdd != 0.0);
    float sum = 0.0f;
    int32_t hit = 0;
    if (single_col && !has_fdd) {
        for (int32_t m = m0; m < m1; m++) {
            vn_cg_seg_t S = aseg[m];
            double db = __dadd_rn(__dadd_rn(__dmul_rn(__dmul_rn(fd, S.t_mid), inv_df), -S.u_s), 0.5);
            double di_d = floor(db);
            double df_m = db - di_d;
            if (df_m < 0.0) df_m = 0.0;
            if (df_m >= 1.0) { di_d += 1.0; df_m = 0.0; }
            int32_t tq = (int32_t)ceil((1.0 - df_m) * 1073741824.0);
            if (tq < 1) tq = 1;
            if (tq > (1 << 30)) tq = (1 << 30);
            int64_t idx = fi + (int64_t)di_d + ((fq > tq - 1) ? 1 : 0) - S.k0 + (int64_t)pad_bins;
            if ((uint64_t)idx < (uint64_t)row_len) {
                sum += cg_load_sp<SpT>(sp_data + (size_t)S.s * seg_stride + (size_t)idx);
                hit++;
            }
        }
    } else {
        for (int32_t m = m0; m < m1; m++) {
            vn_cg_seg_t S = aseg[m];
            double t = S.t_mid;
            int32_t ci = single_col ? 0 : cg_col_find(&lk, fd + fdd * t, fdd);
            double dnu = __dadd_rn(__dmul_rn(fd, t), __dmul_rn(__dmul_rn(0.5, fdd), S.t2));
            double db = __dadd_rn(__dadd_rn(__dmul_rn(dnu, inv_df), -S.u_s), 0.5);
            double di_d = floor(db);
            double df_m = db - di_d;
            if (df_m < 0.0) df_m = 0.0;
            if (df_m >= 1.0) { di_d += 1.0; df_m = 0.0; }
            int32_t tq = (int32_t)ceil((1.0 - df_m) * 1073741824.0);
            if (tq < 1) tq = 1;
            if (tq > (1 << 30)) tq = (1 << 30);
            int64_t idx = fi + (int64_t)di_d + ((fq > tq - 1) ? 1 : 0) - S.k0 + (int64_t)pad_bins;
            if ((uint64_t)idx < (uint64_t)row_len) {
                sum += cg_load_sp<SpT>(sp_data + (size_t)S.s * seg_stride + (size_t)ci * sp_stride + (size_t)idx);
                hit++;
            }
        }
    }
    if (fp16_centre != 0.0f) sum += (float)hit * fp16_centre;
    atomicAdd(&stat_out[orig], sum);
}

static vn_status cg_gather_power_launch_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                            const double *d_lf, const double *d_lfd, const double *d_lfdd,
                                            int32_t n_tpl, float *d_stat, int do_sort,
                                            vn_counters *cnt, cudaStream_t stream) {
    const int32_t N = spec->N;
    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const double df = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df;

    const int use_fp16 = vn_gpu_should_use_fp16_combine(spec, sp);
    const size_t sp_elems = (size_t)sp->n_seg * seg_stride;
    void *d_sp = NULL;
    float fp16_centre = 0.0f;
    vn_status vs;
    if (use_fp16) {
        vs = vn_gpu_res_get_ro_fp16(sp->data, sp_elems, VN_GPU_FP16_CENTRE, &d_sp, &fp16_centre);
    } else {
        vs = vn_gpu_res_get_ro(sp->data, sp_elems * sizeof(float), &d_sp);
    }
    if (vs != VN_OK) return vs;

    vn_cg_seg_t *h_aseg = (vn_cg_seg_t *)malloc((size_t)N * sizeof *h_aseg);
    if (!h_aseg) return VN_ENOMEM;
    int32_t M_act = 0;
    double t_min = DBL_MAX, t_max = -DBL_MAX;
    int64_t k0_ref = 0;
    for (int32_t i = 0; i < N; i++) {
        int32_t s = s_start + i;
        if (sp->seg_active && !sp->seg_active[s]) continue;
        double tm = sp->t_mid[s];
        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
        int64_t k0_s = sp->k0 ? sp->k0[s] : 0;
        if (tm < t_min) t_min = tm;
        if (tm > t_max) t_max = tm;
        if (M_act == 0) k0_ref = k0_s;
        h_aseg[M_act].t_mid = tm;
        h_aseg[M_act].t2 = tm * tm;
        h_aseg[M_act].u_s = u_s;
        h_aseg[M_act].k0 = k0_s;
        h_aseg[M_act].s = s;
        h_aseg[M_act]._pad = 0;
        M_act++;
    }
    double T_span = (M_act > 1 && t_max > t_min) ? (t_max - t_min) : sp->T_seg;
    double fd_bucket_scale = 0.25 * T_span * inv_df;
    if (M_act == 0) {
        free(h_aseg);
        cudaMemsetAsync(d_stat, 0, (size_t)n_tpl * sizeof(float), stream);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
        return VN_OK;
    }

    vn_col_lookup lk_h;
    vn_col_lookup_init(&lk_h, sp);

    /* Scratch slot 2: active segs + optional col_fd/fdd (keeps slot 0/1 free for caller / sort). */
    size_t off_seg  = 0;
    size_t off_cfd  = VN_ROUND_UP(off_seg + (size_t)M_act * sizeof(vn_cg_seg_t), 64);
    size_t off_cfdd = VN_ROUND_UP(off_cfd + (sp->n_col > 1 && sp->col_fd ? (size_t)sp->n_col * sizeof(double) : 64u), 64);
    size_t tot_ws2  = off_cfdd + (sp->n_col > 1 && sp->col_fdd ? (size_t)sp->n_col * sizeof(double) : 64u) + 64u;
    uint8_t *d_ws2 = NULL;
    vs = vn_gpu_scratch_get(2, tot_ws2, (void **)&d_ws2);
    if (vs != VN_OK) { free(h_aseg); return vs; }

    vn_cg_seg_t *d_aseg = (vn_cg_seg_t *)(d_ws2 + off_seg);
    double *d_cfd  = (sp->n_col > 1 && sp->col_fd)  ? (double *)(d_ws2 + off_cfd)  : NULL;
    double *d_cfdd = (sp->n_col > 1 && sp->col_fdd) ? (double *)(d_ws2 + off_cfdd) : NULL;

    cudaMemcpyAsync(d_aseg, h_aseg, (size_t)M_act * sizeof(vn_cg_seg_t), cudaMemcpyHostToDevice, stream);
    if (d_cfd)  cudaMemcpyAsync(d_cfd, sp->col_fd, (size_t)sp->n_col * sizeof(double), cudaMemcpyHostToDevice, stream);
    if (d_cfdd) cudaMemcpyAsync(d_cfdd, sp->col_fdd, (size_t)sp->n_col * sizeof(double), cudaMemcpyHostToDevice, stream);

    int32_t *d_perm = NULL;
    if (do_sort && n_tpl > 64) {
        size_t tb = 0;
        cub::DeviceRadixSort::SortPairs((void *)NULL, tb, (uint64_t *)NULL, (uint64_t *)NULL,
                                        (int32_t *)NULL, (int32_t *)NULL, n_tpl, 0, 64, stream);
        size_t ok0 = 0;
        size_t ok1 = VN_ROUND_UP(ok0 + (size_t)n_tpl * sizeof(uint64_t), 64);
        size_t ov0 = VN_ROUND_UP(ok1 + (size_t)n_tpl * sizeof(uint64_t), 64);
        size_t ov1 = VN_ROUND_UP(ov0 + (size_t)n_tpl * sizeof(int32_t), 64);
        size_t otb = VN_ROUND_UP(ov1 + (size_t)n_tpl * sizeof(int32_t), 64);
        uint8_t *d_ws1 = NULL;
        if (vn_gpu_scratch_get(1, otb + tb + 64u, (void **)&d_ws1) == VN_OK) {
            uint64_t *d_k0 = (uint64_t *)(d_ws1 + ok0);
            uint64_t *d_k1 = (uint64_t *)(d_ws1 + ok1);
            int32_t  *d_v0 = (int32_t *)(d_ws1 + ov0);
            int32_t  *d_v1 = (int32_t *)(d_ws1 + ov1);
            int blk = 256, grd = (n_tpl + blk - 1) / blk;
            k_cg_build_keys<<<grd, blk, 0, stream>>>(d_lf, d_lfd, n_tpl, inv_df, fd_bucket_scale, k0_ref, sp->pad_bins, d_k0, d_v0);
            cub::DeviceRadixSort::SortPairs(d_ws1 + otb, tb, d_k0, d_k1, d_v0, d_v1, n_tpl, 0, 64, stream);
            d_perm = d_v1;
        }
    }

    vn_cg_col_lk_t lk_d;
    lk_d.n_col = lk_h.n_col;
    lk_d.uniform_1d = lk_h.uniform_1d;
    lk_d.fd0 = lk_h.fd0;
    lk_d.inv_dfd = lk_h.inv_dfd;
    lk_d.inv_scale_fd = lk_h.inv_scale_fd;
    lk_d.inv_scale_fdd = lk_h.inv_scale_fdd;
    lk_d.col_fd = d_cfd;
    lk_d.col_fdd = d_cfdd;

    int blk = 256;
    int gx = (n_tpl + blk - 1) / blk;
    if (gx < 120 && M_act >= 256) {
        int seg_chunk = (M_act + 15) / 16;
        if (seg_chunk < 64) seg_chunk = 64;
        int gy = (M_act + seg_chunk - 1) / seg_chunk;
        cudaMemsetAsync(d_stat, 0, (size_t)n_tpl * sizeof(float), stream);
        dim3 grid((uint32_t)gx, (uint32_t)gy, 1);
        if (use_fp16) {
            k_cg_gather_power_2d<__half><<<grid, blk, 0, stream>>>(
                (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, seg_chunk, lk_d, d_lf, d_lfd, d_lfdd, d_perm, n_tpl, fp16_centre, d_stat);
        } else {
            k_cg_gather_power_2d<float><<<grid, blk, 0, stream>>>(
                (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, seg_chunk, lk_d, d_lf, d_lfd, d_lfdd, d_perm, n_tpl, 0.0f, d_stat);
        }
    } else {
        if (use_fp16) {
            k_cg_gather_power_1d<__half><<<gx, blk, 0, stream>>>(
                (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, lk_d, d_lf, d_lfd, d_lfdd, d_perm, n_tpl, fp16_centre, d_stat);
        } else {
            k_cg_gather_power_1d<float><<<gx, blk, 0, stream>>>(
                (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, lk_d, d_lf, d_lfd, d_lfdd, d_perm, n_tpl, 0.0f, d_stat);
        }
    }
    /* h_aseg was copied via pageable cudaMemcpyAsync (synchronously staged by CUDA driver before return). */
    free(h_aseg);
    if (cudaGetLastError() != cudaSuccess) return VN_EBACKEND;

    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
    vn_count(cnt, VN_U_SUM_TERM, (uint64_t)n_tpl * (uint64_t)M_act);
    return VN_OK;
}

extern "C" vn_status vn_gpu_child_gather_power_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                                  const vn_templates *tpl, float *stat, int do_sort,
                                                  vn_counters *cnt) {
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (!tpl || tpl->n < 0) return VN_EINVAL;
    if (tpl->n == 0) return VN_OK;
    if (tpl->n > (int64_t)INT32_MAX || !stat) return VN_EINVAL;

    vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t n_tpl = (int32_t)tpl->n;
    size_t off_lf   = 0;
    size_t off_lfd  = VN_ROUND_UP(off_lf + (size_t)n_tpl * sizeof(double), 64);
    size_t off_lfdd = VN_ROUND_UP(off_lfd + (size_t)n_tpl * sizeof(double), 64);
    size_t off_stat = VN_ROUND_UP(off_lfdd + (size_t)n_tpl * sizeof(double), 64);
    uint8_t *d_ws0 = NULL;
    vs = vn_gpu_scratch_get(0, off_stat + (size_t)n_tpl * sizeof(float) + 64u, (void **)&d_ws0);
    if (vs != VN_OK) return vs;

    double *d_lf   = (double *)(d_ws0 + off_lf);
    double *d_lfd  = (double *)(d_ws0 + off_lfd);
    double *d_lfdd = (double *)(d_ws0 + off_lfdd);
    float  *d_stat = (float *)(d_ws0 + off_stat);

    cudaMemcpyAsync(d_lf, tpl->lam[0], (size_t)n_tpl * sizeof(double), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_lfd, tpl->lam[1], (size_t)n_tpl * sizeof(double), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_lfdd, tpl->lam[2], (size_t)n_tpl * sizeof(double), cudaMemcpyHostToDevice, stream);

    vs = cg_gather_power_launch_dev(spec, sp, d_lf, d_lfd, d_lfdd, n_tpl, d_stat, do_sort, cnt, stream);
    if (vs != VN_OK) return vs;

    cudaMemcpyAsync(stat, d_stat, (size_t)n_tpl * sizeof(float), cudaMemcpyDeviceToHost, stream);
    if (cudaStreamSynchronize(stream) != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
    return VN_OK;
}

extern "C" vn_status vn_gpu_incoh_tree_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                            const vn_templates *tpl, float *stat, vn_counters *cnt) {
    vn_counters local;
    vn_counters_zero(&local);
    vn_status st = vn_gpu_child_gather_power_ex(spec, sp, tpl, stat, 1, &local);
    if (st == VN_OK && cnt) {
        vn_count(cnt, VN_U_TEMPLATE, local.u[VN_U_TEMPLATE]);
        vn_count(cnt, VN_U_TREE_NODE, local.u[VN_U_SUM_TERM]);
    }
    return st;
}

extern "C" vn_status vn_gpu_incoh_tree_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                                const double *d_f, const double *d_fd, const double *d_fdd,
                                                int64_t n_tpl, float *d_stat, vn_counters *cnt) {
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (n_tpl < 0 || n_tpl > (int64_t)INT32_MAX || (n_tpl > 0 && (!d_f || !d_fd || !d_fdd || !d_stat)))
        return VN_EINVAL;
    if (n_tpl == 0) return VN_OK;
    vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    vn_counters local;
    vn_counters_zero(&local);
    vs = cg_gather_power_launch_dev(spec, sp, d_f, d_fd, d_fdd, (int32_t)n_tpl, d_stat, 1, &local, stream);
    if (vs == VN_OK && cnt) {
        vn_count(cnt, VN_U_TEMPLATE, local.u[VN_U_TEMPLATE]);
        vn_count(cnt, VN_U_TREE_NODE, local.u[VN_U_SUM_TERM]);
    }
    return vs;
}

/* =================================================================================================================
 * 2. Sorted Child Gather + Shared-Memory Cone DP for MAXPLUS_TRACK list (vn_gpu_maxplus_list)
 * ================================================================================================================= */
template <typename SpT>
__global__ void k_cg_maxplus_cone_list(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                                       int64_t row_len, int32_t pad_bins, double df_seg, double inv_df,
                                       const vn_cg_seg_t *__restrict__ segs, int32_t N, vn_cg_col_lk_t lk,
                                       const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                       const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                                       int32_t n_tpl, int32_t W_cone, int32_t k_end_local,
                                       int32_t d_plus, int32_t d_minus, int32_t J, int32_t J_cells,
                                       float fp16_centre, float fp16_bias,
                                       float *__restrict__ stat_out) {
    /* One block processes one sorted child template's backward cone [0, W_cone) in shared memory (W_cone <= 512). */
    constexpr int MAX_C = 512;
    __shared__ float sV0a[MAX_C];
    __shared__ float sV0b[MAX_C];
    __shared__ float sV1a[MAX_C];
    __shared__ float sV1b[MAX_C];

    int32_t pos = (int32_t)blockIdx.x;
    if (pos >= n_tpl) return;
    int32_t orig = perm ? perm[pos] : pos;
    int32_t tx = (int32_t)threadIdx.x;

    double f_end = lam_f[orig], fd = lam_fd[orig], fdd = lam_fdd[orig];
    double f0 = f_end - (double)k_end_local * df_seg;
    const int single_col = (lk.n_col <= 1);

    /* Load g = 0 */
    {
        vn_cg_seg_t S = segs[0];
        double t = S.t_mid;
        int32_t ci = single_col ? 0 : cg_col_find(&lk, fd + fdd * t, fdd);
        double nu0 = __dadd_rn(__dadd_rn(f0, __dmul_rn(fd, t)), __dmul_rn(0.5 * fdd, S.t2));
        int64_t b0 = (int64_t)floor(nu0 * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
        for (int32_t k = tx; k < W_cone; k += (int32_t)blockDim.x) {
            float v = 0.0f;
            if (S.s >= 0) {
                int64_t idx = b0 + (int64_t)k;
                if ((uint64_t)idx < (uint64_t)row_len)
                    v = cg_load_sp<SpT>(sp_data + (size_t)S.s * seg_stride + (size_t)ci * sp_stride + (size_t)idx);
                else
                    v = -fp16_centre;
            }
            sV0a[k] = v;
            if (J) sV1a[k] = v;
        }
    }
    __syncthreads();

    float *v0c = sV0a, *v0n = sV0b;
    float *v1c = sV1a, *v1n = sV1b;

    for (int32_t g = 1; g < N; g++) {
        vn_cg_seg_t S = segs[g];
        double t = S.t_mid;
        int32_t ci = single_col ? 0 : cg_col_find(&lk, fd + fdd * t, fdd);
        double nu0 = __dadd_rn(__dadd_rn(f0, __dmul_rn(fd, t)), __dmul_rn(0.5 * fdd, S.t2));
        int64_t b0 = (int64_t)floor(nu0 * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;

        for (int32_t k = tx; k < W_cone; k += (int32_t)blockDim.x) {
            float sg = 0.0f;
            if (S.s >= 0) {
                int64_t idx = b0 + (int64_t)k;
                if ((uint64_t)idx < (uint64_t)row_len)
                    sg = cg_load_sp<SpT>(sp_data + (size_t)S.s * seg_stride + (size_t)ci * sp_stride + (size_t)idx);
                else
                    sg = -fp16_centre;
            }
            int32_t j0 = k - d_plus; if (j0 < 0) j0 = 0;
            int32_t j1 = k + d_minus; if (j1 >= W_cone) j1 = W_cone - 1;
            float m0 = v0c[j0];
            for (int32_t j = j0 + 1; j <= j1; j++) m0 = fmaxf(m0, v0c[j]);
            v0n[k] = sg + m0;
            if (J) {
                float m1 = v1c[j0];
                for (int32_t j = j0 + 1; j <= j1; j++) m1 = fmaxf(m1, v1c[j]);
                int32_t jj0 = k - J_cells; if (jj0 < 0) jj0 = 0;
                int32_t jj1 = k + J_cells; if (jj1 >= W_cone) jj1 = W_cone - 1;
                float mj = v0c[jj0];
                for (int32_t j = jj0 + 1; j <= jj1; j++) mj = fmaxf(mj, v0c[j]);
                v1n[k] = sg + fmaxf(m1, mj);
            }
        }
        __syncthreads();
        float *sw = v0c; v0c = v0n; v0n = sw;
        if (J) { sw = v1c; v1c = v1n; v1n = sw; }
    }

    if (tx == 0) {
        stat_out[orig] = (J ? v1c[k_end_local] : v0c[k_end_local]) + fp16_bias;
    }
}

static vn_status cg_maxplus_list_launch_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                            const double *d_lf, const double *d_lfd, const double *d_lfdd,
                                            int32_t n_tpl, float *d_stat, vn_counters *cnt, cudaStream_t stream) {
    const int32_t N = spec->N;
    const int32_t d_minus = spec->delta_minus;
    const int32_t d_plus = spec->delta_plus;
    const int32_t J = spec->J;
    const int32_t J_cells = spec->J_cells;

    int64_t reach_lo = 0, reach_hi = 0;
    if (N > 1) {
        if (J == 0) {
            reach_lo = (int64_t)(N - 1) * (int64_t)d_plus;
            reach_hi = (int64_t)(N - 1) * (int64_t)d_minus;
        } else {
            int32_t ml = (J_cells > d_plus) ? J_cells : d_plus;
            int32_t mh = (J_cells > d_minus) ? J_cells : d_minus;
            reach_lo = (int64_t)(N - 2) * (int64_t)d_plus + (int64_t)ml;
            reach_hi = (int64_t)(N - 2) * (int64_t)d_minus + (int64_t)mh;
        }
    }
    int64_t max_cone = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    if (reach_lo > max_cone) reach_lo = max_cone;
    if (reach_hi > max_cone) reach_hi = max_cone;
    int32_t W_cone = (int32_t)(reach_lo + reach_hi + 1);
    if (W_cone > 512) return VN_ENOTIMPL;

    const int32_t s_start = (sp->n_seg - N) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const double df_seg = 1.0 / ((double)sp->P * sp->T_seg);
    const double inv_df = 1.0 / df_seg;

    const int use_fp16 = vn_gpu_should_use_fp16_combine(spec, sp);
    const size_t sp_elems = (size_t)sp->n_seg * seg_stride;
    void *d_sp = NULL;
    float fp16_centre = 0.0f;
    vn_status vs;
    if (use_fp16) {
        vs = vn_gpu_res_get_ro_fp16(sp->data, sp_elems, VN_GPU_FP16_CENTRE, &d_sp, &fp16_centre);
    } else {
        vs = vn_gpu_res_get_ro(sp->data, sp_elems * sizeof(float), &d_sp);
    }
    if (vs != VN_OK) return vs;

    vn_cg_seg_t *h_segs = (vn_cg_seg_t *)malloc((size_t)N * sizeof *h_segs);
    if (!h_segs) return VN_ENOMEM;
    int64_t k0_ref = 0;
    int32_t n_act_mp = 0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s = s_start + g;
        double tm = sp->t_mid[s];
        double u_s = sp->subbin_u ? sp->subbin_u[s] : 0.0;
        int64_t k0_s = sp->k0 ? sp->k0[s] : 0;
        if (g == N / 2) k0_ref = k0_s;
        h_segs[g].t_mid = tm;
        h_segs[g].t2 = tm * tm;
        h_segs[g].u_s = u_s;
        h_segs[g].k0 = k0_s;
        int32_t act = (!sp->seg_active || sp->seg_active[s]) ? 1 : 0;
        h_segs[g].s = act ? s : -1;
        if (act) n_act_mp++;
        h_segs[g]._pad = 0;
    }
    const float fp16_bias = use_fp16 ? ((float)n_act_mp * fp16_centre) : 0.0f;
    double T_span = (N > 1) ? fabs(h_segs[N - 1].t_mid - h_segs[0].t_mid) : sp->T_seg;
    double fd_bucket_scale = 0.25 * (T_span > 0.0 ? T_span : sp->T_seg) * inv_df;

    vn_col_lookup lk_h;
    vn_col_lookup_init(&lk_h, sp);

    size_t off_seg  = 0;
    size_t off_cfd  = VN_ROUND_UP(off_seg + (size_t)N * sizeof(vn_cg_seg_t), 64);
    size_t off_cfdd = VN_ROUND_UP(off_cfd + (sp->n_col > 1 && sp->col_fd ? (size_t)sp->n_col * sizeof(double) : 64u), 64);
    size_t tot_ws2  = off_cfdd + (sp->n_col > 1 && sp->col_fdd ? (size_t)sp->n_col * sizeof(double) : 64u) + 64u;
    uint8_t *d_ws2 = NULL;
    vs = vn_gpu_scratch_get(2, tot_ws2, (void **)&d_ws2);
    if (vs != VN_OK) { free(h_segs); return vs; }

    vn_cg_seg_t *d_segs = (vn_cg_seg_t *)(d_ws2 + off_seg);
    double *d_cfd  = (sp->n_col > 1 && sp->col_fd)  ? (double *)(d_ws2 + off_cfd)  : NULL;
    double *d_cfdd = (sp->n_col > 1 && sp->col_fdd) ? (double *)(d_ws2 + off_cfdd) : NULL;

    cudaMemcpyAsync(d_segs, h_segs, (size_t)N * sizeof(vn_cg_seg_t), cudaMemcpyHostToDevice, stream);
    if (d_cfd)  cudaMemcpyAsync(d_cfd, sp->col_fd, (size_t)sp->n_col * sizeof(double), cudaMemcpyHostToDevice, stream);
    if (d_cfdd) cudaMemcpyAsync(d_cfdd, sp->col_fdd, (size_t)sp->n_col * sizeof(double), cudaMemcpyHostToDevice, stream);

    int32_t *d_perm = NULL;
    if (n_tpl > 64) {
        size_t tb = 0;
        cub::DeviceRadixSort::SortPairs((void *)NULL, tb, (uint64_t *)NULL, (uint64_t *)NULL,
                                        (int32_t *)NULL, (int32_t *)NULL, n_tpl, 0, 64, stream);
        size_t ok0 = 0;
        size_t ok1 = VN_ROUND_UP(ok0 + (size_t)n_tpl * sizeof(uint64_t), 64);
        size_t ov0 = VN_ROUND_UP(ok1 + (size_t)n_tpl * sizeof(uint64_t), 64);
        size_t ov1 = VN_ROUND_UP(ov0 + (size_t)n_tpl * sizeof(int32_t), 64);
        size_t otb = VN_ROUND_UP(ov1 + (size_t)n_tpl * sizeof(int32_t), 64);
        uint8_t *d_ws1 = NULL;
        if (vn_gpu_scratch_get(1, otb + tb + 64u, (void **)&d_ws1) == VN_OK) {
            uint64_t *d_k0 = (uint64_t *)(d_ws1 + ok0);
            uint64_t *d_k1 = (uint64_t *)(d_ws1 + ok1);
            int32_t  *d_v0 = (int32_t *)(d_ws1 + ov0);
            int32_t  *d_v1 = (int32_t *)(d_ws1 + ov1);
            int blk = 256, grd = (n_tpl + blk - 1) / blk;
            k_cg_build_keys<<<grd, blk, 0, stream>>>(d_lf, d_lfd, n_tpl, inv_df, fd_bucket_scale, k0_ref, sp->pad_bins, d_k0, d_v0);
            cub::DeviceRadixSort::SortPairs(d_ws1 + otb, tb, d_k0, d_k1, d_v0, d_v1, n_tpl, 0, 64, stream);
            d_perm = d_v1;
        }
    }

    vn_cg_col_lk_t lk_d = {lk_h.n_col, lk_h.uniform_1d, lk_h.fd0, lk_h.inv_dfd,
                           lk_h.inv_scale_fd, lk_h.inv_scale_fdd, d_cfd, d_cfdd};
    int blk = (W_cone <= 64) ? 64 : ((W_cone <= 128) ? 128 : 256);
    if (use_fp16) {
        k_cg_maxplus_cone_list<__half><<<n_tpl, blk, 0, stream>>>(
            (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, df_seg, inv_df,
            d_segs, N, lk_d, d_lf, d_lfd, d_lfdd, d_perm, n_tpl, W_cone, (int32_t)reach_lo,
            d_plus, d_minus, J, J_cells, fp16_centre, fp16_bias, d_stat);
    } else {
        k_cg_maxplus_cone_list<float><<<n_tpl, blk, 0, stream>>>(
            (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, df_seg, inv_df,
            d_segs, N, lk_d, d_lf, d_lfd, d_lfdd, d_perm, n_tpl, W_cone, (int32_t)reach_lo,
            d_plus, d_minus, J, J_cells, 0.0f, 0.0f, d_stat);
    }
    free(h_segs);
    if (cudaGetLastError() != cudaSuccess) return VN_EBACKEND;

    uint64_t n_bnd = (N > 1) ? (uint64_t)(N - 1) : 0u;
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
    vn_count(cnt, VN_U_MAXPLUS_CELL, (uint64_t)(1 + J) * (uint64_t)n_tpl * (uint64_t)W_cone * n_bnd);
    return VN_OK;
}

extern "C" vn_status vn_gpu_maxplus_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                         const vn_templates *tpl, float *stat, vn_counters *cnt) {
    if (!spec || !sp || !tpl) return VN_EINVAL;
    if (sp->emit != VN_EMIT_POWER || spec->G > 1) return VN_ENOTIMPL;
    if (spec->delta_minus < 0 || spec->delta_plus < 0 || spec->J < 0 || spec->J > 1) return VN_EINVAL;
    if (spec->J == 1 && spec->J_cells < 1) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (tpl->n == 0) return VN_OK;
    if (tpl->n > (int64_t)INT32_MAX || !stat) return VN_EINVAL;

    vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t n_tpl = (int32_t)tpl->n;
    size_t off_lf   = 0;
    size_t off_lfd  = VN_ROUND_UP(off_lf + (size_t)n_tpl * sizeof(double), 64);
    size_t off_lfdd = VN_ROUND_UP(off_lfd + (size_t)n_tpl * sizeof(double), 64);
    size_t off_stat = VN_ROUND_UP(off_lfdd + (size_t)n_tpl * sizeof(double), 64);
    uint8_t *d_ws0 = NULL;
    vs = vn_gpu_scratch_get(0, off_stat + (size_t)n_tpl * sizeof(float) + 64u, (void **)&d_ws0);
    if (vs != VN_OK) return vs;

    double *d_lf   = (double *)(d_ws0 + off_lf);
    double *d_lfd  = (double *)(d_ws0 + off_lfd);
    double *d_lfdd = (double *)(d_ws0 + off_lfdd);
    float  *d_stat = (float *)(d_ws0 + off_stat);

    cudaMemcpyAsync(d_lf, tpl->lam[0], (size_t)n_tpl * sizeof(double), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_lfd, tpl->lam[1], (size_t)n_tpl * sizeof(double), cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_lfdd, tpl->lam[2], (size_t)n_tpl * sizeof(double), cudaMemcpyHostToDevice, stream);

    vs = cg_maxplus_list_launch_dev(spec, sp, d_lf, d_lfd, d_lfdd, n_tpl, d_stat, cnt, stream);
    if (vs != VN_OK) return vs;

    cudaMemcpyAsync(stat, d_stat, (size_t)n_tpl * sizeof(float), cudaMemcpyDeviceToHost, stream);
    if (cudaStreamSynchronize(stream) != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
    return VN_OK;
}

extern "C" vn_status vn_gpu_maxplus_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                             const double *d_f, const double *d_fd, const double *d_fdd,
                                             int64_t n_tpl, float *d_stat, vn_counters *cnt) {
    if (!spec || !sp) return VN_EINVAL;
    if (sp->emit != VN_EMIT_POWER || spec->G > 1) return VN_ENOTIMPL;
    if (spec->delta_minus < 0 || spec->delta_plus < 0 || spec->J < 0 || spec->J > 1) return VN_EINVAL;
    if (spec->J == 1 && spec->J_cells < 1) return VN_EINVAL;
    vn_status vs = vn_comb_validate_spectra(sp, VN_EMIT_POWER, spec->N);
    if (vs != VN_OK) return vs;
    if (n_tpl < 0 || n_tpl > (int64_t)INT32_MAX || (n_tpl > 0 && (!d_f || !d_fd || !d_fdd || !d_stat)))
        return VN_EINVAL;
    if (n_tpl == 0) return VN_OK;
    vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    return cg_maxplus_list_launch_dev(spec, sp, d_f, d_fd, d_fdd, (int32_t)n_tpl, d_stat, cnt, stream);
}

/* =================================================================================================================
 * 3. GPU Child Enumeration, Deduplication, Sorting & Threshold Compaction (Device-Resident Pipeline)
 * ================================================================================================================= */
typedef struct {
    int32_t ex_n, ex_nz, ex_nhp;
    int32_t use_fast;
    float h[3];
    float eb1[VN_CH_EX_MAX], eb2[VN_CH_EX_MAX], ew[VN_CH_EX_MAX];
    float ez1[VN_CH_EX_MAX], ez2[VN_CH_EX_MAX], ezh[VN_CH_EX_MAX];
    float ez_err[VN_CH_EX_MAX];
    int8_t hp_type[VN_CH_EX_HP];
    float hp_a[VN_CH_EX_HP], hp_b[VN_CH_EX_HP], hp_err[VN_CH_EX_HP];
    float hp_err_max;
    float eb_err_max;
} vn_gpu_ex_fast_t;

typedef struct {
    double d[3];
    int64_t i[3];
    float f[3];
} vn_gpu_y_t;

typedef struct {
    vn_bank_tile b;
    vn_enclosure_kind encl;
    int nd;
    double Mi[3][3];
    float Mi_f[3][3];
    float invA_f;
    int mink_fast;
    double h[3];
    int32_t wlo[3], whi[3];
    int clip_region;
    vn__region r;
    double hs_a[VN_BANK_MAX_HS][3]; /* precomputed gen^T * hs.n for O(1) interior-box shortcut */
    double hs_rhs[VN_BANK_MAX_HS];  /* hs.b - hs.n . (O + gen * (nt + shift)) */
    int clip_tile_faces;            /* 1: also clip final-stage deduplicated children to tile_faces=1 (I5) */
    vn__region r_tf;
    const vn__exact_geom *d_eg;     /* exact_cell polytope geometry in device memory (slot 8) */
    const vn_gpu_ex_fast_t *d_egf;  /* exact-guarded fp32 mirror of d_eg (slot 8) */
    const double *d_pat;            /* pattern offsets M * o_j (3 * pat_k doubles in slot 8) */
    int32_t pat_k;
} vn_gpu_ch_ctx_t;

__device__ __forceinline__ int dev_par(int64_t v) { return (int)(v & 1); }

/* Exact device mirror of column_range_clamped / vn__column_range in src/bank/bank.c. */
__device__ __forceinline__ int dev_column_range_clamped(const vn_bank_tile *b, const vn__region *r,
                                                        int64_t N1, int64_t N2, double xl, double xh,
                                                        int64_t *lo, int64_t *hi) {
    double x1 = (double)N1 + b->shift[1];
    double x2 = (double)N2 + b->shift[2];
    double fd = r->O[1] + b->gen[1][1] * x1 + b->gen[1][2] * x2;
    double fdd = r->O[2] + b->gen[2][2] * x2;
    double fb = r->O[0] + b->gen[0][1] * x1 + b->gen[0][2] * x2;
    for (int i = 0; i < r->nhs; i++) {
        const vn__hs &hs = r->hs[i];
        double v = hs.n[1] * fd + hs.n[2] * fdd;
        if (hs.n[0] == 0.0) {
            if (hs.open ? !(v < hs.b) : !(v <= hs.b)) return 0;
            continue;
        }
        double F = (hs.b - v) / hs.n[0];
        double x = (F - fb) / b->gen[0][0] - b->shift[0];
        if (hs.n[0] > 0.0) {
            double bound = hs.open ? ceil(x) - 1.0 : floor(x);
            if (bound < xh) xh = bound;
        } else {
            double bound = hs.open ? floor(x) + 1.0 : ceil(x);
            if (bound > xl) xl = bound;
        }
    }
    if (!(xl <= xh)) return 0;
    int64_t L = (int64_t)xl, H = (int64_t)xh;
    if ((b->kind == VN_BANK_A3STAR || b->kind == VN_BANK_A2STAR) && !b->is_pattern) {
        int p = dev_par(N1);
        if (dev_par(L) != p) L++;
        if (dev_par(H) != p) H--;
        if (L > H) return 0;
    }
    *lo = L;
    *hi = H;
    return 1;
}

__device__ __forceinline__ int dev_column_range(const vn_bank_tile *b, const vn__region *r,
                                                int64_t N1, int64_t N2, int64_t *lo, int64_t *hi) {
    double xl = (double)((int64_t)b->lo[0] + r->nt[0]);
    double xh = (double)((int64_t)b->hi[0] - 1 + r->nt[0]);
    return dev_column_range_clamped(b, r, N1, N2, xl, xh, lo, hi);
}

__device__ __forceinline__ int dev_region_contains(const vn_bank_tile *b, const vn__region *r,
                                                   int64_t N0, int64_t N1, int64_t N2) {
    if (b->kind == VN_BANK_A3STAR && !b->is_pattern && (dev_par(N0) != dev_par(N1) || dev_par(N1) != dev_par(N2))) return 0;
    if (b->kind == VN_BANK_A2STAR && !b->is_pattern && dev_par(N0) != dev_par(N1)) return 0;
    if (b->gen[1][1] == 0.0 && N1 != 0) return 0;
    if (b->gen[2][2] == 0.0 && N2 != 0) return 0;
    int64_t lo, hi;
    if (!dev_column_range_clamped(b, r, N1, N2, -4503599627370496.0, 4503599627370496.0, &lo, &hi)) return 0;
    return (N0 >= lo && N0 <= hi);
}

__device__ __forceinline__ void dev_parent_coords(const vn_gpu_ch_ctx_t *x, double l0, double l1, double l2,
                                                  vn_gpu_y_t &y) {
    const vn_bank_tile *b = &x->b;
    double r0 = l0 - b->origin[0], r1 = l1 - b->origin[1], r2 = l2 - b->origin[2];
    y.d[0] = y.d[1] = y.d[2] = 0.0;
    if (x->nd >= 3) y.d[2] = r2 / b->gen[2][2] - b->shift[2];
    if (x->nd >= 2) y.d[1] = (r1 - b->gen[1][2] * (y.d[2] + b->shift[2])) / b->gen[1][1] - b->shift[1];
    y.d[0] = (r0 - b->gen[0][1] * (y.d[1] + b->shift[1]) - b->gen[0][2] * (y.d[2] + b->shift[2])) / b->gen[0][0] - b->shift[0];
    #pragma unroll
    for (int d = 0; d < 3; d++) {
        double fl = floor(y.d[d]);
        y.i[d] = (int64_t)fl;
        y.f[d] = (float)(y.d[d] - fl);
    }
}

__device__ __forceinline__ void dev_parent_bounds(const vn_gpu_ch_ctx_t *x, const vn_gpu_y_t &y,
                                                  int64_t &lo1, int64_t &hi1, int64_t &lo2, int64_t &hi2,
                                                  int64_t &r0_rect, int &interior) {
    const vn_bank_tile *b = &x->b;
    lo2 = hi2 = lo1 = hi1 = 0;
    if (x->encl == VN_ENCL_RECT_WINDOW) {
        int64_t r1 = (x->nd >= 2) ? (int64_t)floor(y.d[1] + 0.5) : 0;
        int64_t r2 = (x->nd >= 3) ? (int64_t)floor(y.d[2] + 0.5) : 0;
        lo1 = r1 + ((x->nd >= 2) ? x->wlo[1] : 0);
        hi1 = r1 + ((x->nd >= 2) ? x->whi[1] : 0);
        lo2 = r2 + ((x->nd >= 3) ? x->wlo[2] : 0);
        hi2 = r2 + ((x->nd >= 3) ? x->whi[2] : 0);
    } else {
        if (x->nd >= 3) { lo2 = (int64_t)ceil(y.d[2] - x->h[2]); hi2 = (int64_t)floor(y.d[2] + x->h[2]); }
        if (x->nd >= 2) { lo1 = (int64_t)ceil(y.d[1] - x->h[1]); hi1 = (int64_t)floor(y.d[1] + x->h[1]); }
    }
    r0_rect = (x->encl == VN_ENCL_RECT_WINDOW) ? (int64_t)floor(y.d[0] + 0.5) : 0;
    int64_t blo0 = (x->encl == VN_ENCL_RECT_WINDOW) ? (r0_rect + x->wlo[0]) : (int64_t)ceil(y.d[0] - x->h[0]);
    int64_t bhi0 = (x->encl == VN_ENCL_RECT_WINDOW) ? (r0_rect + x->whi[0]) : (int64_t)floor(y.d[0] + x->h[0]);
    interior = (blo0 >= b->lo[0] && bhi0 < b->hi[0] && lo1 >= b->lo[1] && hi1 < b->hi[1] &&
                lo2 >= b->lo[2] && hi2 < b->hi[2]);
    if (interior && x->clip_region) {
        double c_lo[3] = {(double)blo0, (double)lo1, (double)lo2};
        double c_hi[3] = {(double)bhi0, (double)hi1, (double)hi2};
        for (int hi_i = 0; hi_i < x->r.nhs; hi_i++) {
            const double *a = x->hs_a[hi_i];
            double mx = a[0] * (a[0] >= 0.0 ? c_hi[0] : c_lo[0]) +
                        a[1] * (a[1] >= 0.0 ? c_hi[1] : c_lo[1]) +
                        a[2] * (a[2] >= 0.0 ? c_hi[2] : c_lo[2]);
            double rhs = x->hs_rhs[hi_i];
            double slack = 1e-9 * (fabs(rhs) + fabs(mx) + 1.0);
            if (!(mx < rhs - slack)) {
                interior = 0;
                break;
            }
        }
    }
}

/* Exact c1 range from the exact_cell (x1, x2) projection polygon (mirror of children.c:951-968).
 * Uses exact-guarded fp32 (zero divides, 64x higher throughput on Blackwell) and falls back to exact fp64
 * only within conservative error margins of empty/integer boundaries. */
__device__ __forceinline__ int dev_exact_c1_range(const vn__exact_geom *eg, const vn_gpu_ex_fast_t *egf,
                                                  const vn_gpu_y_t &y, int64_t c2,
                                                  int64_t &c1_a, int64_t &c1_b) {
    if (egf && egf->use_fast) {
        float x2_f = (float)(c2 - y.i[2]) - y.f[2];
        float u_lo = -egf->h[1], u_hi = egf->h[1];
        int fallback = 0;
        const int nhp = egf->ex_nhp;
        for (int i = 0; i < nhp; i++) {
            int8_t tp = egf->hp_type[i];
            float v = egf->hp_a[i] - egf->hp_b[i] * x2_f;
            if (tp > 0) {
                if (v < u_hi) u_hi = v;
            } else if (tp < 0) {
                if (v > u_lo) u_lo = v;
            } else {
                float e = egf->hp_err[i];
                if (v < -1e-9f - e) return 0;
                if (v <= -1e-9f + e) { fallback = 1; break; }
            }
        }
        if (!fallback) {
            float m = egf->hp_err_max;
            if (u_lo > u_hi + 2.0f * m) return 0;
            if (u_lo <= u_hi - 2.0f * m) {
                float s_lo = y.f[1] + u_lo;
                float s_hi = y.f[1] + u_hi;
                float mb = m + 1e-4f * (fabsf(s_lo) + fabsf(s_hi) + 1.0f);
                float ca_l = ceilf(s_lo - mb), ca_h = ceilf(s_lo + mb);
                float cb_l = floorf(s_hi - mb), cb_h = floorf(s_hi + mb);
                if (ca_l == ca_h && cb_l == cb_h) {
                    c1_a = y.i[1] + (int64_t)ca_l;
                    c1_b = y.i[1] + (int64_t)cb_l;
                    if (dev_par(c1_a) != dev_par(c2)) c1_a++;
                    return (c1_a <= c1_b) ? 1 : 0;
                }
            }
        }
    }
    double x2 = (double)c2 - y.d[2];
    double u_lo = -eg->h[1], u_hi = eg->h[1];
    for (int i = 0; i < eg->ex_nhp; i++) {
        double n1 = eg->hp1[i], rhs = eg->hpg[i] - eg->hp2[i] * x2;
        if (n1 > 1e-12) {
            double v = rhs / n1;
            if (v < u_hi) u_hi = v;
        } else if (n1 < -1e-12) {
            double v = rhs / n1;
            if (v > u_lo) u_lo = v;
        } else if (rhs < -1e-9) {
            return 0;
        }
    }
    if (u_lo > u_hi) return 0;
    c1_a = (int64_t)ceil(y.d[1] + u_lo);
    c1_b = (int64_t)floor(y.d[1] + u_hi);
    if (dev_par(c1_a) != dev_par(c2)) c1_a++;
    return (c1_a <= c1_b) ? 1 : 0;
}

/* Compute exact unclipped count `na_col` and clipped range `[cl0, ch0]` (count `nk_col`) for one (c1, c2) column.
 * Bit-exact mirror of src/bank/children.c:208-259 and 970-1036, using exact-guarded fp32 with fp64 fallback. */
__device__ __forceinline__ void dev_enum_parent_col(const vn_gpu_ch_ctx_t *x, const vn_gpu_y_t &y,
                                                    int64_t r0_rect, int interior, int64_t c1, int64_t c2,
                                                    int32_t &na_col, int32_t &nk_col,
                                                    int64_t &cl0_out, int64_t &ch0_out) {
    const vn_bank_tile *b = &x->b;
    const int A3 = (b->kind == VN_BANK_A3STAR), A2 = (b->kind == VN_BANK_A2STAR);
    const int st = (A3 || A2) ? 2 : 1;
    na_col = 0;
    nk_col = 0;
    cl0_out = 1;
    ch0_out = 0;
    if (A3 && dev_par(c1) != dev_par(c2)) return;
    int64_t l0 = 1, h0 = 0;
    if (x->encl == VN_ENCL_RECT_WINDOW) {
        l0 = r0_rect + x->wlo[0];
        h0 = r0_rect + x->whi[0];
    } else if (x->encl == VN_ENCL_EXACT_CELL) {
        const vn_gpu_ex_fast_t *egf = x->d_egf;
        int need_fp64 = 1;
        if (egf && egf->use_fast) {
            float x1_f = (float)(c1 - y.i[1]) - y.f[1];
            float x2_f = (float)(c2 - y.i[2]) - y.f[2];
            int z_uncertain = 0;
            const int nz = egf->ex_nz;
            for (int i = 0; i < nz; i++) {
                float v = fabsf(egf->ez1[i] * x1_f + egf->ez2[i] * x2_f);
                float e = egf->ez_err[i];
                if (v > egf->ezh[i] + e) return;
                if (v >= egf->ezh[i] - e) { z_uncertain = 1; break; }
            }
            if (!z_uncertain) {
                float t_lo = -egf->h[0], t_hi = egf->h[0];
                const int en = egf->ex_n;
                for (int i = 0; i < en; i++) {
                    float r = egf->eb1[i] * x1_f + egf->eb2[i] * x2_f;
                    float a = -egf->ew[i] - r, c = egf->ew[i] - r;
                    if (a > t_lo) t_lo = a;
                    if (c < t_hi) t_hi = c;
                }
                float m = egf->eb_err_max;
                if (t_lo > t_hi + 2.0f * m) return;
                if (t_lo <= t_hi - 2.0f * m) {
                    float s_lo = y.f[0] + t_lo;
                    float s_hi = y.f[0] + t_hi;
                    float mb = m + 1e-4f * (fabsf(s_lo) + fabsf(s_hi) + 1.0f);
                    float l0_l = ceilf(s_lo - mb), l0_h = ceilf(s_lo + mb);
                    float h0_l = floorf(s_hi - mb), h0_h = floorf(s_hi + mb);
                    if (l0_l == l0_h && h0_l == h0_h) {
                        l0 = y.i[0] + (int64_t)l0_l;
                        h0 = y.i[0] + (int64_t)h0_l;
                        need_fp64 = 0;
                    }
                }
            }
        }
        if (need_fp64) {
            const vn__exact_geom *eg = x->d_eg;
            double x1 = (double)c1 - y.d[1], x2 = (double)c2 - y.d[2];
            for (int i = 0; i < eg->ex_nz; i++)
                if (fabs(eg->ez1[i] * x1 + eg->ez2[i] * x2) > eg->ezh[i]) return;
            double t_lo = -eg->h[0], t_hi = eg->h[0];
            for (int i = 0; i < eg->ex_n; i++) {
                double r = eg->eb1[i] * x1 + eg->eb2[i] * x2;
                double a = -eg->ew[i] - r, c = eg->ew[i] - r;
                if (a > t_lo) t_lo = a;
                if (c < t_hi) t_hi = c;
            }
            if (t_lo > t_hi) return;
            l0 = (int64_t)ceil(y.d[0] + t_lo);
            h0 = (int64_t)floor(y.d[0] + t_hi);
        }
    } else {
        int need_fp64 = 1;
        if (x->mink_fast) {
            float x1_f = (float)(c1 - y.i[1]) - y.f[1];
            float x2_f = (float)(c2 - y.i[2]) - y.f[2];
            float Af = x->Mi_f[0][0];
            float Bf = x->Mi_f[0][1] * x1_f + x->Mi_f[0][2] * x2_f;
            float Cf = x->Mi_f[1][1] * x1_f * x1_f + 2.0f * x->Mi_f[1][2] * x1_f * x2_f + x->Mi_f[2][2] * x2_f * x2_f;
            float disc_f = Bf * Bf - Af * (Cf - 1.0f);
            float d_err = 2e-4f * (Bf * Bf + Af * (fabsf(Cf) + 1.0f) + 1.0f);
            if (disc_f < -d_err) return;
            if (disc_f > d_err) {
                float rt_f = sqrtf(disc_f);
                float invA = x->invA_f;
                float t_lo = (-Bf - rt_f) * invA;
                float t_hi = (-Bf + rt_f) * invA;
                float s_lo = y.f[0] + t_lo;
                float s_hi = y.f[0] + t_hi;
                float t_err = (d_err / (2.0f * rt_f) + 2e-4f * (fabsf(Bf) + rt_f + 1.0f)) * invA +
                              1e-4f * (fabsf(s_lo) + fabsf(s_hi) + 1.0f);
                float l0_l = ceilf(s_lo - t_err), l0_h = ceilf(s_lo + t_err);
                float h0_l = floorf(s_hi - t_err), h0_h = floorf(s_hi + t_err);
                if (l0_l == l0_h && h0_l == h0_h) {
                    l0 = y.i[0] + (int64_t)l0_l;
                    h0 = y.i[0] + (int64_t)h0_l;
                    need_fp64 = 0;
                }
            }
        }
        if (need_fp64) {
            double x1 = (double)c1 - y.d[1], x2 = (double)c2 - y.d[2];
            double A = x->Mi[0][0];
            double B = x->Mi[0][1] * x1 + x->Mi[0][2] * x2;
            double C = x->Mi[1][1] * x1 * x1 + 2.0 * x->Mi[1][2] * x1 * x2 + x->Mi[2][2] * x2 * x2;
            double disc = B * B - A * (C - 1.0);
            if (disc < 0.0) return;
            double rt = sqrt(disc);
            l0 = (int64_t)ceil(y.d[0] + (-B - rt) / A);
            h0 = (int64_t)floor(y.d[0] + (-B + rt) / A);
        }
    }
    if (A3 || A2) {
        int p = dev_par(c1);
        if (dev_par(l0) != p) l0++;
        if (dev_par(h0) != p) h0--;
    }
    if (l0 > h0) return;
    int64_t col_n = (h0 - l0) / st + 1;
    na_col = (int32_t)col_n;
    int64_t cl0 = l0, ch0 = h0;
    if (!interior) {
        if (c2 < b->lo[2] || c2 >= b->hi[2] || c1 < b->lo[1] || c1 >= b->hi[1]) return;
        cl0 = (l0 < b->lo[0]) ? (int64_t)b->lo[0] : l0;
        ch0 = (h0 >= b->hi[0]) ? ((int64_t)b->hi[0] - 1) : h0;
        if (A3 || A2) {
            int p = dev_par(c1);
            if (dev_par(cl0) != p) cl0++;
            if (dev_par(ch0) != p) ch0--;
        }
        if (cl0 > ch0) return;
        if (x->clip_region) {
            int64_t rlo, rhi;
            if (!dev_column_range(b, &x->r, c1 + x->r.nt[1], c2 + x->r.nt[2], &rlo, &rhi)) return;
            int64_t tlo = rlo - x->r.nt[0], thi = rhi - x->r.nt[0];
            if (tlo > cl0) cl0 = tlo;
            if (thi < ch0) ch0 = thi;
            if (A3 || A2) {
                int p = dev_par(c1);
                if (dev_par(cl0) != p) cl0++;
                if (dev_par(ch0) != p) ch0--;
            }
            if (cl0 > ch0) return;
        }
        col_n = (ch0 - cl0) / st + 1;
    }
    nk_col = (int32_t)col_n;
    cl0_out = cl0;
    ch0_out = ch0;
}

__device__ __forceinline__ void dev_eval_lam(const vn_bank_tile *cb, int32_t v0, int32_t v1, int32_t v2,
                                             double &l0, double &l1, double &l2) {
    double cc0 = __dadd_rn((double)v0, cb->shift[0]);
    double cc1 = __dadd_rn((double)v1, cb->shift[1]);
    double cc2 = __dadd_rn((double)v2, cb->shift[2]);
    l0 = __dadd_rn(__dadd_rn(__dadd_rn(cb->origin[0], __dmul_rn(cb->gen[0][0], cc0)),
                             __dmul_rn(cb->gen[0][1], cc1)),
                   __dmul_rn(cb->gen[0][2], cc2));
    l1 = __dadd_rn(__dadd_rn(__dadd_rn(cb->origin[1], __dmul_rn(cb->gen[1][0], cc0)),
                             __dmul_rn(cb->gen[1][1], cc1)),
                   __dmul_rn(cb->gen[1][2], cc2));
    l2 = __dadd_rn(__dadd_rn(__dadd_rn(cb->origin[2], __dmul_rn(cb->gen[2][0], cc0)),
                             __dmul_rn(cb->gen[2][1], cc1)),
                   __dmul_rn(cb->gen[2][2], cc2));
}

/* Thread-per-parent count (O(1) per (c1, c2) column, zero inner c0 loop!) + optional batch-local tight minmax6! */
__global__ void k_ch_count(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                           const double *__restrict__ p_l0, const double *__restrict__ p_l1,
                           const double *__restrict__ p_l2, const uint32_t *__restrict__ p_flags,
                           int32_t np, int64_t *__restrict__ d_nk, int32_t *__restrict__ d_max_na,
                           int32_t *__restrict__ d_mm6) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t lo0 = INT32_MAX, hi0 = INT32_MIN;
    int32_t lo1 = INT32_MAX, hi1 = INT32_MIN;
    int32_t lo2 = INT32_MAX, hi2 = INT32_MIN;
    if (i < np) {
        if (p_flags && (p_flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) {
            d_nk[i] = 0;
        } else {
            vn_gpu_y_t y;
            dev_parent_coords(ctx, p_l0[i], p_l1[i], p_l2[i], y);
            int32_t na = 0;
            int64_t nk = 0;
            if (ctx->encl == VN_ENCL_PATTERN) {
                na = ctx->pat_k;
                nk = (int64_t)ctx->pat_k;
                if (d_mm6) {
                    const double *pat = ctx->d_pat;
                    for (int32_t j = 0; j < ctx->pat_k; j++) {
                        int32_t v0 = (int32_t)floor(y.d[0] + pat[3 * j + 0] + 0.5);
                        int32_t v1 = (int32_t)floor(y.d[1] + pat[3 * j + 1] + 0.5);
                        int32_t v2 = (int32_t)floor(y.d[2] + pat[3 * j + 2] + 0.5);
                        if (v0 < lo0) lo0 = v0; if (v0 > hi0) hi0 = v0;
                        if (v1 < lo1) lo1 = v1; if (v1 > hi1) hi1 = v1;
                        if (v2 < lo2) lo2 = v2; if (v2 > hi2) hi2 = v2;
                    }
                }
            } else {
                int64_t lo1p, hi1p, lo2p, hi2p, r0_rect;
                int interior;
                dev_parent_bounds(ctx, y, lo1p, hi1p, lo2p, hi2p, r0_rect, interior);
                if (ctx->encl == VN_ENCL_EXACT_CELL) {
                    const vn__exact_geom *eg = ctx->d_eg;
                    for (int64_t c2 = lo2p; c2 <= hi2p; c2++) {
                        int64_t c1_a, c1_b;
                        if (!dev_exact_c1_range(eg, ctx->d_egf, y, c2, c1_a, c1_b)) continue;
                        for (int64_t c1 = c1_a; c1 <= c1_b; c1 += 2) {
                            int32_t na_c, nk_c;
                            int64_t cl0, ch0;
                            dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                            na += na_c;
                            nk += nk_c;
                            if (d_mm6 && nk_c > 0) {
                                int32_t v0a = (int32_t)cl0, v0b = (int32_t)ch0;
                                int32_t v1 = (int32_t)c1, v2 = (int32_t)c2;
                                if (v0a < lo0) lo0 = v0a; if (v0b > hi0) hi0 = v0b;
                                if (v1  < lo1) lo1 = v1;  if (v1  > hi1) hi1 = v1;
                                if (v2  < lo2) lo2 = v2;  if (v2  > hi2) hi2 = v2;
                            }
                        }
                    }
                } else {
                    for (int64_t c2 = lo2p; c2 <= hi2p; c2++) {
                        for (int64_t c1 = lo1p; c1 <= hi1p; c1++) {
                            int32_t na_c, nk_c;
                            int64_t cl0, ch0;
                            dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                            na += na_c;
                            nk += nk_c;
                            if (d_mm6 && nk_c > 0) {
                                int32_t v0a = (int32_t)cl0, v0b = (int32_t)ch0;
                                int32_t v1 = (int32_t)c1, v2 = (int32_t)c2;
                                if (v0a < lo0) lo0 = v0a; if (v0b > hi0) hi0 = v0b;
                                if (v1  < lo1) lo1 = v1;  if (v1  > hi1) hi1 = v1;
                                if (v2  < lo2) lo2 = v2;  if (v2  > hi2) hi2 = v2;
                            }
                        }
                    }
                }
            }
            d_nk[i] = nk;
            if (na > 0) atomicMax(d_max_na, na);
        }
    }
    if (d_mm6) {
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) {
            int32_t t;
            t = __shfl_down_sync(0xFFFFFFFFu, lo0, off); if (t < lo0) lo0 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, hi0, off); if (t > hi0) hi0 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, lo1, off); if (t < lo1) lo1 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, hi1, off); if (t > hi1) hi1 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, lo2, off); if (t < lo2) lo2 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, hi2, off); if (t > hi2) hi2 = t;
        }
        if ((threadIdx.x & 31) == 0 && lo0 <= hi0) {
            atomicMin(&d_mm6[0], lo0); atomicMax(&d_mm6[1], hi0);
            atomicMin(&d_mm6[2], lo1); atomicMax(&d_mm6[3], hi1);
            atomicMin(&d_mm6[4], lo2); atomicMax(&d_mm6[5], hi2);
        }
    }
}

/* Warp-per-parent count for small np / large m_max + optional batch-local tight minmax6! */
__global__ void k_ch_count_warp(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                                const double *__restrict__ p_l0, const double *__restrict__ p_l1,
                                const double *__restrict__ p_l2, const uint32_t *__restrict__ p_flags,
                                int32_t np, int64_t *__restrict__ d_nk, int32_t *__restrict__ d_max_na,
                                int32_t *__restrict__ d_mm6) {
    int32_t gtid = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t i = gtid >> 5;
    int32_t lane = gtid & 31;
    if (i >= np) return;
    if (p_flags && (p_flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) {
        if (lane == 0) d_nk[i] = 0;
        return;
    }
    vn_gpu_y_t y;
    dev_parent_coords(ctx, p_l0[i], p_l1[i], p_l2[i], y);
    int32_t na_lane = 0;
    int64_t nk_lane = 0;
    int32_t lo0 = INT32_MAX, hi0 = INT32_MIN;
    int32_t lo1 = INT32_MAX, hi1 = INT32_MIN;
    int32_t lo2 = INT32_MAX, hi2 = INT32_MIN;
    if (ctx->encl == VN_ENCL_PATTERN) {
        if (lane == 0) { na_lane = ctx->pat_k; nk_lane = (int64_t)ctx->pat_k; }
        if (d_mm6) {
            const double *pat = ctx->d_pat;
            for (int32_t j = lane; j < ctx->pat_k; j += 32) {
                int32_t v0 = (int32_t)floor(y.d[0] + pat[3 * j + 0] + 0.5);
                int32_t v1 = (int32_t)floor(y.d[1] + pat[3 * j + 1] + 0.5);
                int32_t v2 = (int32_t)floor(y.d[2] + pat[3 * j + 2] + 0.5);
                if (v0 < lo0) lo0 = v0; if (v0 > hi0) hi0 = v0;
                if (v1 < lo1) lo1 = v1; if (v1 > hi1) hi1 = v1;
                if (v2 < lo2) lo2 = v2; if (v2 > hi2) hi2 = v2;
            }
        }
    } else {
        int64_t lo1p, hi1p, lo2p, hi2p, r0_rect;
        int interior;
        dev_parent_bounds(ctx, y, lo1p, hi1p, lo2p, hi2p, r0_rect, interior);
        if (ctx->encl == VN_ENCL_EXACT_CELL) {
            const vn__exact_geom *eg = ctx->d_eg;
            for (int64_t c2 = lo2p; c2 <= hi2p; c2++) {
                int64_t c1_a, c1_b;
                if (!dev_exact_c1_range(eg, ctx->d_egf, y, c2, c1_a, c1_b)) continue;
                for (int64_t c1 = c1_a + 2 * (int64_t)lane; c1 <= c1_b; c1 += 64) {
                    int32_t na_c, nk_c;
                    int64_t cl0, ch0;
                    dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                    na_lane += na_c;
                    nk_lane += nk_c;
                    if (d_mm6 && nk_c > 0) {
                        int32_t v0a = (int32_t)cl0, v0b = (int32_t)ch0;
                        int32_t v1 = (int32_t)c1, v2 = (int32_t)c2;
                        if (v0a < lo0) lo0 = v0a; if (v0b > hi0) hi0 = v0b;
                        if (v1  < lo1) lo1 = v1;  if (v1  > hi1) hi1 = v1;
                        if (v2  < lo2) lo2 = v2;  if (v2  > hi2) hi2 = v2;
                    }
                }
            }
        } else {
            int64_t n1 = (hi1p >= lo1p) ? (hi1p - lo1p + 1) : 0;
            int64_t n2 = (hi2p >= lo2p) ? (hi2p - lo2p + 1) : 0;
            int64_t n_cols = n1 * n2;
            for (int64_t col = lane; col < n_cols; col += 32) {
                int64_t c2 = lo2p + col / n1;
                int64_t c1 = lo1p + col % n1;
                int32_t na_c, nk_c;
                int64_t cl0, ch0;
                dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                na_lane += na_c;
                nk_lane += nk_c;
                if (d_mm6 && nk_c > 0) {
                    int32_t v0a = (int32_t)cl0, v0b = (int32_t)ch0;
                    int32_t v1 = (int32_t)c1, v2 = (int32_t)c2;
                    if (v0a < lo0) lo0 = v0a; if (v0b > hi0) hi0 = v0b;
                    if (v1  < lo1) lo1 = v1;  if (v1  > hi1) hi1 = v1;
                    if (v2  < lo2) lo2 = v2;  if (v2  > hi2) hi2 = v2;
                }
            }
        }
    }
    for (int off = 16; off > 0; off >>= 1) {
        na_lane += __shfl_down_sync(0xFFFFFFFFu, na_lane, off);
        nk_lane += __shfl_down_sync(0xFFFFFFFFu, nk_lane, off);
        if (d_mm6) {
            int32_t t;
            t = __shfl_down_sync(0xFFFFFFFFu, lo0, off); if (t < lo0) lo0 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, hi0, off); if (t > hi0) hi0 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, lo1, off); if (t < lo1) lo1 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, hi1, off); if (t > hi1) hi1 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, lo2, off); if (t < lo2) lo2 = t;
            t = __shfl_down_sync(0xFFFFFFFFu, hi2, off); if (t > hi2) hi2 = t;
        }
    }
    if (lane == 0) {
        d_nk[i] = nk_lane;
        if (na_lane > 0) atomicMax(d_max_na, na_lane);
        if (d_mm6 && lo0 <= hi0) {
            atomicMin(&d_mm6[0], lo0); atomicMax(&d_mm6[1], hi0);
            atomicMin(&d_mm6[2], lo1); atomicMax(&d_mm6[3], hi1);
            atomicMin(&d_mm6[4], lo2); atomicMax(&d_mm6[5], hi2);
        }
    }
}

/* Fused direct-key emit (1 thread/parent): emits packed 64-bit key + par directly (zero c0/c1/c2/v0!).
 * LOC_ORD == 0: canonical (c0, c1, c2); LOC_ORD == 1: locality-optimal (c1, c2, c0) for coalesced coherent combine. */
template <int LOC_ORD>
__global__ void k_ch_emit_key(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                              const double *__restrict__ p_l0, const double *__restrict__ p_l1,
                              const double *__restrict__ p_l2, const uint32_t *__restrict__ p_flags,
                              const int64_t *__restrict__ d_off, int32_t np,
                              int64_t blo0, int64_t blo1, int64_t blo2, int sh_hi, int sh_mid,
                              uint64_t *__restrict__ keys_out, uint32_t *__restrict__ par_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= np) return;
    if (p_flags && (p_flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) return;
    vn_gpu_y_t y;
    dev_parent_coords(ctx, p_l0[i], p_l1[i], p_l2[i], y);
    int32_t pos = (int32_t)d_off[i];
    uint32_t u_par = (uint32_t)i;
    if (ctx->encl == VN_ENCL_PATTERN) {
        const double *pat = ctx->d_pat;
        for (int32_t j = 0; j < ctx->pat_k; j++) {
            int64_t c0 = (int64_t)(int32_t)floor(y.d[0] + pat[3 * j + 0] + 0.5);
            int64_t c1 = (int64_t)(int32_t)floor(y.d[1] + pat[3 * j + 1] + 0.5);
            int64_t c2 = (int64_t)(int32_t)floor(y.d[2] + pat[3 * j + 2] + 0.5);
            uint64_t u0 = (uint64_t)(c0 - blo0);
            uint64_t u1 = (uint64_t)(c1 - blo1);
            uint64_t u2 = (uint64_t)(c2 - blo2);
            keys_out[pos] = LOC_ORD ? ((u1 << sh_hi) | (u2 << sh_mid) | u0)
                                    : ((u0 << sh_hi) | (u1 << sh_mid) | u2);
            par_out[pos] = u_par;
            pos++;
        }
        return;
    }
    int64_t lo1, hi1, lo2, hi2, r0_rect;
    int interior;
    dev_parent_bounds(ctx, y, lo1, hi1, lo2, hi2, r0_rect, interior);
    const int st = (ctx->b.kind == VN_BANK_A3STAR || ctx->b.kind == VN_BANK_A2STAR) ? 2 : 1;
    if (ctx->encl == VN_ENCL_EXACT_CELL) {
        const vn__exact_geom *eg = ctx->d_eg;
        for (int64_t c2 = lo2; c2 <= hi2; c2++) {
            int64_t c1_a, c1_b;
            if (!dev_exact_c1_range(eg, ctx->d_egf, y, c2, c1_a, c1_b)) continue;
            uint64_t u2 = (uint64_t)(c2 - blo2);
            for (int64_t c1 = c1_a; c1 <= c1_b; c1 += 2) {
                int32_t na_c, nk_c;
                int64_t cl0, ch0;
                dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                if (nk_c <= 0) continue;
                uint64_t k12 = LOC_ORD
                    ? (((uint64_t)(c1 - blo1) << sh_hi) | (u2 << sh_mid))
                    : (((uint64_t)(c1 - blo1) << sh_mid) | u2);
                for (int64_t c0 = cl0; c0 <= ch0; c0 += 2) {
                    uint64_t u0 = (uint64_t)(c0 - blo0);
                    keys_out[pos] = LOC_ORD ? (k12 | u0) : ((u0 << sh_hi) | k12);
                    par_out[pos] = u_par;
                    pos++;
                }
            }
        }
        return;
    }
    for (int64_t c2 = lo2; c2 <= hi2; c2++) {
        uint64_t u2 = (uint64_t)(c2 - blo2);
        for (int64_t c1 = lo1; c1 <= hi1; c1++) {
            int32_t na_c, nk_c;
            int64_t cl0, ch0;
            dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
            if (nk_c <= 0) continue;
            uint64_t k12 = LOC_ORD
                ? (((uint64_t)(c1 - blo1) << sh_hi) | (u2 << sh_mid))
                : (((uint64_t)(c1 - blo1) << sh_mid) | u2);
            for (int64_t c0 = cl0; c0 <= ch0; c0 += st) {
                uint64_t u0 = (uint64_t)(c0 - blo0);
                keys_out[pos] = LOC_ORD ? (k12 | u0) : ((u0 << sh_hi) | k12);
                par_out[pos] = u_par;
                pos++;
            }
        }
    }
}

/* Sub-warp / warp coalesced direct-key emit (SW = 8 or 32 threads/parent): zero spills, 8-32x better coalescing,
 * emits strictly within [d_off[i], d_off[i+1]) so stable radix sort on (key, par) preserves first-parent-wins! */
template <int SW, int LOC_ORD>
__global__ void k_ch_emit_key_subwarp(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                                      const double *__restrict__ p_l0, const double *__restrict__ p_l1,
                                      const double *__restrict__ p_l2, const uint32_t *__restrict__ p_flags,
                                      const int64_t *__restrict__ d_off, int32_t np,
                                      int64_t blo0, int64_t blo1, int64_t blo2, int sh_hi, int sh_mid,
                                      uint64_t *__restrict__ keys_out, uint32_t *__restrict__ par_out) {
    int32_t gtid = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t i = gtid / SW;
    int32_t lane = gtid & (SW - 1);
    if (i >= np) return;
    if (p_flags && (p_flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) return;
    vn_gpu_y_t y;
    dev_parent_coords(ctx, p_l0[i], p_l1[i], p_l2[i], y);
    int32_t base = (int32_t)d_off[i];
    uint32_t u_par = (uint32_t)i;
    if (ctx->encl == VN_ENCL_PATTERN) {
        const double *pat = ctx->d_pat;
        for (int32_t j = lane; j < ctx->pat_k; j += SW) {
            int64_t c0 = (int64_t)(int32_t)floor(y.d[0] + pat[3 * j + 0] + 0.5);
            int64_t c1 = (int64_t)(int32_t)floor(y.d[1] + pat[3 * j + 1] + 0.5);
            int64_t c2 = (int64_t)(int32_t)floor(y.d[2] + pat[3 * j + 2] + 0.5);
            uint64_t u0 = (uint64_t)(c0 - blo0);
            uint64_t u1 = (uint64_t)(c1 - blo1);
            uint64_t u2 = (uint64_t)(c2 - blo2);
            keys_out[base + j] = LOC_ORD ? ((u1 << sh_hi) | (u2 << sh_mid) | u0)
                                         : ((u0 << sh_hi) | (u1 << sh_mid) | u2);
            par_out[base + j] = u_par;
        }
        return;
    }
    int64_t lo1, hi1, lo2, hi2, r0_rect;
    int interior;
    dev_parent_bounds(ctx, y, lo1, hi1, lo2, hi2, r0_rect, interior);
    const unsigned sub_m = (SW == 32) ? 0xFFFFFFFFu : (((1u << SW) - 1u) << (((int)threadIdx.x & 31) & ~(SW - 1)));
    if (ctx->encl == VN_ENCL_EXACT_CELL) {
        const vn__exact_geom *eg = ctx->d_eg;
        for (int64_t c2 = lo2; c2 <= hi2; c2++) {
            int64_t c1_a, c1_b;
            if (!dev_exact_c1_range(eg, ctx->d_egf, y, c2, c1_a, c1_b)) continue;
            int64_t nc1 = ((c1_b - c1_a) >> 1) + 1;
            uint64_t u2 = (uint64_t)(c2 - blo2);
            for (int64_t k0 = 0; k0 < nc1; k0 += SW) {
                int64_t kk = k0 + lane;
                int32_t na_c = 0, nk_c = 0;
                int64_t cl0 = 1, ch0 = 0, c1 = 0;
                if (kk < nc1) {
                    c1 = c1_a + 2 * kk;
                    dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                }
                int32_t inc = nk_c;
                #pragma unroll
                for (int off = 1; off < SW; off <<= 1) {
                    int32_t v = __shfl_up_sync(sub_m, inc, off, SW);
                    if (lane >= off) inc += v;
                }
                int32_t pos = base + (inc - nk_c);
                base += __shfl_sync(sub_m, inc, SW - 1, SW);
                if (nk_c > 0) {
                    uint64_t k12 = LOC_ORD
                        ? (((uint64_t)(c1 - blo1) << sh_hi) | (u2 << sh_mid))
                        : (((uint64_t)(c1 - blo1) << sh_mid) | u2);
                    for (int64_t c0 = cl0; c0 <= ch0; c0 += 2) {
                        uint64_t u0 = (uint64_t)(c0 - blo0);
                        keys_out[pos] = LOC_ORD ? (k12 | u0) : ((u0 << sh_hi) | k12);
                        par_out[pos] = u_par;
                        pos++;
                    }
                }
            }
        }
        return;
    }
    const unsigned full_m = sub_m;
    int64_t n1 = (hi1 >= lo1) ? (hi1 - lo1 + 1) : 0;
    int64_t n2 = (hi2 >= lo2) ? (hi2 - lo2 + 1) : 0;
    int64_t n_cols = n1 * n2;
    const int st = (ctx->b.kind == VN_BANK_A3STAR || ctx->b.kind == VN_BANK_A2STAR) ? 2 : 1;
    for (int64_t col0 = 0; col0 < n_cols; col0 += SW) {
        int64_t col = col0 + lane;
        int32_t na_c = 0, nk_c = 0;
        int64_t cl0 = 1, ch0 = 0, c1 = 0, c2 = 0;
        if (col < n_cols) {
            c2 = lo2 + col / n1;
            c1 = lo1 + col % n1;
            dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
        }
        int32_t inc = nk_c;
        #pragma unroll
        for (int off = 1; off < SW; off <<= 1) {
            int32_t v = __shfl_up_sync(full_m, inc, off, SW);
            if (lane >= off) inc += v;
        }
        int32_t pos = base + (inc - nk_c);
        base += __shfl_sync(full_m, inc, SW - 1, SW);
        if (nk_c > 0) {
            uint64_t u2 = (uint64_t)(c2 - blo2);
            uint64_t k12 = LOC_ORD
                ? (((uint64_t)(c1 - blo1) << sh_hi) | (u2 << sh_mid))
                : (((uint64_t)(c1 - blo1) << sh_mid) | u2);
            for (int64_t c0 = cl0; c0 <= ch0; c0 += st) {
                uint64_t u0 = (uint64_t)(c0 - blo0);
                keys_out[pos] = LOC_ORD ? (k12 | u0) : ((u0 << sh_hi) | k12);
                par_out[pos] = u_par;
                pos++;
            }
        }
    }
}

/* Sequential packed dedup + optional I5 tile-face filter directly from sorted 64-bit keys (zero random gather!). */
template <int LOC_ORD>
__global__ void k_ch_dedup_flags_packed(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                                        const uint64_t *__restrict__ sorted_keys, int32_t n,
                                        int64_t blo0, int64_t blo1, int64_t blo2,
                                        int sh_hi, int sh_mid, uint64_t mask_mid, uint64_t mask_lo,
                                        uint8_t *__restrict__ keep) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= n) return;
    uint64_t k = sorted_keys[j];
    uint8_t kp = (j == 0 || k != sorted_keys[j - 1]) ? 1u : 0u;
    if (kp && ctx->clip_tile_faces) {
        int64_t v0, v1, v2;
        if constexpr (LOC_ORD) {
            v1 = blo1 + (int64_t)(k >> sh_hi);
            v2 = blo2 + (int64_t)((k >> sh_mid) & mask_mid);
            v0 = blo0 + (int64_t)(k & mask_lo);
        } else {
            v0 = blo0 + (int64_t)(k >> sh_hi);
            v1 = blo1 + (int64_t)((k >> sh_mid) & mask_mid);
            v2 = blo2 + (int64_t)(k & mask_lo);
        }
        if (!dev_region_contains(&ctx->b, &ctx->r_tf, v0 + ctx->r_tf.nt[0], v1 + ctx->r_tf.nt[1], v2 + ctx->r_tf.nt[2]))
            kp = 0u;
    }
    keep[j] = kp;
}

/* Sequential coalesced unpack + lam eval from sorted (key, par) via monotonic uniq_pos (zero random gather!). */
template <int LOC_ORD>
__global__ void k_ch_gather_eval_packed(const vn_bank_tile *__restrict__ cb,
                                        const uint64_t *__restrict__ sorted_keys,
                                        const uint32_t *__restrict__ sorted_par,
                                        const int32_t *__restrict__ uniq_pos, int32_t m, int64_t i0,
                                        int64_t blo0, int64_t blo1, int64_t blo2,
                                        int sh_hi, int sh_mid, uint64_t mask_mid, uint64_t mask_lo,
                                        int32_t *__restrict__ out_c0, int32_t *__restrict__ out_c1,
                                        int32_t *__restrict__ out_c2, int64_t *__restrict__ out_par,
                                        double *__restrict__ out_l0, double *__restrict__ out_l1,
                                        double *__restrict__ out_l2) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= m) return;
    int32_t p = uniq_pos[j];
    uint64_t k = sorted_keys[p];
    int32_t v0, v1, v2;
    if constexpr (LOC_ORD) {
        v1 = (int32_t)(blo1 + (int64_t)(k >> sh_hi));
        v2 = (int32_t)(blo2 + (int64_t)((k >> sh_mid) & mask_mid));
        v0 = (int32_t)(blo0 + (int64_t)(k & mask_lo));
    } else {
        v0 = (int32_t)(blo0 + (int64_t)(k >> sh_hi));
        v1 = (int32_t)(blo1 + (int64_t)((k >> sh_mid) & mask_mid));
        v2 = (int32_t)(blo2 + (int64_t)(k & mask_lo));
    }
    out_c0[j] = v0; out_c1[j] = v1; out_c2[j] = v2;
    out_par[j] = i0 + (int64_t)sorted_par[p];
    double l0, l1, l2;
    dev_eval_lam(cb, v0, v1, v2, l0, l1, l2);
    out_l0[j] = l0; out_l1[j] = l1; out_l2[j] = l2;
}

/* Thread-per-parent emit (tight branchless c0 loop, zero region checks inside!). */
__global__ void k_ch_emit(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                          const double *__restrict__ p_l0, const double *__restrict__ p_l1,
                          const double *__restrict__ p_l2, const uint32_t *__restrict__ p_flags,
                          const int64_t *__restrict__ d_off, int32_t np,
                          int32_t *__restrict__ c0_out, int32_t *__restrict__ c1_out,
                          int32_t *__restrict__ c2_out, uint32_t *__restrict__ par_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= np) return;
    if (p_flags && (p_flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) return;
    vn_gpu_y_t y;
    dev_parent_coords(ctx, p_l0[i], p_l1[i], p_l2[i], y);
    int32_t pos = (int32_t)d_off[i];
    uint32_t u_par = (uint32_t)i;
    if (ctx->encl == VN_ENCL_PATTERN) {
        const double *pat = ctx->d_pat;
        for (int32_t j = 0; j < ctx->pat_k; j++) {
            c0_out[pos] = (int32_t)floor(y.d[0] + pat[3 * j + 0] + 0.5);
            c1_out[pos] = (int32_t)floor(y.d[1] + pat[3 * j + 1] + 0.5);
            c2_out[pos] = (int32_t)floor(y.d[2] + pat[3 * j + 2] + 0.5);
            par_out[pos] = u_par;
            pos++;
        }
        return;
    }
    int64_t lo1, hi1, lo2, hi2, r0_rect;
    int interior;
    dev_parent_bounds(ctx, y, lo1, hi1, lo2, hi2, r0_rect, interior);
    const int st = (ctx->b.kind == VN_BANK_A3STAR || ctx->b.kind == VN_BANK_A2STAR) ? 2 : 1;
    if (ctx->encl == VN_ENCL_EXACT_CELL) {
        const vn__exact_geom *eg = ctx->d_eg;
        for (int64_t c2 = lo2; c2 <= hi2; c2++) {
            int64_t c1_a, c1_b;
            if (!dev_exact_c1_range(eg, ctx->d_egf, y, c2, c1_a, c1_b)) continue;
            int32_t ic2 = (int32_t)c2;
            for (int64_t c1 = c1_a; c1 <= c1_b; c1 += 2) {
                int32_t na_c, nk_c;
                int64_t cl0, ch0;
                dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                if (nk_c <= 0) continue;
                int32_t ic1 = (int32_t)c1;
                for (int64_t c0 = cl0; c0 <= ch0; c0 += 2) {
                    c0_out[pos] = (int32_t)c0;
                    c1_out[pos] = ic1;
                    c2_out[pos] = ic2;
                    par_out[pos] = u_par;
                    pos++;
                }
            }
        }
        return;
    }
    for (int64_t c2 = lo2; c2 <= hi2; c2++) {
        int32_t ic2 = (int32_t)c2;
        for (int64_t c1 = lo1; c1 <= hi1; c1++) {
            int32_t na_c, nk_c;
            int64_t cl0, ch0;
            dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
            if (nk_c <= 0) continue;
            int32_t ic1 = (int32_t)c1;
            for (int64_t c0 = cl0; c0 <= ch0; c0 += st) {
                c0_out[pos] = (int32_t)c0;
                c1_out[pos] = ic1;
                c2_out[pos] = ic2;
                par_out[pos] = u_par;
                pos++;
            }
        }
    }
}

/* Warp-per-parent emit: all 32 lanes emit parent i's columns strictly inside [d_off[i], d_off[i+1]),
 * preserving ascending parent order across parents so stable sort preserves first-parent-wins! */
__global__ void k_ch_emit_warp(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                               const double *__restrict__ p_l0, const double *__restrict__ p_l1,
                               const double *__restrict__ p_l2, const uint32_t *__restrict__ p_flags,
                               const int64_t *__restrict__ d_off, int32_t np,
                               int32_t *__restrict__ c0_out, int32_t *__restrict__ c1_out,
                               int32_t *__restrict__ c2_out, uint32_t *__restrict__ par_out) {
    int32_t gtid = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t i = gtid >> 5;
    int32_t lane = gtid & 31;
    if (i >= np) return;
    if (p_flags && (p_flags[i] & (VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP))) return;
    vn_gpu_y_t y;
    dev_parent_coords(ctx, p_l0[i], p_l1[i], p_l2[i], y);
    int32_t base = (int32_t)d_off[i];
    uint32_t u_par = (uint32_t)i;
    if (ctx->encl == VN_ENCL_PATTERN) {
        const double *pat = ctx->d_pat;
        for (int32_t j = lane; j < ctx->pat_k; j += 32) {
            c0_out[base + j] = (int32_t)floor(y.d[0] + pat[3 * j + 0] + 0.5);
            c1_out[base + j] = (int32_t)floor(y.d[1] + pat[3 * j + 1] + 0.5);
            c2_out[base + j] = (int32_t)floor(y.d[2] + pat[3 * j + 2] + 0.5);
            par_out[base + j] = u_par;
        }
        return;
    }
    int64_t lo1, hi1, lo2, hi2, r0_rect;
    int interior;
    dev_parent_bounds(ctx, y, lo1, hi1, lo2, hi2, r0_rect, interior);
    if (ctx->encl == VN_ENCL_EXACT_CELL) {
        const vn__exact_geom *eg = ctx->d_eg;
        for (int64_t c2 = lo2; c2 <= hi2; c2++) {
            int64_t c1_a, c1_b;
            if (!dev_exact_c1_range(eg, ctx->d_egf, y, c2, c1_a, c1_b)) continue;
            int64_t nc1 = ((c1_b - c1_a) >> 1) + 1;
            int32_t ic2 = (int32_t)c2;
            for (int64_t k0 = 0; k0 < nc1; k0 += 32) {
                int64_t kk = k0 + lane;
                int32_t na_c = 0, nk_c = 0;
                int64_t cl0 = 1, ch0 = 0, c1 = 0;
                if (kk < nc1) {
                    c1 = c1_a + 2 * kk;
                    dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
                }
                int32_t inc = nk_c;
                for (int off = 1; off < 32; off <<= 1) {
                    int32_t v = __shfl_up_sync(0xFFFFFFFFu, inc, off);
                    if (lane >= off) inc += v;
                }
                int32_t pos = base + (inc - nk_c);
                base += __shfl_sync(0xFFFFFFFFu, inc, 31);
                if (nk_c > 0) {
                    int32_t ic1 = (int32_t)c1;
                    for (int64_t c0 = cl0; c0 <= ch0; c0 += 2) {
                        c0_out[pos] = (int32_t)c0;
                        c1_out[pos] = ic1;
                        c2_out[pos] = ic2;
                        par_out[pos] = u_par;
                        pos++;
                    }
                }
            }
        }
        return;
    }
    int64_t n1 = (hi1 >= lo1) ? (hi1 - lo1 + 1) : 0;
    int64_t n2 = (hi2 >= lo2) ? (hi2 - lo2 + 1) : 0;
    int64_t n_cols = n1 * n2;
    const int st = (ctx->b.kind == VN_BANK_A3STAR || ctx->b.kind == VN_BANK_A2STAR) ? 2 : 1;
    for (int64_t col0 = 0; col0 < n_cols; col0 += 32) {
        int64_t col = col0 + lane;
        int32_t na_c = 0, nk_c = 0;
        int64_t cl0 = 1, ch0 = 0, c1 = 0, c2 = 0;
        if (col < n_cols) {
            c2 = lo2 + col / n1;
            c1 = lo1 + col % n1;
            dev_enum_parent_col(ctx, y, r0_rect, interior, c1, c2, na_c, nk_c, cl0, ch0);
        }
        int32_t inc = nk_c;
        for (int off = 1; off < 32; off <<= 1) {
            int32_t v = __shfl_up_sync(0xFFFFFFFFu, inc, off);
            if (lane >= off) inc += v;
        }
        int32_t pos = base + (inc - nk_c);
        base += __shfl_sync(0xFFFFFFFFu, inc, 31);
        if (nk_c > 0) {
            int32_t ic1 = (int32_t)c1, ic2 = (int32_t)c2;
            for (int64_t c0 = cl0; c0 <= ch0; c0 += st) {
                c0_out[pos] = (int32_t)c0;
                c1_out[pos] = ic1;
                c2_out[pos] = ic2;
                par_out[pos] = u_par;
                pos++;
            }
        }
    }
}

/* Single-block fused sort + dedup + optional I5 tile-face filter + lam eval for total <= 4096 (<= 63 key bits). */
template <int BLOCK_THREADS, int ITEMS>
__global__ void k_ch_sort_dedup_eval_1blk(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                                          const int32_t *__restrict__ in_c0, const int32_t *__restrict__ in_c1,
                                          const int32_t *__restrict__ in_c2, const uint32_t *__restrict__ in_par,
                                          int32_t total, int64_t i0,
                                          int64_t lo0, int64_t lo1, int64_t lo2,
                                          int sh0, int sh1, int end_bit, uint64_t sentinel,
                                          int32_t *__restrict__ out_c0, int32_t *__restrict__ out_c1,
                                          int32_t *__restrict__ out_c2, int64_t *__restrict__ out_par,
                                          double *__restrict__ out_l0, double *__restrict__ out_l1,
                                          double *__restrict__ out_l2, int32_t *__restrict__ d_num_out) {
    typedef cub::BlockRadixSort<uint64_t, BLOCK_THREADS, ITEMS, int32_t> BlockSort;
    typedef cub::BlockScan<int32_t, BLOCK_THREADS> BlockScan;
    __shared__ union {
        typename BlockSort::TempStorage sort;
        typename BlockScan::TempStorage scan;
    } temp;
    __shared__ uint64_t sh_last_key[BLOCK_THREADS];

    const int tid = (int)threadIdx.x;
    uint64_t keys[ITEMS];
    int32_t vals[ITEMS];
    #pragma unroll
    for (int k = 0; k < ITEMS; k++) {
        int32_t idx = tid * ITEMS + k;
        if (idx < total) {
            uint64_t u0 = (uint64_t)((int64_t)in_c0[idx] - lo0);
            uint64_t u1 = (uint64_t)((int64_t)in_c1[idx] - lo1);
            uint64_t u2 = (uint64_t)((int64_t)in_c2[idx] - lo2);
            keys[k] = (u0 << sh0) | (u1 << sh1) | u2;
            vals[k] = idx;
        } else {
            keys[k] = sentinel;
            vals[k] = -1;
        }
    }
    BlockSort(temp.sort).Sort(keys, vals, 0, end_bit);
    __syncthreads();
    sh_last_key[tid] = keys[ITEMS - 1];
    __syncthreads();

    uint8_t keep[ITEMS];
    int32_t my_cnt = 0;
    const int do_tf = ctx->clip_tile_faces;
    #pragma unroll
    for (int k = 0; k < ITEMS; k++) {
        int32_t p = tid * ITEMS + k;
        uint8_t kp = 0u;
        if (p < total) {
            uint64_t prev_k = (k > 0) ? keys[k - 1] : ((tid > 0) ? sh_last_key[tid - 1] : 0ULL);
            if (p == 0 || keys[k] != prev_k) {
                kp = 1u;
                if (do_tf) {
                    int32_t a = vals[k];
                    int64_t N0 = (int64_t)in_c0[a] + ctx->r_tf.nt[0];
                    int64_t N1 = (int64_t)in_c1[a] + ctx->r_tf.nt[1];
                    int64_t N2 = (int64_t)in_c2[a] + ctx->r_tf.nt[2];
                    if (!dev_region_contains(&ctx->b, &ctx->r_tf, N0, N1, N2)) kp = 0u;
                }
            }
        }
        keep[k] = kp;
        my_cnt += (int32_t)kp;
    }
    __syncthreads();

    int32_t base = 0, tot_kept = 0;
    BlockScan(temp.scan).ExclusiveSum(my_cnt, base, tot_kept);
    if (tid == 0) *d_num_out = tot_kept;

    int32_t w = base;
    #pragma unroll
    for (int k = 0; k < ITEMS; k++) {
        if (!keep[k]) continue;
        int32_t a = vals[k];
        int32_t v0 = in_c0[a], v1 = in_c1[a], v2 = in_c2[a];
        out_c0[w] = v0;
        out_c1[w] = v1;
        out_c2[w] = v2;
        out_par[w] = i0 + (int64_t)in_par[a];
        double l0, l1, l2;
        dev_eval_lam(&ctx->b, v0, v1, v2, l0, l1, l2);
        out_l0[w] = l0;
        out_l1[w] = l1;
        out_l2[w] = l2;
        w++;
    }
}

__global__ void k_ch_build_sort_keys_dyn(const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                         const int32_t *__restrict__ c2, int32_t n,
                                         int64_t lo0, int64_t lo1, int64_t lo2, int sh0, int sh1,
                                         uint64_t *__restrict__ keys, int32_t *__restrict__ idx) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    uint64_t u0 = (uint64_t)((int64_t)c0[i] - lo0);
    uint64_t u1 = (uint64_t)((int64_t)c1[i] - lo1);
    uint64_t u2 = (uint64_t)((int64_t)c2[i] - lo2);
    keys[i] = (u0 << sh0) | (u1 << sh1) | u2;
    idx[i] = i;
}

__global__ void k_ch_minmax3(const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                             const int32_t *__restrict__ c2, int32_t n, int32_t *__restrict__ mm6) {
    int32_t lo0 = INT32_MAX, hi0 = INT32_MIN;
    int32_t lo1 = INT32_MAX, hi1 = INT32_MIN;
    int32_t lo2 = INT32_MAX, hi2 = INT32_MIN;
    const int32_t stride = (int32_t)gridDim.x * (int32_t)blockDim.x;
    for (int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x; i < n; i += stride) {
        int32_t v0 = __ldg(c0 + i), v1 = __ldg(c1 + i), v2 = __ldg(c2 + i);
        if (v0 < lo0) lo0 = v0; if (v0 > hi0) hi0 = v0;
        if (v1 < lo1) lo1 = v1; if (v1 > hi1) hi1 = v1;
        if (v2 < lo2) lo2 = v2; if (v2 > hi2) hi2 = v2;
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        int32_t t;
        t = __shfl_down_sync(0xFFFFFFFFu, lo0, off); if (t < lo0) lo0 = t;
        t = __shfl_down_sync(0xFFFFFFFFu, hi0, off); if (t > hi0) hi0 = t;
        t = __shfl_down_sync(0xFFFFFFFFu, lo1, off); if (t < lo1) lo1 = t;
        t = __shfl_down_sync(0xFFFFFFFFu, hi1, off); if (t > hi1) hi1 = t;
        t = __shfl_down_sync(0xFFFFFFFFu, lo2, off); if (t < lo2) lo2 = t;
        t = __shfl_down_sync(0xFFFFFFFFu, hi2, off); if (t > hi2) hi2 = t;
    }
    if ((threadIdx.x & 31) == 0 && lo0 <= hi0) {
        atomicMin(&mm6[0], lo0); atomicMax(&mm6[1], hi0);
        atomicMin(&mm6[2], lo1); atomicMax(&mm6[3], hi1);
        atomicMin(&mm6[4], lo2); atomicMax(&mm6[5], hi2);
    }
}

static void cg_h2d_fast(void *dst_dev, const void *src_host, size_t bytes, cudaStream_t stream, int use_pin) {
    if (use_pin && bytes >= (1ULL << 20)) {
        size_t half = (bytes < (32ULL << 20)) ? bytes : (16ULL << 20);
        size_t need = (bytes <= half) ? half : (2u * half);
        uint8_t *pin = (uint8_t *)vn_gpu_staging_get(need);
        if (pin) {
            if (bytes <= half) {
                memcpy(pin, src_host, bytes);
                cudaMemcpyAsync(dst_dev, pin, bytes, cudaMemcpyHostToDevice, stream);
                cudaStreamSynchronize(stream);
                return;
            }
            cudaEvent_t ev[2];
            cudaEventCreateWithFlags(&ev[0], cudaEventDisableTiming);
            cudaEventCreateWithFlags(&ev[1], cudaEventDisableTiming);
            int busy[2] = {0, 0}, cur = 0;
            for (size_t off = 0; off < bytes; off += half) {
                size_t nb = (off + half <= bytes) ? half : (bytes - off);
                if (busy[cur]) cudaEventSynchronize(ev[cur]);
                uint8_t *buf = pin + (size_t)cur * half;
                memcpy(buf, (const uint8_t *)src_host + off, nb);
                cudaMemcpyAsync((uint8_t *)dst_dev + off, buf, nb, cudaMemcpyHostToDevice, stream);
                cudaEventRecord(ev[cur], stream);
                busy[cur] = 1;
                cur ^= 1;
            }
            if (busy[0]) cudaEventSynchronize(ev[0]);
            if (busy[1]) cudaEventSynchronize(ev[1]);
            cudaEventDestroy(ev[0]);
            cudaEventDestroy(ev[1]);
            return;
        }
    }
    cudaMemcpyAsync(dst_dev, src_host, bytes, cudaMemcpyHostToDevice, stream);
}

static void cg_d2h_fast(void *dst_host, const void *src_dev, size_t bytes, cudaStream_t stream, int use_pin) {
    if (use_pin && bytes >= (1ULL << 20)) {
        size_t half = (bytes < (32ULL << 20)) ? bytes : (16ULL << 20);
        size_t need = (bytes <= half) ? half : (2u * half);
        uint8_t *pin = (uint8_t *)vn_gpu_staging_get(need);
        if (pin) {
            if (bytes <= half) {
                cudaMemcpyAsync(pin, src_dev, bytes, cudaMemcpyDeviceToHost, stream);
                cudaStreamSynchronize(stream);
                memcpy(dst_host, pin, bytes);
                return;
            }
            cudaEvent_t ev[2];
            cudaEventCreateWithFlags(&ev[0], cudaEventDisableTiming);
            cudaEventCreateWithFlags(&ev[1], cudaEventDisableTiming);
            size_t prev_off = 0, prev_nb = 0;
            int prev_slot = -1, cur = 0;
            for (size_t off = 0; off < bytes; off += half) {
                size_t nb = (off + half <= bytes) ? half : (bytes - off);
                uint8_t *buf = pin + (size_t)cur * half;
                cudaMemcpyAsync(buf, (const uint8_t *)src_dev + off, nb, cudaMemcpyDeviceToHost, stream);
                cudaEventRecord(ev[cur], stream);
                if (prev_slot >= 0) {
                    cudaEventSynchronize(ev[prev_slot]);
                    memcpy((uint8_t *)dst_host + prev_off, pin + (size_t)prev_slot * half, prev_nb);
                }
                prev_slot = cur; prev_off = off; prev_nb = nb;
                cur ^= 1;
            }
            if (prev_slot >= 0) {
                cudaEventSynchronize(ev[prev_slot]);
                memcpy((uint8_t *)dst_host + prev_off, pin + (size_t)prev_slot * half, prev_nb);
            }
            cudaEventDestroy(ev[0]);
            cudaEventDestroy(ev[1]);
            return;
        }
    }
    cudaMemcpyAsync(dst_host, src_dev, bytes, cudaMemcpyDeviceToHost, stream);
    cudaStreamSynchronize(stream);
}

__global__ void k_ch_build_keys_96_lo(const int32_t *__restrict__ c1, const int32_t *__restrict__ c2, int32_t n,
                                      uint64_t *__restrict__ keys_lo, int32_t *__restrict__ idx) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    uint32_t u1 = (uint32_t)c1[i] ^ 0x80000000u;
    uint32_t u2 = (uint32_t)c2[i] ^ 0x80000000u;
    keys_lo[i] = ((uint64_t)u1 << 32) | (uint64_t)u2;
    idx[i] = i;
}

__global__ void k_ch_build_keys_96_hi(const int32_t *__restrict__ c0, const int32_t *__restrict__ perm1,
                                      int32_t n, uint32_t *__restrict__ keys_hi) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= n) return;
    keys_hi[j] = (uint32_t)c0[perm1[j]] ^ 0x80000000u;
}

__global__ void k_ch_dedup_flags(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                                 const uint64_t *__restrict__ sorted_keys,
                                 const int32_t *__restrict__ sorted_idx,
                                 const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                 const int32_t *__restrict__ c2, int32_t n, uint8_t *__restrict__ keep) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= n) return;
    uint8_t kp = (j == 0 || sorted_keys[j] != sorted_keys[j - 1]) ? 1u : 0u;
    if (kp && ctx->clip_tile_faces) {
        int32_t a = sorted_idx[j];
        int64_t N0 = (int64_t)c0[a] + ctx->r_tf.nt[0];
        int64_t N1 = (int64_t)c1[a] + ctx->r_tf.nt[1];
        int64_t N2 = (int64_t)c2[a] + ctx->r_tf.nt[2];
        if (!dev_region_contains(&ctx->b, &ctx->r_tf, N0, N1, N2)) kp = 0u;
    }
    keep[j] = kp;
}

__global__ void k_ch_dedup_flags_3d(const vn_gpu_ch_ctx_t *__restrict__ ctx,
                                    const int32_t *__restrict__ sorted_idx,
                                    const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                    const int32_t *__restrict__ c2, int32_t n, uint8_t *__restrict__ keep) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= n) return;
    int32_t a = sorted_idx[j];
    int32_t v0 = c0[a], v1 = c1[a], v2 = c2[a];
    uint8_t kp = 1u;
    if (j > 0) {
        int32_t b = sorted_idx[j - 1];
        if (v0 == c0[b] && v1 == c1[b] && v2 == c2[b]) kp = 0u;
    }
    if (kp && ctx->clip_tile_faces) {
        int64_t N0 = (int64_t)v0 + ctx->r_tf.nt[0];
        int64_t N1 = (int64_t)v1 + ctx->r_tf.nt[1];
        int64_t N2 = (int64_t)v2 + ctx->r_tf.nt[2];
        if (!dev_region_contains(&ctx->b, &ctx->r_tf, N0, N1, N2)) kp = 0u;
    }
    keep[j] = kp;
}

__global__ void k_ch_gather_eval(const vn_bank_tile *__restrict__ cb,
                                 const int32_t *__restrict__ in_c0, const int32_t *__restrict__ in_c1,
                                 const int32_t *__restrict__ in_c2, const uint32_t *__restrict__ in_par,
                                 const int32_t *__restrict__ uniq_idx, int32_t m, int64_t i0,
                                 int32_t *__restrict__ out_c0, int32_t *__restrict__ out_c1,
                                 int32_t *__restrict__ out_c2, int64_t *__restrict__ out_par,
                                 double *__restrict__ out_l0, double *__restrict__ out_l1, double *__restrict__ out_l2) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= m) return;
    int32_t a = uniq_idx[j];
    int32_t v0 = in_c0[a], v1 = in_c1[a], v2 = in_c2[a];
    out_c0[j] = v0; out_c1[j] = v1; out_c2[j] = v2;
    out_par[j] = i0 + (int64_t)in_par[a];
    double l0, l1, l2;
    dev_eval_lam(cb, v0, v1, v2, l0, l1, l2);
    out_l0[j] = l0;
    out_l1[j] = l1;
    out_l2[j] = l2;
}

/* Single-pass warp-ballot threshold compaction (zero intermediate flag array; reads d_stat once!). */
__global__ void k_ch_compact_pass(const float *__restrict__ stat, int32_t m, float thr_guard,
                                  int32_t *__restrict__ d_npass, int32_t *__restrict__ idx_out) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    bool pass = (j < m) && (__ldg(stat + j) >= thr_guard);
    unsigned mask = __ballot_sync(__activemask(), pass);
    if (!mask) return;
    int lane = (int)(threadIdx.x & 31);
    int leader = __ffs(mask) - 1;
    int base = 0;
    if (lane == leader) base = atomicAdd(d_npass, __popc(mask));
    base = __shfl_sync(__activemask(), base, leader);
    if (pass) {
        int pos = base + __popc(mask & ((1u << lane) - 1u));
        idx_out[pos] = j;
    }
}

__global__ void k_ch_pack_survivors(const int32_t *__restrict__ c0, const int32_t *__restrict__ c1,
                                    const int32_t *__restrict__ c2, const int64_t *__restrict__ par,
                                    const double *__restrict__ l0, const double *__restrict__ l1,
                                    const double *__restrict__ l2, const float *__restrict__ stat,
                                    const int32_t *__restrict__ pass_idx, int32_t npass,
                                    double *__restrict__ out_l0, double *__restrict__ out_l1,
                                    double *__restrict__ out_l2, int64_t *__restrict__ out_par,
                                    int32_t *__restrict__ out_c0, int32_t *__restrict__ out_c1,
                                    int32_t *__restrict__ out_c2, float *__restrict__ out_stat) {
    int32_t w = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (w >= npass) return;
    int32_t j = pass_idx[w];
    out_l0[w] = l0[j];
    out_l1[w] = l1[j];
    out_l2[w] = l2[j];
    out_par[w] = par[j];
    out_c0[w] = c0[j];
    out_c1[w] = c1[j];
    out_c2[w] = c2[j];
    out_stat[w] = stat[j];
}

/* Host enclosure setup helpers (mirrors src/bank/children.c). */
static double ch_det3(const double M[3][3], int n) {
    if (n == 1) return M[0][0];
    if (n == 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0];
    return M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) +
           M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
}

static int ch_inv_sym(const double M[3][3], int n, double Mi[3][3]) {
    memset(Mi, 0, 9 * sizeof(double));
    double d = ch_det3(M, n);
    if (!(d > 0)) return 0;
    if (n == 1) {
        Mi[0][0] = 1.0 / M[0][0];
    } else if (n == 2) {
        Mi[0][0] = M[1][1] / d; Mi[1][1] = M[0][0] / d; Mi[0][1] = Mi[1][0] = -M[0][1] / d;
    } else {
        Mi[0][0] = (M[1][1] * M[2][2] - M[1][2] * M[2][1]) / d;
        Mi[0][1] = (M[0][2] * M[2][1] - M[0][1] * M[2][2]) / d;
        Mi[0][2] = (M[0][1] * M[1][2] - M[0][2] * M[1][1]) / d;
        Mi[1][1] = (M[0][0] * M[2][2] - M[0][2] * M[2][0]) / d;
        Mi[1][2] = (M[0][2] * M[1][0] - M[0][0] * M[1][2]) / d;
        Mi[2][2] = (M[0][0] * M[1][1] - M[0][1] * M[1][0]) / d;
        Mi[1][0] = Mi[0][1]; Mi[2][0] = Mi[0][2]; Mi[2][1] = Mi[1][2];
    }
    return 1;
}

static int ch_bits_for_span(int64_t span) {
    if (span <= 1) return 0;
    uint64_t u = (uint64_t)(span - 1);
    int b = 0;
    while (u > 0) { b++; u >>= 1; }
    return b;
}

static vn_status ch_ctx_make(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                             const vn_box *box, const vn_tile_geom *tile, int clip_tile_faces,
                             vn_gpu_ch_ctx_t *x, vn__exact_geom *eg_out, int *has_eg_out,
                             double *pat_out, int32_t *pat_k_out) {
    memset(x, 0, sizeof *x);
    *has_eg_out = 0;
    *pat_k_out = 0;
    x->b = *cb;
    x->encl = cs->bank.enclosure;
    int nd = 0;
    while (nd < 3 && cb->gen[nd][nd] != 0.0) nd++;
    x->nd = nd;
    if (nd < 1 || nd != vn__bank_ndim(cb)) return VN_EINVAL;

    double gi[3][3];
    memset(gi, 0, sizeof gi);
    if (nd == 1) gi[0][0] = 1.0 / cb->gen[0][0];
    else vn__inv_upper(cb->gen, nd, gi);

    if (x->encl == VN_ENCL_MINKOWSKI_ELLIPSOID) {
        const vn_bank_spec *bs = &ps->bank;
        vn_bank_kind lk = (bs->kind == VN_BANK_CHILDREN) ? bs->lattice : bs->kind;
        if (lk != VN_BANK_A3STAR && lk != VN_BANK_A2STAR) return VN_EINVAL;
        if (!(bs->mu > 0)) return VN_EINVAL;
        double mu = bs->mu;
        if (bs->kind == VN_BANK_CHILDREN && bs->enclosure == VN_ENCL_PATTERN) {
            if (!(bs->pattern_tmax > 0)) return VN_EINVAL;
            mu = bs->mu * bs->pattern_tmax;
        }
        int np_dim = (lk == VN_BANK_A3STAR) ? 3 : 2;
        if (np_dim < nd) return VN_EINVAL;
        double G[3][3], U[3][3], Ui[3][3], QA[3][3], T[3][3], Ac[3][3], Ec[3][3];
        vn_status s = vn__stage_metric(ps, bs->metric, 0.0, G);
        if (s != VN_OK) return s;
        if ((s = vn__chol_upper(G, np_dim, U)) != VN_OK) return s;
        vn__inv_upper(U, np_dim, Ui);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                QA[i][j] = mu * (Ui[i][0] * Ui[j][0] + Ui[i][1] * Ui[j][1] + Ui[i][2] * Ui[j][2]);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) T[i][j] = gi[i][0] * QA[0][j] + gi[i][1] * QA[1][j] + gi[i][2] * QA[2][j];
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) Ac[i][j] = T[i][0] * gi[j][0] + T[i][1] * gi[j][1] + T[i][2] * gi[j][2];
        double ci[3] = {0, 0, 0};
        if (cb->kind == VN_BANK_A3STAR) ci[0] = ci[1] = ci[2] = 1.25;
        else if (cb->kind == VN_BANK_A2STAR) { ci[0] = 4.0 / 3.0; ci[1] = 4.0 / 9.0; }
        else for (int d = 0; d < nd; d++) ci[d] = (double)nd / 4.0;
        double best = INFINITY, tb = 1.0;
        for (int k = 0; k <= 480; k++) {
            double t = pow(10.0, -5.0 + 10.0 * (double)k / 480.0);
            double M[3][3];
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) M[i][j] = (1.0 + 1.0 / t) * Ac[i][j] + (i == j ? (1.0 + t) * ci[i] : 0.0);
            double d = ch_det3(M, nd);
            if (d < best) { best = d; tb = t; }
        }
        memset(Ec, 0, sizeof Ec);
        for (int i = 0; i < nd; i++)
            for (int j = 0; j < nd; j++) Ec[i][j] = (1.0 + 1.0 / tb) * Ac[i][j] + (i == j ? (1.0 + tb) * ci[i] : 0.0);
        if (!ch_inv_sym(Ec, nd, x->Mi)) return VN_EINVAL;
        for (int d = 0; d < nd; d++) x->h[d] = sqrt(Ec[d][d]);
        int mf = (x->Mi[0][0] > 1e-12 && x->Mi[0][0] < 1e12 && x->h[0] < 1e5 && x->h[1] < 1e5 && x->h[2] < 1e5) ? 1 : 0;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                x->Mi_f[i][j] = (float)x->Mi[i][j];
                if (!isfinite(x->Mi_f[i][j]) || fabsf(x->Mi_f[i][j]) > 1e12f) mf = 0;
            }
        }
        x->invA_f = mf ? (float)(1.0 / x->Mi[0][0]) : 0.0f;
        if (!isfinite(x->invA_f)) mf = 0;
        x->mink_fast = mf;
    } else if (x->encl == VN_ENCL_RECT_WINDOW) {
        int expl = 0;
        for (int d = 0; d < 3; d++) expl |= (cs->bank.win_lo[d] != 0 || cs->bank.win_hi[d] != 0);
        for (int d = 0; d < 3; d++) {
            if (expl) { x->wlo[d] = cs->bank.win_lo[d]; x->whi[d] = cs->bank.win_hi[d]; }
            else {
                if (cs->bank.win[d] < 0) return VN_EINVAL;
                x->wlo[d] = -cs->bank.win[d]; x->whi[d] = cs->bank.win[d];
            }
            if (x->wlo[d] > x->whi[d]) return VN_EINVAL;
        }
    } else if (x->encl == VN_ENCL_EXACT_CELL) {
        vn_status s = vn__children_exact_geom(ps, cb, eg_out);
        if (s != VN_OK) return s;
        for (int d = 0; d < 3; d++) x->h[d] = eg_out->h[d];
        *has_eg_out = 1;
    } else if (x->encl == VN_ENCL_PATTERN) {
        const vn_bank_spec *bk = &cs->bank;
        if (cb->kind != VN_BANK_A3STAR || nd != 3 || !bk->pattern || bk->pattern_k < 1 ||
            bk->pattern_k > 4096 || bk->pattern_M < 1)
            return VN_EINVAL;
        for (int32_t j = 0; j < 3 * bk->pattern_k; j++) pat_out[j] = (double)bk->pattern_M * bk->pattern[j];
        x->pat_k = bk->pattern_k;
        *pat_k_out = bk->pattern_k;
    } else if (x->encl == VN_ENCL_PATH_TUBE) {
        return VN_ENOTIMPL;
    } else {
        return VN_EINVAL;
    }
    if (box && tile) {
        vn_status rs = vn__region_make(cb, box, tile, 0, &x->r);
        if (rs != VN_OK) return rs;
        if (x->r.cv) return VN_ENOTIMPL; /* the curved braking test is CPU-only (bank.c) */
        x->clip_region = 1;
        double ns[3] = {(double)x->r.nt[0] + cb->shift[0], (double)x->r.nt[1] + cb->shift[1],
                        (double)x->r.nt[2] + cb->shift[2]};
        double th0[3];
        for (int i = 0; i < 3; i++)
            th0[i] = x->r.O[i] + cb->gen[i][0] * ns[0] + cb->gen[i][1] * ns[1] + cb->gen[i][2] * ns[2];
        for (int hi_i = 0; hi_i < x->r.nhs; hi_i++) {
            const vn__hs *hs = &x->r.hs[hi_i];
            for (int d = 0; d < 3; d++)
                x->hs_a[hi_i][d] = hs->n[0] * cb->gen[0][d] + hs->n[1] * cb->gen[1][d] + hs->n[2] * cb->gen[2][d];
            x->hs_rhs[hi_i] = hs->b - (hs->n[0] * th0[0] + hs->n[1] * th0[1] + hs->n[2] * th0[2]);
        }
        if (clip_tile_faces) {
            if (vn__region_make(cb, box, tile, 1, &x->r_tf) == VN_OK) {
                x->clip_tile_faces = 1;
            } else {
                return VN_ENOTIMPL;
            }
        }
    }
    return VN_OK;
}

extern "C" vn_status vn_gpu_children_stage_prepare(const vn_stage_spec *cs, const vn_bank_tile *cb,
                                                   const vn_stage_spec *ps, const vn_survivors *P,
                                                   const vn_box *box, const vn_tile_geom *tile,
                                                   int clip_tile_faces, vn_gpu_children_stage_t *st_out) {
    if (!cs || !cb || !ps || !P || !st_out) return VN_EINVAL;
    memset(st_out, 0, sizeof *st_out);
    if (P->t.n < 0 || P->t.n > (int64_t)INT32_MAX) return VN_ENOTIMPL;
    if (P->t.n > 0 && (!P->t.lam[0] || !P->t.lam[1] || !P->t.lam[2])) return VN_EINVAL;
    if (!(cb->gen[0][0] > 0)) return VN_EINVAL;

    int64_t span0 = (int64_t)cb->hi[0] - (int64_t)cb->lo[0];
    int64_t span1 = (int64_t)cb->hi[1] - (int64_t)cb->lo[1];
    int64_t span2 = (int64_t)cb->hi[2] - (int64_t)cb->lo[2];
    if (span0 < 0 || span1 < 0 || span2 < 0) return VN_ENOTIMPL;

    vn_gpu_ch_ctx_t h_ctx;
    vn__exact_geom h_eg;
    vn_gpu_ex_fast_t h_egf;
    memset(&h_egf, 0, sizeof h_egf);
    int has_eg = 0;
    int32_t pat_k = 0;
    double *h_pat = (cs->bank.enclosure == VN_ENCL_PATTERN && cs->bank.pattern_k > 0 && cs->bank.pattern_k <= 4096)
                        ? (double *)malloc((size_t)(3 * cs->bank.pattern_k) * sizeof(double))
                        : NULL;
    if (cs->bank.enclosure == VN_ENCL_PATTERN && cs->bank.pattern_k > 0 && cs->bank.pattern_k <= 4096 && !h_pat)
        return VN_ENOMEM;
    vn_status vs = ch_ctx_make(cs, cb, ps, box, tile, clip_tile_faces, &h_ctx, &h_eg, &has_eg, h_pat, &pat_k);
    if (vs != VN_OK) { free(h_pat); return vs; }
    if (has_eg) {
        h_egf.ex_n = h_eg.ex_n;
        h_egf.ex_nz = h_eg.ex_nz;
        h_egf.ex_nhp = h_eg.ex_nhp;
        int ok = (h_eg.h[0] < 1e5 && h_eg.h[1] < 1e5 && h_eg.h[2] < 1e5) ? 1 : 0;
        for (int d = 0; d < 3; d++) h_egf.h[d] = (float)h_eg.h[d];
        float h1p = h_egf.h[1] + 2.0f, h2p = h_egf.h[2] + 2.0f;
        float eb_emax = 1e-4f * (h_egf.h[0] + 1.0f);
        for (int i = 0; i < h_eg.ex_n; i++) {
            h_egf.eb1[i] = (float)h_eg.eb1[i];
            h_egf.eb2[i] = (float)h_eg.eb2[i];
            h_egf.ew[i]  = (float)h_eg.ew[i];
            if (!isfinite(h_egf.eb1[i]) || !isfinite(h_egf.eb2[i]) || !isfinite(h_egf.ew[i]) ||
                fabsf(h_egf.eb1[i]) > 1e6f || fabsf(h_egf.eb2[i]) > 1e6f || fabsf(h_egf.ew[i]) > 1e6f) ok = 0;
            float e = 1e-4f * (fabsf(h_egf.eb1[i]) * h1p + fabsf(h_egf.eb2[i]) * h2p + fabsf(h_egf.ew[i]) + 1.0f);
            if (e > eb_emax) eb_emax = e;
        }
        h_egf.eb_err_max = eb_emax;
        for (int i = 0; i < h_eg.ex_nz; i++) {
            h_egf.ez1[i] = (float)h_eg.ez1[i];
            h_egf.ez2[i] = (float)h_eg.ez2[i];
            h_egf.ezh[i] = (float)h_eg.ezh[i];
            if (!isfinite(h_egf.ez1[i]) || !isfinite(h_egf.ez2[i]) || !isfinite(h_egf.ezh[i]) ||
                fabsf(h_egf.ez1[i]) > 1e6f || fabsf(h_egf.ez2[i]) > 1e6f || fabsf(h_egf.ezh[i]) > 1e6f) ok = 0;
            h_egf.ez_err[i] = 1e-4f * (fabsf(h_egf.ez1[i]) * h1p + fabsf(h_egf.ez2[i]) * h2p + fabsf(h_egf.ezh[i]) + 1.0f);
        }
        float hp_emax = 1e-4f * (h_egf.h[1] + 1.0f);
        for (int i = 0; i < h_eg.ex_nhp; i++) {
            double n1 = h_eg.hp1[i];
            if (n1 > 1e-12 || n1 < -1e-12) {
                h_egf.hp_type[i] = (n1 > 0.0) ? (int8_t)1 : (int8_t)-1;
                double a = h_eg.hpg[i] / n1, b = h_eg.hp2[i] / n1;
                h_egf.hp_a[i] = (float)a;
                h_egf.hp_b[i] = (float)b;
                if (!isfinite(h_egf.hp_a[i]) || !isfinite(h_egf.hp_b[i]) ||
                    fabsf(h_egf.hp_a[i]) > 1e6f || fabsf(h_egf.hp_b[i]) > 1e6f) ok = 0;
                float e = 1e-4f * (fabsf(h_egf.hp_a[i]) + fabsf(h_egf.hp_b[i]) * h2p + 1.0f);
                h_egf.hp_err[i] = e;
                if (e > hp_emax) hp_emax = e;
            } else {
                h_egf.hp_type[i] = 0;
                h_egf.hp_a[i] = (float)h_eg.hpg[i];
                h_egf.hp_b[i] = (float)h_eg.hp2[i];
                if (!isfinite(h_egf.hp_a[i]) || !isfinite(h_egf.hp_b[i]) ||
                    fabsf(h_egf.hp_a[i]) > 1e6f || fabsf(h_egf.hp_b[i]) > 1e6f) ok = 0;
                h_egf.hp_err[i] = 1e-4f * (fabsf(h_egf.hp_a[i]) + fabsf(h_egf.hp_b[i]) * h2p + 1.0f);
            }
        }
        h_egf.hp_err_max = hp_emax;
        h_egf.use_fast = ok;
    }

    st_out->np = P->t.n;
    st_out->m_max = cs->bank.m_max;
    for (int d = 0; d < 3; d++) {
        st_out->lo[d] = cb->lo[d];
        st_out->hi[d] = cb->hi[d];
    }
    st_out->bits[0] = ch_bits_for_span(span0);
    st_out->bits[1] = ch_bits_for_span(span1);
    st_out->bits[2] = ch_bits_for_span(span2);
    /* Pattern children are unclipped so they may extend outside [cb->lo, cb->hi): force batch-local mm6 bounds. */
    st_out->use_u64_key = (h_ctx.encl == VN_ENCL_PATTERN) ? 0
                          : ((st_out->bits[0] + st_out->bits[1] + st_out->bits[2] <= 64) ? 1 : 0);
    st_out->clip_tile_faces = h_ctx.clip_tile_faces;
    st_out->bank_fdd_zero = (cb->origin[2] == 0.0 && cb->gen[2][0] == 0.0 &&
                             cb->gen[2][1] == 0.0 && cb->gen[2][2] == 0.0) ? 1 : 0;
    st_out->bank_fd_const = (cb->gen[1][0] == 0.0 && cb->gen[1][1] == 0.0 && cb->gen[1][2] == 0.0) ? 1 : 0;
    st_out->bank_fd_val = st_out->bank_fd_const ? cb->origin[1] : 0.0;
    st_out->shift_id = cb->shift_id;

    if (P->t.n == 0) { free(h_pat); return VN_OK; }

    vs = vn_gpu_ensure_init();
    if (vs != VN_OK) { free(h_pat); return vs; }
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    /* Slot 8: stage-persistent ctx + optional exact_geom/egf/pattern + all parents' lam[0..2] + flags (uploaded ONCE!). */
    size_t np_s = (size_t)P->t.n;
    size_t eg_bytes  = has_eg ? sizeof(vn__exact_geom) : 0u;
    size_t egf_bytes = has_eg ? sizeof(vn_gpu_ex_fast_t) : 0u;
    size_t pat_bytes = (pat_k > 0) ? (size_t)(3 * pat_k) * sizeof(double) : 0u;
    size_t off_ctx = 0;
    size_t off_eg  = VN_ROUND_UP(off_ctx + sizeof(vn_gpu_ch_ctx_t), 64);
    size_t off_egf = VN_ROUND_UP(off_eg + eg_bytes, 64);
    size_t off_pat = VN_ROUND_UP(off_egf + egf_bytes, 64);
    size_t off_l0  = VN_ROUND_UP(off_pat + pat_bytes, 64);
    size_t off_l1  = VN_ROUND_UP(off_l0 + np_s * sizeof(double), 64);
    size_t off_l2  = VN_ROUND_UP(off_l1 + np_s * sizeof(double), 64);
    size_t off_flg = VN_ROUND_UP(off_l2 + np_s * sizeof(double), 64);
    size_t tot8    = off_flg + (P->flags ? np_s * sizeof(uint32_t) : 64u) + 64u;
    uint8_t *d_ws8 = NULL;
    vs = vn_gpu_scratch_get(8, tot8, (void **)&d_ws8);
    if (vs != VN_OK) { free(h_pat); return vs; }

    vn_gpu_ch_ctx_t  *d_ctx = (vn_gpu_ch_ctx_t *)(d_ws8 + off_ctx);
    vn__exact_geom   *d_eg  = has_eg ? (vn__exact_geom *)(d_ws8 + off_eg) : NULL;
    vn_gpu_ex_fast_t *d_egf = has_eg ? (vn_gpu_ex_fast_t *)(d_ws8 + off_egf) : NULL;
    double           *d_pat = (pat_k > 0) ? (double *)(d_ws8 + off_pat) : NULL;
    double   *d_pl0 = (double *)(d_ws8 + off_l0);
    double   *d_pl1 = (double *)(d_ws8 + off_l1);
    double   *d_pl2 = (double *)(d_ws8 + off_l2);
    uint32_t *d_pfl = P->flags ? (uint32_t *)(d_ws8 + off_flg) : NULL;
    h_ctx.d_eg = d_eg;
    h_ctx.d_egf = d_egf;
    h_ctx.d_pat = d_pat;

    const int use_pin_cg = (vn_gpu_vram_budget() >= (12ULL << 30)) ? 1 : 0;
    cudaMemcpyAsync(d_ctx, &h_ctx, sizeof h_ctx, cudaMemcpyHostToDevice, stream);
    if (d_eg)  cudaMemcpyAsync(d_eg, &h_eg, eg_bytes, cudaMemcpyHostToDevice, stream);
    if (d_egf) cudaMemcpyAsync(d_egf, &h_egf, egf_bytes, cudaMemcpyHostToDevice, stream);
    if (d_pat) cudaMemcpyAsync(d_pat, h_pat, pat_bytes, cudaMemcpyHostToDevice, stream);
    cg_h2d_fast(d_pl0, P->t.lam[0], np_s * sizeof(double), stream, use_pin_cg);
    cg_h2d_fast(d_pl1, P->t.lam[1], np_s * sizeof(double), stream, use_pin_cg);
    cg_h2d_fast(d_pl2, P->t.lam[2], np_s * sizeof(double), stream, use_pin_cg);
    if (d_pfl) cg_h2d_fast(d_pfl, P->flags, np_s * sizeof(uint32_t), stream, use_pin_cg);
    if (h_pat) {
        cudaStreamSynchronize(stream);
        free(h_pat);
    }

    st_out->d_ctx = (void *)d_ctx;
    st_out->d_pl0 = d_pl0;
    st_out->d_pl1 = d_pl1;
    st_out->d_pl2 = d_pl2;
    st_out->d_pfl = d_pfl;
    return (cudaGetLastError() == cudaSuccess) ? VN_OK : VN_EBACKEND;
}

extern "C" vn_status vn_gpu_children_box_dev(const vn_gpu_children_stage_t *stage, int64_t i0, int64_t i1,
                                             vn_gpu_dev_children_t *out, vn_counters *cnt) {
    if (!stage || !out || i0 < 0 || i1 < i0 || i1 > stage->np) return VN_EINVAL;
    memset(out, 0, sizeof *out);
    out->shift_id = stage->shift_id;
    out->all_fdd_zero = stage->bank_fdd_zero;
    out->all_fd_eq = stage->bank_fd_const;
    out->fd_const = stage->bank_fd_val;

    int64_t np64 = i1 - i0;
    if (np64 == 0) return VN_OK;
    if (np64 > (int64_t)INT32_MAX) return VN_ENOTIMPL;

    vn_status vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t np = (int32_t)np64;
    const vn_gpu_ch_ctx_t *d_ctx = (const vn_gpu_ch_ctx_t *)stage->d_ctx;
    const double *d_pl0 = stage->d_pl0 + i0;
    const double *d_pl1 = stage->d_pl1 + i0;
    const double *d_pl2 = stage->d_pl2 + i0;
    const uint32_t *d_pfl = stage->d_pfl ? (stage->d_pfl + i0) : NULL;

    /* Slot 0: per-parent nk[np] (int64) + off[np] (int64) + max_na (int32) + mm6[6] (int32) + CUB ExclusiveSum temp. */
    size_t scan_tb = 0;
    cub::DeviceScan::ExclusiveSum((void *)NULL, scan_tb, (int64_t *)NULL, (int64_t *)NULL, np, stream);
    size_t off_nk  = 0;
    size_t off_of  = VN_ROUND_UP(off_nk + (size_t)np * sizeof(int64_t), 64);
    size_t off_mx  = VN_ROUND_UP(off_of + (size_t)np * sizeof(int64_t), 64);
    size_t off_mm6 = VN_ROUND_UP(off_mx + 64u, 64);
    size_t off_stb = VN_ROUND_UP(off_mm6 + 64u, 64);
    uint8_t *d_ws0 = NULL;
    vs = vn_gpu_scratch_get(0, off_stb + scan_tb + 64u, (void **)&d_ws0);
    if (vs != VN_OK) return vs;

    int64_t *d_nk  = (int64_t *)(d_ws0 + off_nk);
    int64_t *d_off = (int64_t *)(d_ws0 + off_of);
    int32_t *d_mx  = (int32_t *)(d_ws0 + off_mx);
    int32_t *d_mm6 = (!stage->use_u64_key) ? (int32_t *)(d_ws0 + off_mm6) : NULL;
    cudaMemsetAsync(d_mx, 0, sizeof(int32_t), stream);
    int32_t h_mm6[6] = {INT32_MAX, INT32_MIN, INT32_MAX, INT32_MIN, INT32_MAX, INT32_MIN};
    if (d_mm6) {
        cudaMemcpyAsync(d_mm6, h_mm6, sizeof h_mm6, cudaMemcpyHostToDevice, stream);
    }

    const int blk = 256;
    const int use_warp = (np <= 2048 && (stage->m_max == 0 || stage->m_max >= 32)) ? 1 : 0;
    if (use_warp) {
        int grd_w = (int)(((int64_t)np * 32 + blk - 1) / blk);
        k_ch_count_warp<<<grd_w, blk, 0, stream>>>(d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, np, d_nk, d_mx, d_mm6);
    } else {
        int grd_p = (np + blk - 1) / blk;
        k_ch_count<<<grd_p, blk, 0, stream>>>(d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, np, d_nk, d_mx, d_mm6);
    }
    cub::DeviceScan::ExclusiveSum(d_ws0 + off_stb, scan_tb, d_nk, d_off, np, stream);

    int32_t h_mx = 0;
    int64_t h_last_off = 0, h_last_nk = 0;
    cudaMemcpyAsync(&h_mx, d_mx, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    cudaMemcpyAsync(&h_last_off, d_off + (np - 1), sizeof(int64_t), cudaMemcpyDeviceToHost, stream);
    cudaMemcpyAsync(&h_last_nk, d_nk + (np - 1), sizeof(int64_t), cudaMemcpyDeviceToHost, stream);
    if (d_mm6) cudaMemcpyAsync(h_mm6, d_mm6, sizeof h_mm6, cudaMemcpyDeviceToHost, stream);
    cudaError_t ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }

    out->max_unclipped = (int64_t)h_mx;
    if (stage->m_max > 0 && (int64_t)h_mx > stage->m_max) return VN_ECONFORM;

    int64_t total64 = h_last_off + h_last_nk;
    if (total64 > (int64_t)INT32_MAX) return VN_ENOTIMPL;
    int32_t total = (int32_t)total64;
    out->total_raw = total;
    if (total == 0) {
        vn_count(cnt, VN_U_CHILD, 0u);
        return VN_OK;
    }

    const int sum_bits = stage->bits[0] + stage->bits[1] + stage->bits[2];
    const int use_1blk = (total <= 4096 && stage->use_u64_key && sum_bits <= 63) ? 1 : 0;

    if (use_1blk) {
        /* Fast 1-block path: emit into slot 1 (16 B/child), fuse sort+dedup+I5+eval directly into slot 9! */
        size_t o_c0  = 0;
        size_t o_c1  = VN_ROUND_UP(o_c0 + (size_t)total * sizeof(int32_t), 64);
        size_t o_c2  = VN_ROUND_UP(o_c1 + (size_t)total * sizeof(int32_t), 64);
        size_t o_par = VN_ROUND_UP(o_c2 + (size_t)total * sizeof(int32_t), 64);
        size_t o_num = VN_ROUND_UP(o_par + (size_t)total * sizeof(uint32_t), 64);
        uint8_t *d_ws1 = NULL;
        vs = vn_gpu_scratch_get(1, o_num + 64u, (void **)&d_ws1);
        if (vs != VN_OK) return vs;

        int32_t  *d_c0  = (int32_t *)(d_ws1 + o_c0);
        int32_t  *d_c1  = (int32_t *)(d_ws1 + o_c1);
        int32_t  *d_c2  = (int32_t *)(d_ws1 + o_c2);
        uint32_t *d_par = (uint32_t *)(d_ws1 + o_par);
        int32_t  *d_num = (int32_t *)(d_ws1 + o_num);

        /* Allocate slot 9 for up to `total` unique children (<= 4096 * 52 B = 208 KiB). */
        size_t q_c0   = 0;
        size_t q_c1   = VN_ROUND_UP(q_c0 + (size_t)total * sizeof(int32_t), 64);
        size_t q_c2   = VN_ROUND_UP(q_c1 + (size_t)total * sizeof(int32_t), 64);
        size_t q_par  = VN_ROUND_UP(q_c2 + (size_t)total * sizeof(int32_t), 64);
        size_t q_l0   = VN_ROUND_UP(q_par + (size_t)total * sizeof(int64_t), 64);
        size_t q_l1   = VN_ROUND_UP(q_l0 + (size_t)total * sizeof(double), 64);
        size_t q_l2   = VN_ROUND_UP(q_l1 + (size_t)total * sizeof(double), 64);
        size_t q_stat = VN_ROUND_UP(q_l2 + (size_t)total * sizeof(double), 64);
        size_t tot9   = q_stat + (size_t)total * sizeof(float) + 64u;
        uint8_t *d_ws9 = NULL;
        vs = vn_gpu_scratch_get(9, tot9, (void **)&d_ws9);
        if (vs != VN_OK) return vs;

        out->d_c0   = (int32_t *)(d_ws9 + q_c0);
        out->d_c1   = (int32_t *)(d_ws9 + q_c1);
        out->d_c2   = (int32_t *)(d_ws9 + q_c2);
        out->d_par  = (int64_t *)(d_ws9 + q_par);
        out->d_l0   = (double *)(d_ws9 + q_l0);
        out->d_l1   = (double *)(d_ws9 + q_l1);
        out->d_l2   = (double *)(d_ws9 + q_l2);
        out->d_stat = (float *)(d_ws9 + q_stat);

        if (use_warp) {
            int grd_w = (int)(((int64_t)np * 32 + blk - 1) / blk);
            k_ch_emit_warp<<<grd_w, blk, 0, stream>>>(d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np,
                                                      d_c0, d_c1, d_c2, d_par);
        } else {
            int grd_p = (np + blk - 1) / blk;
            k_ch_emit<<<grd_p, blk, 0, stream>>>(d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np,
                                                 d_c0, d_c1, d_c2, d_par);
        }

        const int sh1 = stage->bits[2];
        const int sh0 = stage->bits[1] + stage->bits[2];
        const int sbits = (sum_bits > 0) ? sum_bits : 1;
        const uint64_t sentinel = 1ULL << sbits;
        const int end_bit = sbits + 1;
        if (total <= 1024) {
            k_ch_sort_dedup_eval_1blk<128, 8><<<1, 128, 0, stream>>>(
                d_ctx, d_c0, d_c1, d_c2, d_par, total, i0,
                stage->lo[0], stage->lo[1], stage->lo[2], sh0, sh1, end_bit, sentinel,
                out->d_c0, out->d_c1, out->d_c2, out->d_par, out->d_l0, out->d_l1, out->d_l2, d_num);
        } else {
            k_ch_sort_dedup_eval_1blk<256, 16><<<1, 256, 0, stream>>>(
                d_ctx, d_c0, d_c1, d_c2, d_par, total, i0,
                stage->lo[0], stage->lo[1], stage->lo[2], sh0, sh1, end_bit, sentinel,
                out->d_c0, out->d_c1, out->d_c2, out->d_par, out->d_l0, out->d_l1, out->d_l2, d_num);
        }
        int32_t m = 0;
        cudaMemcpyAsync(&m, d_num, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        ce = cudaStreamSynchronize(stream);
        if (ce != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
        out->m = m;
        vn_count(cnt, VN_U_CHILD, (uint64_t)total);
        return VN_OK;
    }

    /* Multi-block path: determine batch-local 64-bit packed-key feasibility from k_ch_count's mm6 (ZERO k_ch_minmax3!). */
    int use_u64_batch = stage->use_u64_key;
    int64_t blo0 = stage->lo[0], blo1 = stage->lo[1], blo2 = stage->lo[2];
    int bbits0 = stage->bits[0], bbits1 = stage->bits[1], bbits2 = stage->bits[2];
    if (!use_u64_batch && h_mm6[0] <= h_mm6[1] && h_mm6[2] <= h_mm6[3] && h_mm6[4] <= h_mm6[5]) {
        int b0 = ch_bits_for_span((int64_t)h_mm6[1] - (int64_t)h_mm6[0] + 1);
        int b1 = ch_bits_for_span((int64_t)h_mm6[3] - (int64_t)h_mm6[2] + 1);
        int b2 = ch_bits_for_span((int64_t)h_mm6[5] - (int64_t)h_mm6[4] + 1);
        if (b0 + b1 + b2 <= 64) {
            use_u64_batch = 1;
            blo0 = h_mm6[0]; blo1 = h_mm6[2]; blo2 = h_mm6[4];
            bbits0 = b0; bbits1 = b1; bbits2 = b2;
        }
    }

    if (use_u64_batch) {
        /* FAST PACKED PATH: fused sub-warp/warp direct (key, par) emit -> stable CUB RadixSort -> sequential
         * packed dedup -> DeviceSelect::Flagged on counting_iterator -> sequential coalesced unpack+eval!
         * When stage->locality_order == 1, packs (c1, c2, c0) so COH_SEGCOMB skips its second radix sort completely! */
        const int loc_ord = stage->locality_order ? 1 : 0;
        const int sh_mid = loc_ord ? bbits0 : bbits2;
        const int sh_hi  = loc_ord ? (bbits0 + bbits2) : (bbits1 + bbits2);
        const int eb_batch = (bbits0 + bbits1 + bbits2 > 0) ? (bbits0 + bbits1 + bbits2) : 1;
        const int b_mid = loc_ord ? bbits2 : bbits1;
        const int b_lo  = loc_ord ? bbits0 : bbits2;
        const uint64_t mask_mid = (b_mid >= 64) ? ~0ULL : ((1ULL << b_mid) - 1ULL);
        const uint64_t mask_lo  = (b_lo  >= 64) ? ~0ULL : ((1ULL << b_lo)  - 1ULL);

        size_t sort_tb = 0, sel_tb = 0;
        cub::DeviceRadixSort::SortPairs((void *)NULL, sort_tb, (uint64_t *)NULL, (uint64_t *)NULL,
                                        (uint32_t *)NULL, (uint32_t *)NULL, total, 0, eb_batch, stream);
        thrust::counting_iterator<int32_t> cnt_it(0);
        cub::DeviceSelect::Flagged((void *)NULL, sel_tb, cnt_it, (uint8_t *)NULL,
                                   (int32_t *)NULL, (int32_t *)NULL, total, stream);
        size_t cub_tb = (sort_tb > sel_tb) ? sort_tb : sel_tb;

        size_t o_k0   = 0;
        size_t o_k1   = VN_ROUND_UP(o_k0 + (size_t)total * sizeof(uint64_t), 64);
        size_t o_p0   = VN_ROUND_UP(o_k1 + (size_t)total * sizeof(uint64_t), 64);
        size_t o_p1   = VN_ROUND_UP(o_p0 + (size_t)total * sizeof(uint32_t), 64);
        size_t o_keep = VN_ROUND_UP(o_p1 + (size_t)total * sizeof(uint32_t), 64);
        size_t o_uniq = VN_ROUND_UP(o_keep + (size_t)total * sizeof(uint8_t), 64);
        size_t o_num  = VN_ROUND_UP(o_uniq + (size_t)total * sizeof(int32_t), 64);
        size_t o_tb   = VN_ROUND_UP(o_num + 64u, 64);
        uint8_t *d_ws1 = NULL;
        vs = vn_gpu_scratch_get(1, o_tb + cub_tb + 64u, (void **)&d_ws1);
        if (vs != VN_OK) return vs;

        uint64_t *d_k0   = (uint64_t *)(d_ws1 + o_k0);
        uint64_t *d_k1   = (uint64_t *)(d_ws1 + o_k1);
        uint32_t *d_p0   = (uint32_t *)(d_ws1 + o_p0);
        uint32_t *d_p1   = (uint32_t *)(d_ws1 + o_p1);
        uint8_t  *d_keep = (uint8_t *)(d_ws1 + o_keep);
        int32_t  *d_uniq = (int32_t *)(d_ws1 + o_uniq);
        int32_t  *d_num  = (int32_t *)(d_ws1 + o_num);
        void     *d_tb   = (void *)(d_ws1 + o_tb);

        const int64_t avg_ch = total64 / (np > 0 ? np : 1);
        if (loc_ord) {
            if (use_warp || avg_ch >= 128) {
                int grd_w = (int)(((int64_t)np * 32 + blk - 1) / blk);
                k_ch_emit_key_subwarp<32, 1><<<grd_w, blk, 0, stream>>>(
                    d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np, blo0, blo1, blo2, sh_hi, sh_mid, d_k0, d_p0);
            } else if (avg_ch >= 16) {
                int grd_s = (int)(((int64_t)np * 8 + blk - 1) / blk);
                k_ch_emit_key_subwarp<8, 1><<<grd_s, blk, 0, stream>>>(
                    d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np, blo0, blo1, blo2, sh_hi, sh_mid, d_k0, d_p0);
            } else {
                int grd_p = (np + blk - 1) / blk;
                k_ch_emit_key<1><<<grd_p, blk, 0, stream>>>(
                    d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np, blo0, blo1, blo2, sh_hi, sh_mid, d_k0, d_p0);
            }
        } else {
            if (use_warp || avg_ch >= 128) {
                int grd_w = (int)(((int64_t)np * 32 + blk - 1) / blk);
                k_ch_emit_key_subwarp<32, 0><<<grd_w, blk, 0, stream>>>(
                    d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np, blo0, blo1, blo2, sh_hi, sh_mid, d_k0, d_p0);
            } else if (avg_ch >= 16) {
                int grd_s = (int)(((int64_t)np * 8 + blk - 1) / blk);
                k_ch_emit_key_subwarp<8, 0><<<grd_s, blk, 0, stream>>>(
                    d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np, blo0, blo1, blo2, sh_hi, sh_mid, d_k0, d_p0);
            } else {
                int grd_p = (np + blk - 1) / blk;
                k_ch_emit_key<0><<<grd_p, blk, 0, stream>>>(
                    d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np, blo0, blo1, blo2, sh_hi, sh_mid, d_k0, d_p0);
            }
        }

        uint64_t *d_ks = d_k0;
        uint32_t *d_ps = d_p0;
        if (total > 1) {
            cub::DeviceRadixSort::SortPairs(d_tb, sort_tb, d_k0, d_k1, d_p0, d_p1, total, 0, eb_batch, stream);
            d_ks = d_k1;
            d_ps = d_p1;
        }
        int32_t grd_t = (total + blk - 1) / blk;
        if (loc_ord) {
            k_ch_dedup_flags_packed<1><<<grd_t, blk, 0, stream>>>(
                d_ctx, d_ks, total, blo0, blo1, blo2, sh_hi, sh_mid, mask_mid, mask_lo, d_keep);
        } else {
            k_ch_dedup_flags_packed<0><<<grd_t, blk, 0, stream>>>(
                d_ctx, d_ks, total, blo0, blo1, blo2, sh_hi, sh_mid, mask_mid, mask_lo, d_keep);
        }
        cub::DeviceSelect::Flagged(d_tb, sel_tb, cnt_it, d_keep, d_uniq, d_num, total, stream);

        int32_t m = 0;
        cudaMemcpyAsync(&m, d_num, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        ce = cudaStreamSynchronize(stream);
        if (ce != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
        out->m = m;
        out->locality_sorted = loc_ord;

        if (m > 0) {
            size_t q_c0   = 0;
            size_t q_c1   = VN_ROUND_UP(q_c0 + (size_t)m * sizeof(int32_t), 64);
            size_t q_c2   = VN_ROUND_UP(q_c1 + (size_t)m * sizeof(int32_t), 64);
            size_t q_par  = VN_ROUND_UP(q_c2 + (size_t)m * sizeof(int32_t), 64);
            size_t q_l0   = VN_ROUND_UP(q_par + (size_t)m * sizeof(int64_t), 64);
            size_t q_l1   = VN_ROUND_UP(q_l0 + (size_t)m * sizeof(double), 64);
            size_t q_l2   = VN_ROUND_UP(q_l1 + (size_t)m * sizeof(double), 64);
            size_t q_stat = VN_ROUND_UP(q_l2 + (size_t)m * sizeof(double), 64);
            size_t tot9   = q_stat + (size_t)m * sizeof(float) + 64u;
            uint8_t *d_ws9 = NULL;
            vs = vn_gpu_scratch_get(9, tot9, (void **)&d_ws9);
            if (vs != VN_OK) return vs;

            out->d_c0   = (int32_t *)(d_ws9 + q_c0);
            out->d_c1   = (int32_t *)(d_ws9 + q_c1);
            out->d_c2   = (int32_t *)(d_ws9 + q_c2);
            out->d_par  = (int64_t *)(d_ws9 + q_par);
            out->d_l0   = (double *)(d_ws9 + q_l0);
            out->d_l1   = (double *)(d_ws9 + q_l1);
            out->d_l2   = (double *)(d_ws9 + q_l2);
            out->d_stat = (float *)(d_ws9 + q_stat);

            int grd_m = (m + blk - 1) / blk;
            if (loc_ord) {
                k_ch_gather_eval_packed<1><<<grd_m, blk, 0, stream>>>(
                    &d_ctx->b, d_ks, d_ps, d_uniq, m, i0, blo0, blo1, blo2, sh_hi, sh_mid, mask_mid, mask_lo,
                    out->d_c0, out->d_c1, out->d_c2, out->d_par, out->d_l0, out->d_l1, out->d_l2);
            } else {
                k_ch_gather_eval_packed<0><<<grd_m, blk, 0, stream>>>(
                    &d_ctx->b, d_ks, d_ps, d_uniq, m, i0, blo0, blo1, blo2, sh_hi, sh_mid, mask_mid, mask_lo,
                    out->d_c0, out->d_c1, out->d_c2, out->d_par, out->d_l0, out->d_l1, out->d_l2);
            }
            if (cudaGetLastError() != cudaSuccess) return VN_EBACKEND;
        }
        vn_count(cnt, VN_U_CHILD, (uint64_t)total);
        return VN_OK;
    }

    /* Fallback 96-bit 2-pass path (only when batch span genuinely exceeds 64 bits). */
    size_t sort_tb = 0, sort32_tb = 0, sel_tb = 0;
    cub::DeviceRadixSort::SortPairs((void *)NULL, sort_tb, (uint64_t *)NULL, (uint64_t *)NULL,
                                    (int32_t *)NULL, (int32_t *)NULL, total, 0, 64, stream);
    cub::DeviceRadixSort::SortPairs((void *)NULL, sort32_tb, (uint32_t *)NULL, (uint32_t *)NULL,
                                    (int32_t *)NULL, (int32_t *)NULL, total, 0, 32, stream);
    if (sort32_tb > sort_tb) sort_tb = sort32_tb;
    cub::DeviceSelect::Flagged((void *)NULL, sel_tb, (int32_t *)NULL, (uint8_t *)NULL,
                               (int32_t *)NULL, (int32_t *)NULL, total, stream);
    size_t cub_tb = (sort_tb > sel_tb) ? sort_tb : sel_tb;

    size_t o_c0   = 0;
    size_t o_c1   = VN_ROUND_UP(o_c0 + (size_t)total * sizeof(int32_t), 64);
    size_t o_c2   = VN_ROUND_UP(o_c1 + (size_t)total * sizeof(int32_t), 64);
    size_t o_par  = VN_ROUND_UP(o_c2 + (size_t)total * sizeof(int32_t), 64);
    size_t o_k0   = VN_ROUND_UP(o_par + (size_t)total * sizeof(uint32_t), 64);
    size_t o_k1   = VN_ROUND_UP(o_k0 + (size_t)total * sizeof(uint64_t), 64);
    size_t o_v0   = VN_ROUND_UP(o_k1 + (size_t)total * sizeof(uint64_t), 64);
    size_t o_v1   = VN_ROUND_UP(o_v0 + (size_t)total * sizeof(int32_t), 64);
    size_t o_keep = VN_ROUND_UP(o_v1 + (size_t)total * sizeof(int32_t), 64);
    size_t o_uniq = VN_ROUND_UP(o_keep + (size_t)total * sizeof(uint8_t), 64);
    size_t o_num  = VN_ROUND_UP(o_uniq + (size_t)total * sizeof(int32_t), 64);
    size_t o_tb   = VN_ROUND_UP(o_num + 64u, 64);
    uint8_t *d_ws1 = NULL;
    vs = vn_gpu_scratch_get(1, o_tb + cub_tb + 64u, (void **)&d_ws1);
    if (vs != VN_OK) return vs;

    int32_t  *d_c0   = (int32_t *)(d_ws1 + o_c0);
    int32_t  *d_c1   = (int32_t *)(d_ws1 + o_c1);
    int32_t  *d_c2   = (int32_t *)(d_ws1 + o_c2);
    uint32_t *d_par  = (uint32_t *)(d_ws1 + o_par);
    uint64_t *d_k0   = (uint64_t *)(d_ws1 + o_k0);
    uint64_t *d_k1   = (uint64_t *)(d_ws1 + o_k1);
    int32_t  *d_v0   = (int32_t *)(d_ws1 + o_v0);
    int32_t  *d_v1   = (int32_t *)(d_ws1 + o_v1);
    uint8_t  *d_keep = (uint8_t *)(d_ws1 + o_keep);
    int32_t  *d_uniq = (int32_t *)(d_ws1 + o_uniq);
    int32_t  *d_num  = (int32_t *)(d_ws1 + o_num);
    void     *d_tb   = (void *)(d_ws1 + o_tb);

    if (use_warp) {
        int grd_w = (int)(((int64_t)np * 32 + blk - 1) / blk);
        k_ch_emit_warp<<<grd_w, blk, 0, stream>>>(d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np,
                                                  d_c0, d_c1, d_c2, d_par);
    } else {
        int grd_p = (np + blk - 1) / blk;
        k_ch_emit<<<grd_p, blk, 0, stream>>>(d_ctx, d_pl0, d_pl1, d_pl2, d_pfl, d_off, np,
                                             d_c0, d_c1, d_c2, d_par);
    }

    int32_t grd_t = (total + blk - 1) / blk;
    int32_t *d_vs = d_v0;
    k_ch_build_keys_96_lo<<<grd_t, blk, 0, stream>>>(d_c1, d_c2, total, d_k0, d_v0);
    if (total > 1) {
        cub::DeviceRadixSort::SortPairs(d_tb, sort_tb, d_k0, d_k1, d_v0, d_v1, total, 0, 64, stream);
        uint32_t *d_h0 = (uint32_t *)d_k0;
        uint32_t *d_h1 = (uint32_t *)d_k1;
        k_ch_build_keys_96_hi<<<grd_t, blk, 0, stream>>>(d_c0, d_v1, total, d_h0);
        cub::DeviceRadixSort::SortPairs(d_tb, sort_tb, d_h0, d_h1, d_v1, d_v0, total, 0, 32, stream);
        d_vs = d_v0;
    }
    k_ch_dedup_flags_3d<<<grd_t, blk, 0, stream>>>(d_ctx, d_vs, d_c0, d_c1, d_c2, total, d_keep);
    cub::DeviceSelect::Flagged(d_tb, sel_tb, d_vs, d_keep, d_uniq, d_num, total, stream);

    int32_t m = 0;
    cudaMemcpyAsync(&m, d_num, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    ce = cudaStreamSynchronize(stream);
    if (ce != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
    out->m = m;

    if (m > 0) {
        /* Allocate slot 9 for exact `m` unique children + d_stat (zero over-allocation!). */
        size_t q_c0   = 0;
        size_t q_c1   = VN_ROUND_UP(q_c0 + (size_t)m * sizeof(int32_t), 64);
        size_t q_c2   = VN_ROUND_UP(q_c1 + (size_t)m * sizeof(int32_t), 64);
        size_t q_par  = VN_ROUND_UP(q_c2 + (size_t)m * sizeof(int32_t), 64);
        size_t q_l0   = VN_ROUND_UP(q_par + (size_t)m * sizeof(int64_t), 64);
        size_t q_l1   = VN_ROUND_UP(q_l0 + (size_t)m * sizeof(double), 64);
        size_t q_l2   = VN_ROUND_UP(q_l1 + (size_t)m * sizeof(double), 64);
        size_t q_stat = VN_ROUND_UP(q_l2 + (size_t)m * sizeof(double), 64);
        size_t tot9   = q_stat + (size_t)m * sizeof(float) + 64u;
        uint8_t *d_ws9 = NULL;
        vs = vn_gpu_scratch_get(9, tot9, (void **)&d_ws9);
        if (vs != VN_OK) return vs;

        out->d_c0   = (int32_t *)(d_ws9 + q_c0);
        out->d_c1   = (int32_t *)(d_ws9 + q_c1);
        out->d_c2   = (int32_t *)(d_ws9 + q_c2);
        out->d_par  = (int64_t *)(d_ws9 + q_par);
        out->d_l0   = (double *)(d_ws9 + q_l0);
        out->d_l1   = (double *)(d_ws9 + q_l1);
        out->d_l2   = (double *)(d_ws9 + q_l2);
        out->d_stat = (float *)(d_ws9 + q_stat);

        int grd_m = (m + blk - 1) / blk;
        k_ch_gather_eval<<<grd_m, blk, 0, stream>>>(
            &d_ctx->b, d_c0, d_c1, d_c2, d_par, d_uniq, m, i0,
            out->d_c0, out->d_c1, out->d_c2, out->d_par, out->d_l0, out->d_l1, out->d_l2);
        if (cudaGetLastError() != cudaSuccess) return VN_EBACKEND;
    }

    vn_count(cnt, VN_U_CHILD, (uint64_t)total);
    return VN_OK;
}

extern "C" vn_status vn_gpu_children_compact_survivors_dev(const vn_gpu_dev_children_t *dc, float thresh_x,
                                                           vn_gpu_compact_surv_t *out, uint64_t *d2h_bytes_out) {
    if (!dc || !out) return VN_EINVAL;
    memset(out, 0, sizeof *out);
    if (d2h_bytes_out) *d2h_bytes_out = 0;
    if (dc->m <= 0) return VN_OK;

    vn_status vs = vn_gpu_ensure_init();
    if (vs != VN_OK) return vs;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t m = dc->m;
    const float thr_guard = thresh_x * (1.0f - VN_THRESH_GUARD);
    const int blk = 256;
    const int grd = (m + blk - 1) / blk;

    /* Slot 0: d_npass + compacted pass_idx[m] (single-pass warp-ballot, zero CUB temp when npass <= 1!). */
    size_t o_num = 0;
    size_t o_idx = 64u;
    uint8_t *d_ws0 = NULL;
    vs = vn_gpu_scratch_get(0, o_idx + (size_t)m * sizeof(int32_t) + 64u, (void **)&d_ws0);
    if (vs != VN_OK) return vs;

    int32_t *d_num = (int32_t *)(d_ws0 + o_num);
    int32_t *d_idx = (int32_t *)(d_ws0 + o_idx);
    cudaMemsetAsync(d_num, 0, sizeof(int32_t), stream);

    k_ch_compact_pass<<<grd, blk, 0, stream>>>(dc->d_stat, m, thr_guard, d_num, d_idx);

    int32_t npass = 0;
    cudaMemcpyAsync(&npass, d_num, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
    if (cudaStreamSynchronize(stream) != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
    if (npass <= 0) return VN_OK;

    /* Preserve exact ascending child index order when npass > 1 (tiny CUB sort on npass ints in slot 2). */
    int32_t *d_sorted_idx = d_idx;
    if (npass > 1) {
        size_t stb = 0;
        cub::DeviceRadixSort::SortKeys((void *)NULL, stb, (int32_t *)NULL, (int32_t *)NULL, npass, 0, 31, stream);
        size_t o_sidx = 0;
        size_t o_stb  = VN_ROUND_UP(o_sidx + (size_t)npass * sizeof(int32_t), 64);
        uint8_t *d_ws2 = NULL;
        if (vn_gpu_scratch_get(2, o_stb + stb + 64u, (void **)&d_ws2) == VN_OK) {
            int32_t *d_out_idx = (int32_t *)(d_ws2 + o_sidx);
            cub::DeviceRadixSort::SortKeys(d_ws2 + o_stb, stb, d_idx, d_out_idx, npass, 0, 31, stream);
            d_sorted_idx = d_out_idx;
        }
    }

    /* Contiguous layout: lam[0..2] (24 B), parent (8 B), c[0..2] (12 B), stat (4 B) = 48 B/surv in ONE DMA,
     * followed by host-filled c[3] (4 B) and shift_id (4 B). */
    size_t nn = (size_t)npass;
    size_t d2h_b = nn * 48u;
    size_t tot_b = nn * (VN_NDIM * 4u + VN_NPHYS * 8u + 8u + 4u + 4u);
    uint8_t *h_mem = (uint8_t *)malloc(tot_b);
    if (!h_mem) return VN_ENOMEM;

    uint8_t *d_pack = NULL;
    vs = vn_gpu_scratch_get(1, d2h_b + 64u, (void **)&d_pack);
    if (vs != VN_OK) { free(h_mem); return vs; }

    double  *dp_l0   = (double *)(d_pack + 0 * nn * 8u);
    double  *dp_l1   = (double *)(d_pack + 1 * nn * 8u);
    double  *dp_l2   = (double *)(d_pack + 2 * nn * 8u);
    int64_t *dp_par  = (int64_t *)(d_pack + 3 * nn * 8u);
    int32_t *dp_c0   = (int32_t *)(d_pack + 32u * nn + 0 * nn * 4u);
    int32_t *dp_c1   = (int32_t *)(d_pack + 32u * nn + 1 * nn * 4u);
    int32_t *dp_c2   = (int32_t *)(d_pack + 32u * nn + 2 * nn * 4u);
    float   *dp_stat = (float *)(d_pack + 32u * nn + 3 * nn * 4u);

    int grd_p = (npass + blk - 1) / blk;
    k_ch_pack_survivors<<<grd_p, blk, 0, stream>>>(
        dc->d_c0, dc->d_c1, dc->d_c2, dc->d_par, dc->d_l0, dc->d_l1, dc->d_l2, dc->d_stat,
        d_sorted_idx, npass, dp_l0, dp_l1, dp_l2, dp_par, dp_c0, dp_c1, dp_c2, dp_stat);
    cg_d2h_fast(h_mem, d_pack, d2h_b, stream, (vn_gpu_vram_budget() >= (12ULL << 30)) ? 1 : 0);
    if (cudaGetLastError() != cudaSuccess) {
        free(h_mem);
        return VN_EBACKEND;
    }

    out->n = (int64_t)npass;
    out->mem = h_mem;
    out->bytes = tot_b;
    out->lam[0]   = (double *)(void *)(h_mem + 0 * nn * 8u);
    out->lam[1]   = (double *)(void *)(h_mem + 1 * nn * 8u);
    out->lam[2]   = (double *)(void *)(h_mem + 2 * nn * 8u);
    out->parent   = (int64_t *)(void *)(h_mem + 3 * nn * 8u);
    out->c[0]     = (int32_t *)(void *)(h_mem + 32u * nn + 0 * nn * 4u);
    out->c[1]     = (int32_t *)(void *)(h_mem + 32u * nn + 1 * nn * 4u);
    out->c[2]     = (int32_t *)(void *)(h_mem + 32u * nn + 2 * nn * 4u);
    out->stat     = (float *)(void *)(h_mem + 32u * nn + 3 * nn * 4u);
    out->c[3]     = (int32_t *)(void *)(h_mem + 48u * nn);
    out->shift_id = (uint32_t *)(void *)(h_mem + 52u * nn);
    memset(out->c[3], 0, nn * sizeof(int32_t));
    for (size_t w = 0; w < nn; w++) out->shift_id[w] = dc->shift_id;
    if (d2h_bytes_out) *d2h_bytes_out = (uint64_t)d2h_b;
    return VN_OK;
}

extern "C" vn_status vn_gpu_children_box(const vn_stage_spec *cs, const vn_bank_tile *cb, const vn_stage_spec *ps,
                                         const vn_survivors *P, int64_t i0, int64_t i1, const vn_box *box,
                                         const vn_tile_geom *tile, vn_arena *arena, vn_templates *out,
                                         vn_counters *cnt, int64_t *max_children) {
    if (!cs || !cb || !ps || !P || !arena || !out) return VN_EINVAL;
    if (i0 < 0 || i1 < i0 || i1 > P->t.n) return VN_EINVAL;
    if (i1 > i0 && (!P->t.lam[0] || !P->t.lam[1] || !P->t.lam[2])) return VN_EINVAL;
    if (!(cb->gen[0][0] > 0)) return VN_EINVAL;

    double t0 = cg_now_ns();
    vn_gpu_children_stage_t stg;
    /* Upload only slice [i0, i1) by constructing a lightweight slice view of P. */
    vn_survivors P_sub = *P;
    int64_t np64 = i1 - i0;
    P_sub.t.n = np64;
    if (np64 > 0) {
        P_sub.t.lam[0] = P->t.lam[0] + i0;
        P_sub.t.lam[1] = P->t.lam[1] + i0;
        P_sub.t.lam[2] = P->t.lam[2] + i0;
        if (P->flags) P_sub.flags = P->flags + i0;
    }
    vn_status vs = vn_gpu_children_stage_prepare(cs, cb, ps, &P_sub, box, tile, 0, &stg);
    if (vs != VN_OK) return vs;

    if (np64 == 0) {
        if (max_children) *max_children = 0;
        vn_status as = vn_templates_alloc(arena, 0, out);
        if (as == VN_OK && cnt) cnt->ns[VN_P_CHILDREN] += cg_now_ns() - t0;
        return as;
    }

    vn_gpu_dev_children_t dc;
    vs = vn_gpu_children_box_dev(&stg, 0, np64, &dc, cnt);
    if (vs != VN_OK) {
        if (max_children && vs == VN_ECONFORM) *max_children = dc.max_unclipped;
        return vs;
    }
    if (max_children) *max_children = dc.max_unclipped;

    vs = vn_templates_alloc(arena, dc.m, out);
    if (vs != VN_OK) return vs;
    out->n = dc.m;

    if (dc.m > 0) {
        cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
        size_t ms = (size_t)dc.m;
        cudaMemcpyAsync(out->c[0], dc.d_c0, ms * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(out->c[1], dc.d_c1, ms * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(out->c[2], dc.d_c2, ms * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(out->parent, dc.d_par, ms * sizeof(int64_t), cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(out->lam[0], dc.d_l0, ms * sizeof(double), cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(out->lam[1], dc.d_l1, ms * sizeof(double), cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(out->lam[2], dc.d_l2, ms * sizeof(double), cudaMemcpyDeviceToHost, stream);
        memset(out->c[3], 0, ms * sizeof(int32_t));
        for (int32_t j = 0; j < dc.m; j++) out->shift_id[j] = cb->shift_id;
        if (cudaStreamSynchronize(stream) != cudaSuccess) { cudaGetLastError(); return VN_EBACKEND; }
        /* Adjust parent offset from slice-local [0..np) back to caller's [i0..i1). */
        if (i0 != 0) {
            for (int32_t j = 0; j < dc.m; j++) out->parent[j] += i0;
        }
    }

    if (cnt) cnt->ns[VN_P_CHILDREN] += cg_now_ns() - t0;
    return VN_OK;
}
