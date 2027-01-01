/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_incoh_direct.cu -- CUDA implementation of INCOH_DIRECT:
 *   - Full-bank sliding sums (`cuda_slide4`):
 *       * integer unit-stride 4-classes/thread (`k_incoh_slide4`, 417 Gterms/s pattern)
 *       * general integer-stride & fractional-stride coalesced sliding sums (`k_incoh_slide_frac4`,
 *         handling non-integer f-step like 1.08 bins at b1e20/b1e22 at full coalesced bandwidth!)
 *       * fused threshold + warp-aggregated compaction (`__ballot_sync` + single warp `atomicAdd`)
 *   - Stage >= 1 child lists (`cuda_child_sorted`):
 *       * GPU CUB radix sort (`cub::DeviceRadixSort::SortPairs`) by `(fd, f_bin)` to eliminate
 *         the 19x uncoalesced random-gather cliff;
 *       * 2D segment-chunked coalesced gather kernel saturating all 30 SMs.
 */
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <cub/cub.cuh>

#include <float.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"

/* Switch: VERNIER_GPU_DEINT_GUARD=legacy -> the older de-interleave VRAM guard (read once). */
static int id_deint_guard_legacy(void) {
    static int v = -1;
    if (v < 0) {
        const char *e = getenv("VERNIER_GPU_DEINT_GUARD");
        v = (e && strcmp(e, "legacy") == 0) ? 1 : 0;
    }
    return v;
}
extern "C" {
#include "../bank/bank_internal.h"
}

/* ---- compact metadata structs ----------------------------------------------------------------------------------- */
typedef struct {
    double t_mid;
    double u_s;
    double col_fd_u;
    int64_t k0;
    int32_t s;
    float t_mid_f;
    float u_s_f;
    float col_fd_u_f;
} vn_id_act_seg_t;

typedef struct {
    int32_t n_col;
    int32_t uniform_1d;
    int32_t has_col_shift;
    double fd0;
    double inv_dfd;
    double col_dfd;
    double inv_scale_fd;
    double inv_scale_fdd;
    const double *col_fd;
    const double *col_fdd;
} vn_id_col_lk_t;

typedef struct {
    int32_t c1, c2, c3;
    int32_t c0_lo, c0_step;
    int32_t nk_col;
    double f0, fd, fdd;
} vn_id_cls_desc_t;

typedef struct {
    int32_t cls_idx;
    int32_t k;
    float stat;
} vn_id_surv_gpu_t;

/* ---- device helpers --------------------------------------------------------------------------------------------- */
__device__ __forceinline__ int32_t id_col_find(const vn_id_col_lk_t *lk, double fd_loc, double fdd) {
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

__device__ __forceinline__ int32_t id_col_find_seg(const vn_id_col_lk_t *lk, double col_fd_u,
                                                   double fd_loc, double fdd) {
    if (lk->n_col <= 1 || !lk->col_fd) return 0;
    if (!lk->has_col_shift) return id_col_find(lk, fd_loc, fdd);
    if (lk->uniform_1d) {
        int32_t ci = (int32_t)floor((fd_loc - lk->fd0) * lk->inv_dfd - col_fd_u + 0.5);
        if (ci < 0) ci = 0;
        if (ci >= lk->n_col) ci = lk->n_col - 1;
        return ci;
    }
    return id_col_find(lk, fd_loc - col_fd_u * lk->col_dfd, fdd);
}

__device__ __forceinline__ void id_emit_warp(bool pass, int32_t cls_idx, int32_t k, float val,
                                             int32_t *d_nsurv, vn_id_surv_gpu_t *d_surv, int32_t max_surv) {
    unsigned mask = __ballot_sync(__activemask(), pass);
    if (!mask) return;
    int lane = threadIdx.x & 31;
    int leader = __ffs(mask) - 1;
    int base = 0;
    if (lane == leader) base = atomicAdd(d_nsurv, __popc(mask));
    base = __shfl_sync(__activemask(), base, leader);
    if (pass) {
        int pos = base + __popc(mask & ((1u << lane) - 1u));
        if (pos < max_surv) {
            d_surv[pos].cls_idx = cls_idx;
            d_surv[pos].k = k;
            d_surv[pos].stat = val;
        }
    }
}

/* ---- kernel 1a: prep per-(cls, seg) integer offsets + safe [klo, khi) bounds on GPU ----------------------------- */
__global__ void k_incoh_prep_int(const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls,
                                 const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                 vn_id_col_lk_t lk, size_t seg_stride, size_t sp_stride,
                                 int64_t row_len, int32_t pad_bins, double inv_df, int32_t q0_stride,
                                 int64_t *__restrict__ row_base_out, int64_t *__restrict__ boff_out,
                                 int32_t *__restrict__ klo_out, int32_t *__restrict__ khi_out) {
    int32_t c = (int32_t)blockIdx.x;
    if (c >= n_cls) return;
    const vn_id_cls_desc_t C = cls[c];
    int32_t loc_klo = 0, loc_khi = C.nk_col;

    for (int32_t m = threadIdx.x; m < M_act; m += blockDim.x) {
        const vn_id_act_seg_t S = aseg[m];
        double t = S.t_mid;
        int32_t ci = id_col_find_seg(&lk, S.col_fd_u, C.fd + C.fdd * t, C.fdd);
        double nu = fma(0.5 * t * t, C.fdd, fma(t, C.fd, C.f0));
        int64_t b = (int64_t)floor(nu * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
        row_base_out[(size_t)c * (size_t)M_act + (size_t)m] = (int64_t)((size_t)S.s * seg_stride + (size_t)ci * sp_stride);
        boff_out[(size_t)c * (size_t)M_act + (size_t)m] = b;

        if (b < 0) {
            int64_t lo_m = (-b + q0_stride - 1) / q0_stride;
            if (lo_m > loc_klo) loc_klo = (lo_m > C.nk_col) ? C.nk_col : (int32_t)lo_m;
        }
        if (b + (int64_t)q0_stride * (int64_t)(C.nk_col - 1) >= row_len) {
            int64_t hi_m = (b >= row_len) ? 0 : ((row_len - 1 - b) / q0_stride + 1);
            if (hi_m < loc_khi) loc_khi = (hi_m < 0) ? 0 : (int32_t)hi_m;
        }
    }

    __shared__ int32_t sh_lo[128], sh_hi[128];
    int tid = threadIdx.x;
    sh_lo[tid] = loc_klo;
    sh_hi[tid] = loc_khi;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (tid < off) {
            if (sh_lo[tid + off] > sh_lo[tid]) sh_lo[tid] = sh_lo[tid + off];
            if (sh_hi[tid + off] < sh_hi[tid]) sh_hi[tid] = sh_hi[tid + off];
        }
        __syncthreads();
    }
    if (tid == 0) {
        int32_t lo = sh_lo[0], hi = sh_hi[0];
        if (hi < lo) hi = lo;
        klo_out[c] = lo;
        khi_out[c] = hi;
    }
}

/* ---- fp32 / centred-fp16 spectrum loader (prec.h R4/R5: 2 B __ldg -> fp32 accumulator) -------------------------- */
template <typename SpT>
__device__ __forceinline__ float id_ldg(const SpT *p);

template <>
__device__ __forceinline__ float id_ldg<float>(const float *p) { return __ldg(p); }

template <>
__device__ __forceinline__ float id_ldg<__half>(const __half *p) { return __half2float(__ldg(p)); }

/* ---- kernel 1a-fused: single-launch prep + ILP=UNROLL_K unit-stride slide for small b_cls <= 8, M_act <= 64 ----- */
typedef struct {
    vn_id_cls_desc_t c[8];
} vn_id_small8_t;

template <typename SpT, int UNROLL_K>
__global__ __launch_bounds__(256, 4)
void k_incoh_slide_small_u1(const SpT *__restrict__ sp_data, int64_t row_len,
                            vn_id_small8_t cls_pkg, int32_t n_cls,
                            const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                            vn_id_col_lk_t lk, size_t seg_stride, size_t sp_stride,
                            int32_t pad_bins, double inv_df, float thr, float fp16_centre,
                            int32_t *__restrict__ d_nsurv, vn_id_surv_gpu_t *__restrict__ d_surv,
                            int32_t max_surv) {
    __shared__ int64_t sh_ptr[64];
    __shared__ int64_t sh_bo[64];
    __shared__ int32_t sh_klo_blk;
    __shared__ int32_t sh_khi_blk;
    __shared__ int32_t sh_wlo[2];
    __shared__ int32_t sh_whi[2];

    const int32_t c = (int32_t)blockIdx.y;
    if (c >= n_cls) return;
    const vn_id_cls_desc_t C = cls_pkg.c[c];
    const int tid = (int)threadIdx.x;

    if (tid < 64) {
        int32_t loc_lo = 0, loc_hi = C.nk_col;
        if (tid < M_act) {
            const vn_id_act_seg_t S = aseg[tid];
            double t = S.t_mid;
            int32_t ci = id_col_find_seg(&lk, S.col_fd_u, C.fd + C.fdd * t, C.fdd);
            double nu0 = fma(0.5 * t * t, C.fdd, fma(t, C.fd, C.f0));
            int64_t b = (int64_t)floor(nu0 * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
            int64_t rb = (int64_t)((size_t)S.s * seg_stride + (size_t)ci * sp_stride);
            sh_ptr[tid] = rb + b;
            sh_bo[tid] = b;
            if (b < 0) {
                int64_t lo_m = -b;
                loc_lo = (lo_m > C.nk_col) ? C.nk_col : (int32_t)lo_m;
            }
            if (b + (int64_t)(C.nk_col - 1) >= row_len) {
                int64_t hi_m = (b >= row_len) ? 0 : (row_len - b);
                if (hi_m < loc_hi) loc_hi = (hi_m < 0) ? 0 : (int32_t)hi_m;
            }
        }
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) {
            int32_t ol = __shfl_down_sync(0xFFFFFFFFu, loc_lo, off);
            int32_t oh = __shfl_down_sync(0xFFFFFFFFu, loc_hi, off);
            if (ol > loc_lo) loc_lo = ol;
            if (oh < loc_hi) loc_hi = oh;
        }
        if ((tid & 31) == 0) {
            sh_wlo[tid >> 5] = loc_lo;
            sh_whi[tid >> 5] = loc_hi;
        }
    }
    __syncthreads();
    if (tid == 0) {
        int32_t lo = (sh_wlo[0] > sh_wlo[1]) ? sh_wlo[0] : sh_wlo[1];
        int32_t hi = (sh_whi[0] < sh_whi[1]) ? sh_whi[0] : sh_whi[1];
        if (hi < lo) hi = lo;
        sh_klo_blk = lo;
        sh_khi_blk = hi;
    }
    __syncthreads();

    const int32_t k_blk = (int32_t)blockIdx.x * (256 * UNROLL_K);
    const int32_t k0 = k_blk + tid;
    const int32_t k_last = k0 + 256 * (UNROLL_K - 1);
    float s[UNROLL_K];
    #pragma unroll
    for (int u = 0; u < UNROLL_K; u++) s[u] = 0.0f;

    const float bias = (float)M_act * fp16_centre;
    const float thr_c = thr - bias;
    if (k0 >= sh_klo_blk && k_last < sh_khi_blk) {
        #pragma unroll 4
        for (int32_t m = 0; m < M_act; m++) {
            const SpT *pm = sp_data + sh_ptr[m] + (int64_t)k0;
            #pragma unroll
            for (int u = 0; u < UNROLL_K; u++) {
                s[u] += id_ldg(pm + u * 256);
            }
        }
        float vmax = s[0];
        #pragma unroll
        for (int u = 1; u < UNROLL_K; u++) vmax = fmaxf(vmax, s[u]);
        if (__any_sync(0xFFFFFFFFu, vmax >= thr_c)) {
            #pragma unroll
            for (int u = 0; u < UNROLL_K; u++) {
                id_emit_warp(s[u] >= thr_c, c, k0 + u * 256, s[u] + bias, d_nsurv, d_surv, max_surv);
            }
        }
    } else {
        #pragma unroll
        for (int u = 0; u < UNROLL_K; u++) {
            int32_t ku = k0 + u * 256;
            bool pass = false;
            float su = 0.0f;
            if (ku < C.nk_col) {
                if (ku >= sh_klo_blk && ku < sh_khi_blk) {
                    for (int32_t m = 0; m < M_act; m++) su += id_ldg(sp_data + sh_ptr[m] + (int64_t)ku);
                    su += bias;
                } else {
                    int32_t hit = 0;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = sh_bo[m] + (int64_t)ku;
                        if ((uint64_t)idx < (uint64_t)row_len) {
                            su += id_ldg(sp_data + sh_ptr[m] + (int64_t)ku);
                            hit++;
                        }
                    }
                    su += (float)hit * fp16_centre;
                }
                pass = (su >= thr);
            }
            id_emit_warp(pass, c, ku, su, d_nsurv, d_surv, max_surv);
        }
    }
}

/* ---- kernel 1a-all8: fused 8-class-per-thread unit-stride slide (L1-shared across all 8 classes, t1_i100!) ------ */
template <typename SpT>
__global__ __launch_bounds__(256, 4)
void k_incoh_slide_small_u1_all8(const SpT *__restrict__ sp_data, int64_t row_len,
                                 vn_id_small8_t cls_pkg, int32_t n_cls,
                                 const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                 vn_id_col_lk_t lk, size_t seg_stride, size_t sp_stride,
                                 int32_t pad_bins, double inv_df, float thr, float fp16_centre,
                                 int32_t *__restrict__ d_nsurv, vn_id_surv_gpu_t *__restrict__ d_surv,
                                 int32_t max_surv) {
    __shared__ int32_t sh_ptr[8][64];
    __shared__ int32_t sh_bo[8][64];
    __shared__ int32_t sh_wlo[8];
    __shared__ int32_t sh_whi[8];
    __shared__ int32_t sh_klo;
    __shared__ int32_t sh_khi;

    const int tid = (int)threadIdx.x;
    int32_t nk_min = cls_pkg.c[0].nk_col;
    int32_t nk_max = nk_min;
    for (int32_t c = 1; c < n_cls; c++) {
        if (cls_pkg.c[c].nk_col < nk_min) nk_min = cls_pkg.c[c].nk_col;
        if (cls_pkg.c[c].nk_col > nk_max) nk_max = cls_pkg.c[c].nk_col;
    }

    int32_t loc_lo = 0, loc_hi = nk_min;
    const int32_t n_pairs = n_cls * M_act;
    for (int32_t idx = tid; idx < n_pairs; idx += 256) {
        int32_t c = idx / M_act;
        int32_t m = idx - c * M_act;
        const vn_id_cls_desc_t C = cls_pkg.c[c];
        const vn_id_act_seg_t S = aseg[m];
        double t = S.t_mid;
        int32_t ci = id_col_find_seg(&lk, S.col_fd_u, C.fd + C.fdd * t, C.fdd);
        double nu0 = fma(0.5 * t * t, C.fdd, fma(t, C.fd, C.f0));
        int64_t b = (int64_t)floor(nu0 * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
        int64_t rb = (int64_t)((size_t)S.s * seg_stride + (size_t)ci * sp_stride);
        sh_ptr[c][m] = (int32_t)(rb + b);
        sh_bo[c][m] = (int32_t)b;
        if (b < 0) {
            int64_t lo_m = -b;
            if (lo_m > (int64_t)loc_lo) loc_lo = (lo_m > (int64_t)C.nk_col) ? C.nk_col : (int32_t)lo_m;
        }
        if (b + (int64_t)(C.nk_col - 1) >= row_len) {
            int64_t hi_m = (b >= row_len) ? 0 : (row_len - b);
            if (hi_m < (int64_t)loc_hi) loc_hi = (hi_m < 0) ? 0 : (int32_t)hi_m;
        }
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        int32_t ol = __shfl_down_sync(0xFFFFFFFFu, loc_lo, off);
        int32_t oh = __shfl_down_sync(0xFFFFFFFFu, loc_hi, off);
        if (ol > loc_lo) loc_lo = ol;
        if (oh < loc_hi) loc_hi = oh;
    }
    if ((tid & 31) == 0) {
        sh_wlo[tid >> 5] = loc_lo;
        sh_whi[tid >> 5] = loc_hi;
    }
    __syncthreads();
    if (tid == 0) {
        int32_t lo = sh_wlo[0], hi = sh_whi[0];
        for (int w = 1; w < 8; w++) {
            if (sh_wlo[w] > lo) lo = sh_wlo[w];
            if (sh_whi[w] < hi) hi = sh_whi[w];
        }
        if (hi < lo) hi = lo;
        sh_klo = lo;
        sh_khi = hi;
    }
    __syncthreads();

    const float bias = (float)M_act * fp16_centre;
    const float thr_c = thr - bias;
    const int32_t k = (int32_t)blockIdx.x * 256 + tid;
    if (n_cls == 4 && k >= sh_klo && k < sh_khi) {
        float s0 = 0.0f, s1 = 0.0f, s2 = 0.0f, s3 = 0.0f;
        #pragma unroll 4
        for (int32_t m = 0; m < M_act; m++) {
            s0 += id_ldg(sp_data + (uint32_t)(sh_ptr[0][m] + k));
            s1 += id_ldg(sp_data + (uint32_t)(sh_ptr[1][m] + k));
            s2 += id_ldg(sp_data + (uint32_t)(sh_ptr[2][m] + k));
            s3 += id_ldg(sp_data + (uint32_t)(sh_ptr[3][m] + k));
        }
        float vmax = fmaxf(fmaxf(s0, s1), fmaxf(s2, s3));
        if (__any_sync(__activemask(), vmax >= thr_c)) {
            id_emit_warp(s0 >= thr_c, 0, k, s0 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1 >= thr_c, 1, k, s1 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2 >= thr_c, 2, k, s2 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3 >= thr_c, 3, k, s3 + bias, d_nsurv, d_surv, max_surv);
        }
    } else if (n_cls == 8 && k >= sh_klo && k < sh_khi) {
        float s0 = 0.0f, s1 = 0.0f, s2 = 0.0f, s3 = 0.0f;
        float s4 = 0.0f, s5 = 0.0f, s6 = 0.0f, s7 = 0.0f;
        #pragma unroll 4
        for (int32_t m = 0; m < M_act; m++) {
            s0 += id_ldg(sp_data + (uint32_t)(sh_ptr[0][m] + k));
            s1 += id_ldg(sp_data + (uint32_t)(sh_ptr[1][m] + k));
            s2 += id_ldg(sp_data + (uint32_t)(sh_ptr[2][m] + k));
            s3 += id_ldg(sp_data + (uint32_t)(sh_ptr[3][m] + k));
            s4 += id_ldg(sp_data + (uint32_t)(sh_ptr[4][m] + k));
            s5 += id_ldg(sp_data + (uint32_t)(sh_ptr[5][m] + k));
            s6 += id_ldg(sp_data + (uint32_t)(sh_ptr[6][m] + k));
            s7 += id_ldg(sp_data + (uint32_t)(sh_ptr[7][m] + k));
        }
        float vmax = fmaxf(fmaxf(fmaxf(s0, s1), fmaxf(s2, s3)), fmaxf(fmaxf(s4, s5), fmaxf(s6, s7)));
        if (__any_sync(__activemask(), vmax >= thr_c)) {
            id_emit_warp(s0 >= thr_c, 0, k, s0 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1 >= thr_c, 1, k, s1 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2 >= thr_c, 2, k, s2 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3 >= thr_c, 3, k, s3 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s4 >= thr_c, 4, k, s4 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s5 >= thr_c, 5, k, s5 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s6 >= thr_c, 6, k, s6 + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s7 >= thr_c, 7, k, s7 + bias, d_nsurv, d_surv, max_surv);
        }
    } else if (k < nk_max) {
        for (int32_t c = 0; c < n_cls; c++) {
            bool pass = false;
            float s = 0.0f;
            if (k < cls_pkg.c[c].nk_col) {
                int32_t hit = 0;
                for (int32_t m = 0; m < M_act; m++) {
                    int64_t idx = (int64_t)sh_bo[c][m] + (int64_t)k;
                    if ((uint64_t)idx < (uint64_t)row_len) {
                        s += id_ldg(sp_data + (uint32_t)(sh_ptr[c][m] + k));
                        hit++;
                    }
                }
                s += (float)hit * fp16_centre;
                pass = (s >= thr);
            }
            id_emit_warp(pass, c, k, s, d_nsurv, d_surv, max_surv);
        }
    }
}

/* ---- kernel 0: GPU (c1, c2) class enumeration directly into d_cls_all_buf (eliminates 9.2M CPU vn__column_range
 * calls + 515 MB malloc + 515 MB H2D on deep N4 designs!). Uses exact IEEE-754 __dadd_rn/__dmul_rn/__ddiv_rn
 * matching src/bank/bank.c:column_range_clamped bit-for-bit! ----------------------------------------------------- */
typedef struct {
    vn_bank_tile bank;
    vn__region reg;
    int32_t c1_lo, c1_hi;
    int32_t c2_lo, c2_hi;
    int32_t reg_step;
    int32_t is_a3star;
} vn_id_enum_ctx_t;

typedef struct {
    int32_t mm[6]; /* lo0, hi0, lo1, hi1, lo2, hi2 */
    int32_t max_nk;
    int32_t _pad;
    unsigned long long total_tpl;
} vn_id_enum_stats_t;

__device__ __forceinline__ int id_dev_col_range(const vn_bank_tile *b, const vn__region *r,
                                                int64_t N1, int64_t N2, int64_t *lo_out, int64_t *hi_out) {
    double xl = (double)((int64_t)b->lo[0] + r->nt[0]);
    double xh = (double)((int64_t)b->hi[0] - 1 + r->nt[0]);
    double x1 = __dadd_rn((double)N1, b->shift[1]);
    double x2 = __dadd_rn((double)N2, b->shift[2]);
    double fd = __dadd_rn(__dadd_rn(r->O[1], __dmul_rn(b->gen[1][1], x1)), __dmul_rn(b->gen[1][2], x2));
    double fdd = __dadd_rn(r->O[2], __dmul_rn(b->gen[2][2], x2));
    double fb = __dadd_rn(__dadd_rn(r->O[0], __dmul_rn(b->gen[0][1], x1)), __dmul_rn(b->gen[0][2], x2));
    for (int i = 0; i < r->nhs; i++) {
        const vn__hs *h = &r->hs[i];
        double v = __dadd_rn(__dmul_rn(h->n[1], fd), __dmul_rn(h->n[2], fdd));
        if (h->n[0] == 0.0) {
            if (h->open ? !(v < h->b) : !(v <= h->b)) return 0;
            continue;
        }
        double F = __ddiv_rn(__dadd_rn(h->b, -v), h->n[0]);
        double x = __dadd_rn(__ddiv_rn(__dadd_rn(F, -fb), b->gen[0][0]), -b->shift[0]);
        if (h->n[0] > 0.0) {
            double bound = h->open ? (ceil(x) - 1.0) : floor(x);
            if (bound < xh) xh = bound;
        } else {
            double bound = h->open ? (floor(x) + 1.0) : ceil(x);
            if (bound > xl) xl = bound;
        }
    }
    if (!(xl <= xh)) return 0;
    int64_t L = (int64_t)xl, H = (int64_t)xh;
    if (b->kind == VN_BANK_A3STAR || b->kind == VN_BANK_A2STAR) {
        int p = (int)(N1 & 1LL);
        if ((int)(L & 1LL) != p) L++;
        if ((int)(H & 1LL) != p) H--;
        if (L > H) return 0;
    }
    *lo_out = L;
    *hi_out = H;
    return 1;
}

struct IdMinOp {
    __device__ __forceinline__ int32_t operator()(int32_t a, int32_t b) const { return a < b ? a : b; }
};
struct IdMaxOp {
    __device__ __forceinline__ int32_t operator()(int32_t a, int32_t b) const { return a > b ? a : b; }
};

__global__ void k_id_enum_count(const vn_id_enum_ctx_t *__restrict__ ctx,
                                int32_t *__restrict__ d_c1_cnt,
                                vn_id_enum_stats_t *__restrict__ d_stats) {
    int32_t i1 = (int32_t)blockIdx.x;
    int32_t n1 = ctx->c1_hi - ctx->c1_lo;
    if (i1 >= n1) return;
    int32_t c1 = ctx->c1_lo + i1;
    int64_t N1 = (int64_t)c1 + ctx->reg.nt[1];
    int32_t n2 = ctx->c2_hi - ctx->c2_lo;
    int32_t step = ctx->reg_step;
    int32_t is_a3 = ctx->is_a3star;

    int32_t my_cnt = 0, my_max_nk = 0;
    unsigned long long my_tpl = 0ULL;
    int32_t lo0 = INT32_MAX, hi0 = INT32_MIN;
    int32_t lo2 = INT32_MAX, hi2 = INT32_MIN;

    for (int32_t j = (int32_t)threadIdx.x; j < n2; j += (int32_t)blockDim.x) {
        int32_t c2 = ctx->c2_lo + j;
        int64_t N2 = (int64_t)c2 + ctx->reg.nt[2];
        if (is_a3 && ((N1 & 1LL) != (N2 & 1LL))) continue;
        int64_t rlo = 1, rhi = 0;
        if (!id_dev_col_range(&ctx->bank, &ctx->reg, N1, N2, &rlo, &rhi)) continue;
        int32_t c0_lo = (int32_t)(rlo - ctx->reg.nt[0]);
        int32_t c0_hi = (int32_t)(rhi - ctx->reg.nt[0]);
        int32_t nk = (c0_hi - c0_lo) / step + 1;
        my_cnt++;
        my_tpl += (unsigned long long)nk;
        if (nk > my_max_nk) my_max_nk = nk;
        if (c0_lo < lo0) lo0 = c0_lo;
        if (c0_hi > hi0) hi0 = c0_hi;
        if (c2 < lo2) lo2 = c2;
        if (c2 > hi2) hi2 = c2;
    }

    typedef cub::BlockReduce<int32_t, 256> BR32;
    typedef cub::BlockReduce<unsigned long long, 256> BR64;
    __shared__ union {
        typename BR32::TempStorage s32;
        typename BR64::TempStorage s64;
    } tmp;

    int32_t blk_cnt = BR32(tmp.s32).Sum(my_cnt);
    __syncthreads();
    unsigned long long blk_tpl = BR64(tmp.s64).Sum(my_tpl);
    __syncthreads();
    int32_t blk_max_nk = BR32(tmp.s32).Reduce(my_max_nk, IdMaxOp{});
    __syncthreads();
    int32_t blk_lo0 = BR32(tmp.s32).Reduce(lo0, IdMinOp{});
    __syncthreads();
    int32_t blk_hi0 = BR32(tmp.s32).Reduce(hi0, IdMaxOp{});
    __syncthreads();
    int32_t blk_lo2 = BR32(tmp.s32).Reduce(lo2, IdMinOp{});
    __syncthreads();
    int32_t blk_hi2 = BR32(tmp.s32).Reduce(hi2, IdMaxOp{});

    if (threadIdx.x == 0) {
        d_c1_cnt[i1] = blk_cnt;
        if (blk_cnt > 0) {
            atomicAdd(&d_stats->total_tpl, blk_tpl);
            atomicMax(&d_stats->max_nk, blk_max_nk);
            atomicMin(&d_stats->mm[0], blk_lo0); atomicMax(&d_stats->mm[1], blk_hi0);
            atomicMin(&d_stats->mm[2], c1);      atomicMax(&d_stats->mm[3], c1);
            atomicMin(&d_stats->mm[4], blk_lo2); atomicMax(&d_stats->mm[5], blk_hi2);
        }
    }
}

__global__ void k_id_enum_emit(const vn_id_enum_ctx_t *__restrict__ ctx,
                               const int32_t *__restrict__ d_c1_cnt,
                               const int32_t *__restrict__ d_c1_off,
                               vn_id_cls_desc_t *__restrict__ d_cls_out) {
    int32_t i1 = (int32_t)blockIdx.x;
    int32_t n1 = ctx->c1_hi - ctx->c1_lo;
    if (i1 >= n1 || d_c1_cnt[i1] == 0) return;

    int32_t c1 = ctx->c1_lo + i1;
    int64_t N1 = (int64_t)c1 + ctx->reg.nt[1];
    int32_t n2 = ctx->c2_hi - ctx->c2_lo;
    int32_t step = ctx->reg_step;
    int32_t is_a3 = ctx->is_a3star;
    const vn_bank_tile *b = &ctx->bank;
    double x1 = __dadd_rn((double)c1, b->shift[1]);
    double fd_c1 = __dadd_rn(b->origin[1], __dmul_rn(b->gen[1][1], x1));
    double fdd_c1 = __dadd_rn(b->origin[2], __dmul_rn(b->gen[2][1], x1));
    double f0_c1 = __dadd_rn(b->origin[0], __dmul_rn(b->gen[0][1], x1));

    typedef cub::BlockScan<int32_t, 256> BS;
    __shared__ typename BS::TempStorage scan_tmp;
    int32_t base = d_c1_off[i1];

    for (int32_t j0 = 0; j0 < n2; j0 += 256) {
        int32_t j = j0 + (int32_t)threadIdx.x;
        int32_t ok = 0;
        int32_t c2 = ctx->c2_lo + j;
        int32_t c0_lo = 0, nk = 0;
        if (j < n2) {
            int64_t N2 = (int64_t)c2 + ctx->reg.nt[2];
            if (!is_a3 || ((N1 & 1LL) == (N2 & 1LL))) {
                int64_t rlo = 1, rhi = 0;
                if (id_dev_col_range(b, &ctx->reg, N1, N2, &rlo, &rhi)) {
                    c0_lo = (int32_t)(rlo - ctx->reg.nt[0]);
                    int32_t c0_hi = (int32_t)(rhi - ctx->reg.nt[0]);
                    nk = (c0_hi - c0_lo) / step + 1;
                    ok = 1;
                }
            }
        }
        int32_t pos_loc = 0, blk_sum = 0;
        BS(scan_tmp).ExclusiveSum(ok, pos_loc, blk_sum);
        __syncthreads();
        if (ok) {
            double x0 = __dadd_rn((double)c0_lo, b->shift[0]);
            double x2 = __dadd_rn((double)c2, b->shift[2]);
            vn_id_cls_desc_t D;
            D.c1 = c1; D.c2 = c2; D.c3 = 0;
            D.c0_lo = c0_lo; D.c0_step = step; D.nk_col = nk;
            D.f0  = __dadd_rn(__dadd_rn(__dadd_rn(b->origin[0], __dmul_rn(b->gen[0][0], x0)),
                                        __dmul_rn(b->gen[0][1], x1)),
                              __dmul_rn(b->gen[0][2], x2));
            D.fd  = __dadd_rn(fd_c1, __dmul_rn(b->gen[1][2], x2));
            D.fdd = __dadd_rn(fdd_c1, __dmul_rn(b->gen[2][2], x2));
            (void)f0_c1;
            d_cls_out[base + pos_loc] = D;
        }
        base += blk_sum;
    }
}

/* ---- kernel 1a-deint: de-interleave power spectra by q0_stride (2..8) ONCE on GPU so strided becomes unit-stride! */
template <typename SpT>
__global__ void k_incoh_deint_sp(const SpT *__restrict__ sp_in, int32_t n_seg, int32_t n_col,
                                 size_t seg_stride, size_t sp_stride, int64_t row_len,
                                 int32_t q0_stride, size_t sub_stride, SpT *__restrict__ sp_out) {
    int64_t idx = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int32_t sc = (int32_t)blockIdx.y;
    if (idx >= row_len || sc >= n_seg * n_col) return;
    int32_t s = sc / n_col;
    int32_t col = sc - s * n_col;
    int32_t r = (int32_t)(idx % (int64_t)q0_stride);
    int64_t j = idx / (int64_t)q0_stride;
    size_t dst_row = ((size_t)sc * (size_t)q0_stride + (size_t)r) * sub_stride;
    sp_out[dst_row + (size_t)j] = sp_in[(size_t)s * seg_stride + (size_t)col * sp_stride + (size_t)idx];
}

__global__ void k_incoh_prep_int_deint(const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls,
                                       const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                       vn_id_col_lk_t lk, int32_t n_col,
                                       int64_t row_len, int32_t pad_bins, double inv_df,
                                       int32_t q0_stride, size_t sub_stride,
                                       int64_t *__restrict__ rb_out, int64_t *__restrict__ bo_out,
                                       int32_t *__restrict__ klo_out, int32_t *__restrict__ khi_out) {
    int32_t c = (int32_t)blockIdx.x;
    if (c >= n_cls) return;
    const vn_id_cls_desc_t C = cls[c];
    int32_t loc_klo = 0, loc_khi = C.nk_col;
    for (int32_t m = threadIdx.x; m < M_act; m += blockDim.x) {
        const vn_id_act_seg_t S = aseg[m];
        double t = S.t_mid;
        int32_t ci = id_col_find_seg(&lk, S.col_fd_u, C.fd + C.fdd * t, C.fdd);
        double nu0 = fma(0.5 * t * t, C.fdd, fma(t, C.fd, C.f0));
        int64_t bo = (int64_t)floor(nu0 * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
        int32_t r = (int32_t)(bo % (int64_t)q0_stride);
        if (r < 0) r += q0_stride;
        int64_t j0 = (bo - (int64_t)r) / (int64_t)q0_stride;
        size_t sc = (size_t)S.s * (size_t)n_col + (size_t)ci;
        size_t off = (size_t)c * (size_t)M_act + (size_t)m;
        rb_out[off] = (int64_t)((sc * (size_t)q0_stride + (size_t)r) * sub_stride);
        bo_out[off] = j0;

        if (bo < 0) {
            int64_t lo_m = (-bo + q0_stride - 1) / q0_stride;
            if (lo_m > loc_klo) loc_klo = (lo_m > C.nk_col) ? C.nk_col : (int32_t)lo_m;
        }
        int64_t end_idx = bo + (int64_t)(C.nk_col - 1) * (int64_t)q0_stride;
        if (end_idx >= row_len) {
            int64_t hi_m = (row_len - 1 - bo);
            hi_m = (hi_m < 0) ? 0 : (hi_m / q0_stride + 1);
            if (hi_m < loc_khi) loc_khi = (hi_m < 0) ? 0 : (int32_t)hi_m;
        }
    }
    __shared__ int32_t sh_lo[128], sh_hi[128];
    int tid = threadIdx.x;
    sh_lo[tid] = loc_klo;
    sh_hi[tid] = loc_khi;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (tid < off) {
            if (sh_lo[tid + off] > sh_lo[tid]) sh_lo[tid] = sh_lo[tid + off];
            if (sh_hi[tid + off] < sh_hi[tid]) sh_hi[tid] = sh_hi[tid + off];
        }
        __syncthreads();
    }
    if (tid == 0) {
        int32_t lo = sh_lo[0], hi = sh_hi[0];
        if (hi < lo) hi = lo;
        klo_out[c] = lo;
        khi_out[c] = hi;
    }
}

/* ---- kernel 1b: 4-classes x 4-k unit-stride sliding sum with branchless same4/same2 deduplication + swap_xy L2!
 * Works for BOTH native q0_stride==1 AND de-interleaved q0_stride>=2 (sub_stride_deint>0)!
 * Per 64-segment tile, partitions segments into:
 *   - same4 (p0==p1==p2==p3): 1 LDG + 1 FADD instead of 4 LDGs + 4 FADDs (4x speedup on central segments!)
 *   - same2 (p0==p1 && p2==p3): 2 LDGs + 2 FADDs instead of 4 LDGs + 4 FADDs (2x speedup on mid segments!)
 *   - diff4 (all others): full 16-way ILP loop (zero branch overhead!). ------------------------------------------- */
template <typename SpT>
__global__ __launch_bounds__(256, 4)
void k_incoh_slide4(const SpT *__restrict__ sp_data, int64_t row_len,
                    const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls, int32_t M_act,
                    int swap_xy, int32_t cls_base, int32_t q0_deint, size_t sub_stride_deint,
                    const int64_t *__restrict__ row_base, const int64_t *__restrict__ boff,
                    const int32_t *__restrict__ klo_arr, const int32_t *__restrict__ khi_arr,
                    float thr, float fp16_centre, int32_t *__restrict__ d_nsurv,
                    vn_id_surv_gpu_t *__restrict__ d_surv, int32_t max_surv) {
    __shared__ const SpT *sh_ptr[4][64];
    __shared__ const SpT *sh_s4_p[64];
    __shared__ const SpT *sh_s2_p0[64];
    __shared__ const SpT *sh_s2_p2[64];
    __shared__ uint8_t sh_d4_idx[64];
    __shared__ int32_t sh_cnt[4];
    const int tid = (int)threadIdx.x;
    const int32_t c0 = 4 * (int32_t)(swap_xy ? blockIdx.x : blockIdx.y);
    const int32_t k_blk = (int32_t)(swap_xy ? blockIdx.y : blockIdx.x) * 1024;
    const int32_t k0 = k_blk + tid;
    const int32_t k1 = k0 + 256;
    const int32_t k2 = k0 + 512;
    const int32_t k3 = k0 + 768;

    const int32_t c1 = c0 + 1, c2 = c0 + 2, c3 = c0 + 3;
    const int32_t nk0 = (c0 < n_cls) ? cls[c0].nk_col : 0;
    const int32_t nk1 = (c1 < n_cls) ? cls[c1].nk_col : 0;
    const int32_t nk2 = (c2 < n_cls) ? cls[c2].nk_col : 0;
    const int32_t nk3 = (c3 < n_cls) ? cls[c3].nk_col : 0;

    const float bias = (float)M_act * fp16_centre;
    const float thr_c = thr - bias;
    const int blk_full4 = (c3 < n_cls) &&
                          (k_blk >= klo_arr[c0] && k_blk + 1023 < khi_arr[c0]) &&
                          (k_blk >= klo_arr[c1] && k_blk + 1023 < khi_arr[c1]) &&
                          (k_blk >= klo_arr[c2] && k_blk + 1023 < khi_arr[c2]) &&
                          (k_blk >= klo_arr[c3] && k_blk + 1023 < khi_arr[c3]);

    if (blk_full4) {
        const int64_t *rb0 = row_base + (size_t)c0 * (size_t)M_act;
        const int64_t *rb1 = row_base + (size_t)c1 * (size_t)M_act;
        const int64_t *rb2 = row_base + (size_t)c2 * (size_t)M_act;
        const int64_t *rb3 = row_base + (size_t)c3 * (size_t)M_act;
        const int64_t *bo0 = boff + (size_t)c0 * (size_t)M_act;
        const int64_t *bo1 = boff + (size_t)c1 * (size_t)M_act;
        const int64_t *bo2 = boff + (size_t)c2 * (size_t)M_act;
        const int64_t *bo3 = boff + (size_t)c3 * (size_t)M_act;

        float s0a = 0.0f, s1a = 0.0f, s2a = 0.0f, s3a = 0.0f;
        float s0b = 0.0f, s1b = 0.0f, s2b = 0.0f, s3b = 0.0f;
        float s0c = 0.0f, s1c = 0.0f, s2c = 0.0f, s3c = 0.0f;
        float s0d = 0.0f, s1d = 0.0f, s2d = 0.0f, s3d = 0.0f;

        for (int32_t m0 = 0; m0 < M_act; m0 += 64) {
            const int32_t n_cur = (M_act - m0 < 64) ? (M_act - m0) : 64;
            int32_t e = tid >> 6;
            int32_t j = tid & 63;
            if (j < n_cur) {
                int32_t m = m0 + j;
                const int64_t *rb = (e == 0) ? rb0 : ((e == 1) ? rb1 : ((e == 2) ? rb2 : rb3));
                const int64_t *bo = (e == 0) ? bo0 : ((e == 1) ? bo1 : ((e == 2) ? bo2 : bo3));
                sh_ptr[e][j] = sp_data + (rb[m] + bo[m] + (int64_t)k_blk);
            }
            __syncthreads();
            if (tid < 32) {
                const unsigned lmask = (1u << tid) - 1u;
                int32_t ns4 = 0, ns2 = 0, nd4 = 0;
                for (int32_t off = 0; off < n_cur; off += 32) {
                    int32_t jj = off + tid;
                    bool vld = (jj < n_cur);
                    const SpT *p0 = vld ? sh_ptr[0][jj] : NULL;
                    const SpT *p1 = vld ? sh_ptr[1][jj] : NULL;
                    const SpT *p2 = vld ? sh_ptr[2][jj] : NULL;
                    const SpT *p3 = vld ? sh_ptr[3][jj] : NULL;
                    bool pair = vld && (p0 == p1) && (p2 == p3);
                    bool is_s4 = pair && (p0 == p2);
                    bool is_s2 = pair && (p0 != p2);
                    bool is_d4 = vld && !pair;
                    unsigned m4 = __ballot_sync(0xFFFFFFFFu, is_s4);
                    unsigned m2 = __ballot_sync(0xFFFFFFFFu, is_s2);
                    unsigned md = __ballot_sync(0xFFFFFFFFu, is_d4);
                    if (is_s4) sh_s4_p[ns4 + __popc(m4 & lmask)] = p0;
                    if (is_s2) {
                        int32_t idx = ns2 + __popc(m2 & lmask);
                        sh_s2_p0[idx] = p0;
                        sh_s2_p2[idx] = p2;
                    }
                    if (is_d4) sh_d4_idx[nd4 + __popc(md & lmask)] = (uint8_t)jj;
                    ns4 += __popc(m4);
                    ns2 += __popc(m2);
                    nd4 += __popc(md);
                }
                if (tid == 0) { sh_cnt[0] = ns4; sh_cnt[1] = ns2; sh_cnt[2] = nd4; }
            }
            __syncthreads();
            const int32_t ns4 = sh_cnt[0], ns2 = sh_cnt[1], nd4 = sh_cnt[2];
            if (ns4 > 0) {
                float va = 0.0f, vb = 0.0f, vc = 0.0f, vd = 0.0f;
                #pragma unroll 4
                for (int32_t u = 0; u < ns4; u++) {
                    const SpT *p = sh_s4_p[u] + tid;
                    va += id_ldg(p);       vb += id_ldg(p + 256);
                    vc += id_ldg(p + 512); vd += id_ldg(p + 768);
                }
                s0a += va; s1a += va; s2a += va; s3a += va;
                s0b += vb; s1b += vb; s2b += vb; s3b += vb;
                s0c += vc; s1c += vc; s2c += vc; s3c += vc;
                s0d += vd; s1d += vd; s2d += vd; s3d += vd;
            }
            if (ns2 > 0) {
                float u0a = 0.0f, u0b = 0.0f, u0c = 0.0f, u0d = 0.0f;
                float u2a = 0.0f, u2b = 0.0f, u2c = 0.0f, u2d = 0.0f;
                #pragma unroll 4
                for (int32_t u = 0; u < ns2; u++) {
                    const SpT *p0 = sh_s2_p0[u] + tid;
                    const SpT *p2 = sh_s2_p2[u] + tid;
                    u0a += id_ldg(p0);       u2a += id_ldg(p2);
                    u0b += id_ldg(p0 + 256); u2b += id_ldg(p2 + 256);
                    u0c += id_ldg(p0 + 512); u2c += id_ldg(p2 + 512);
                    u0d += id_ldg(p0 + 768); u2d += id_ldg(p2 + 768);
                }
                s0a += u0a; s1a += u0a; s2a += u2a; s3a += u2a;
                s0b += u0b; s1b += u0b; s2b += u2b; s3b += u2b;
                s0c += u0c; s1c += u0c; s2c += u2c; s3c += u2c;
                s0d += u0d; s1d += u0d; s2d += u2d; s3d += u2d;
            }
            #pragma unroll 4
            for (int32_t u = 0; u < nd4; u++) {
                int32_t jj = (int32_t)sh_d4_idx[u];
                const SpT *p0 = sh_ptr[0][jj] + tid, *p1 = sh_ptr[1][jj] + tid;
                const SpT *p2 = sh_ptr[2][jj] + tid, *p3 = sh_ptr[3][jj] + tid;
                s0a += id_ldg(p0);       s1a += id_ldg(p1);       s2a += id_ldg(p2);       s3a += id_ldg(p3);
                s0b += id_ldg(p0 + 256); s1b += id_ldg(p1 + 256); s2b += id_ldg(p2 + 256); s3b += id_ldg(p3 + 256);
                s0c += id_ldg(p0 + 512); s1c += id_ldg(p1 + 512); s2c += id_ldg(p2 + 512); s3c += id_ldg(p3 + 512);
                s0d += id_ldg(p0 + 768); s1d += id_ldg(p1 + 768); s2d += id_ldg(p2 + 768); s3d += id_ldg(p3 + 768);
            }
            if (m0 + 64 < M_act) __syncthreads();
        }
        float vab = fmaxf(fmaxf(fmaxf(s0a, s1a), fmaxf(s2a, s3a)),
                          fmaxf(fmaxf(s0b, s1b), fmaxf(s2b, s3b)));
        float vcd = fmaxf(fmaxf(fmaxf(s0c, s1c), fmaxf(s2c, s3c)),
                          fmaxf(fmaxf(s0d, s1d), fmaxf(s2d, s3d)));
        if (__any_sync(0xFFFFFFFFu, fmaxf(vab, vcd) >= thr_c)) {
            int32_t e0 = cls_base + c0, e1 = cls_base + c1, e2 = cls_base + c2, e3 = cls_base + c3;
            id_emit_warp(s0a >= thr_c, e0, k0, s0a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1a >= thr_c, e1, k0, s1a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2a >= thr_c, e2, k0, s2a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3a >= thr_c, e3, k0, s3a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s0b >= thr_c, e0, k1, s0b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1b >= thr_c, e1, k1, s1b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2b >= thr_c, e2, k1, s2b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3b >= thr_c, e3, k1, s3b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s0c >= thr_c, e0, k2, s0c + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1c >= thr_c, e1, k2, s1c + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2c >= thr_c, e2, k2, s2c + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3c >= thr_c, e3, k2, s3c + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s0d >= thr_c, e0, k3, s0d + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1d >= thr_c, e1, k3, s1d + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2d >= thr_c, e2, k3, s2d + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3d >= thr_c, e3, k3, s3d + bias, d_nsurv, d_surv, max_surv);
        }
    } else {
        if (k0 >= nk0 && k0 >= nk1 && k0 >= nk2 && k0 >= nk3) return;
        for (int u = 0; u < 4; u++) {
            int32_t k = k0 + u * 256;
            for (int e = 0; e < 4; e++) {
                int32_t ci = c0 + e;
                if (ci >= n_cls || k >= cls[ci].nk_col) continue;
                const int64_t *rb = row_base + (size_t)ci * (size_t)M_act;
                const int64_t *bo = boff + (size_t)ci * (size_t)M_act;
                float s = 0.0f;
                if (k >= klo_arr[ci] && k < khi_arr[ci]) {
                    for (int32_t m = 0; m < M_act; m++) s += id_ldg(sp_data + rb[m] + bo[m] + (int64_t)k);
                    s += bias;
                } else {
                    int32_t hit = 0;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t j = bo[m] + (int64_t)k;
                        int64_t orig_idx = j;
                        if (q0_deint > 1) {
                            int32_t r = (int32_t)(((size_t)rb[m] / sub_stride_deint) % (size_t)q0_deint);
                            orig_idx = (int64_t)r + j * (int64_t)q0_deint;
                        }
                        if ((uint64_t)orig_idx < (uint64_t)row_len) { s += id_ldg(sp_data + rb[m] + j); hit++; }
                    }
                    s += (float)hit * fp16_centre;
                }
                id_emit_warp(s >= thr, cls_base + ci, k, s, d_nsurv, d_surv, max_surv);
            }
        }
    }
}

/* ---- kernel 1b-u8: EXACT bit-identical uint8 4-bin SWAR screen tier + exact fp32 replay (CPU tier on GPU) ------- *
 * Quantizes each float power x to q = floor(A * x) in [0..254] (power-of-2 A -> 0-ULP exact) with q = 255 for       *
 * A*x >= 255 or NaN/+inf. The screen reads 8 consecutive bins per thread as two words from aligned                  *
 * 32-bit loads + __funnelshift_r and sums them as 2x16-bit SWAR lanes (overflow-free for M_act <= 255). Every        *
 * template passing the proven lower-bound screen threshold C (or hitting q == 255) is replayed in exact fp32         *
 * (lane-contiguous, coalesced), yielding bit-identical survivors!                                                  */
__global__ void k_incoh_quant_u8(const float *__restrict__ src, size_t n_elems, float A,
                                 uint8_t *__restrict__ dst, int32_t *__restrict__ d_any_sat) {
    size_t i = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    if (i >= n_elems) return;
    float x = __ldg(src + i);
    uint8_t q;
    if (x <= 0.0f) {
        q = 0u;
    } else {
        float ax = A * x;
        if (!(ax < 255.0f)) { /* handles ax >= 255.0f, +inf, and NaN */
            q = 255u;
            if (*d_any_sat == 0) *d_any_sat = 1;
        } else {
            q = (uint8_t)(int32_t)ax;
        }
    }
    dst[i] = q;
}

/* Bytes 0, 2 (lo2) and 1, 3 (hi2) of q as two 16-bit lanes (one PRMT each). */
__device__ __forceinline__ uint32_t id_lo2(uint32_t q) { return __byte_perm(q, 0u, 0x4240); }
__device__ __forceinline__ uint32_t id_hi2(uint32_t q) { return __byte_perm(q, 0u, 0x4341); }

/* p[0..3] -> q, p[4..7] -> Q from two (p 4-byte aligned) or three aligned 32-bit loads (reads at most 3 bytes past
 * p + 7, inside the 64-byte padding of the u8 buffer). The shift is warp-uniform when lanes read p + 8 * lane. */
__device__ __forceinline__ void id_ld8_u8(const uint8_t *p, uint32_t &q, uint32_t &Q) {
    const uintptr_t a = (uintptr_t)p;
    const uint32_t *w = (const uint32_t *)(a & ~(uintptr_t)3);
    const unsigned sh = (unsigned)(a & 3u) * 8u;
    const uint32_t w0 = __ldg(w), w1 = __ldg(w + 1);
    if (sh == 0u) { q = w0; Q = w1; return; }
    const uint32_t w2 = __ldg(w + 2);
    q = __funnelshift_r(w0, w1, sh);
    Q = __funnelshift_r(w1, w2, sh);
}

/* Nonzero iff some byte of q is 0xFF (saturated u8 bin). */
__device__ __forceinline__ uint32_t id_has_ff(uint32_t q) {
    const uint32_t t = ~q;
    return (t - 0x01010101u) & ~t & 0x80808080u;
}

template <int CHECK_SAT>
__global__ __launch_bounds__(128, 8)
void k_incoh_slide4_u8(const uint8_t *__restrict__ sp_u8, const float *__restrict__ sp_f32, int64_t row_len,
                       const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls, int32_t M_act,
                       int swap_xy, int32_t cls_base, int32_t q0_deint, size_t sub_stride_deint,
                       const int64_t *__restrict__ row_base, const int64_t *__restrict__ boff,
                       const int32_t *__restrict__ klo_arr, const int32_t *__restrict__ khi_arr,
                       uint32_t C_thr, float thr, int32_t *__restrict__ d_nsurv,
                       vn_id_surv_gpu_t *__restrict__ d_surv, int32_t max_surv) {
    __shared__ const uint8_t *sh_ptr[4][64];
    __shared__ const uint8_t *sh_s4_p[64];
    __shared__ const uint8_t *sh_s2_p0[64];
    __shared__ const uint8_t *sh_s2_p2[64];
    __shared__ uint8_t sh_d4_idx[64];
    __shared__ int32_t sh_cnt[4];
    const int tid = (int)threadIdx.x;
    const int32_t c0 = 4 * (int32_t)(swap_xy ? blockIdx.x : blockIdx.y);
    const int32_t k_blk = (int32_t)(swap_xy ? blockIdx.y : blockIdx.x) * 1024;
    const int32_t k0 = k_blk + tid;

    const int32_t c1 = c0 + 1, c2 = c0 + 2, c3 = c0 + 3;
    const int32_t nk0 = (c0 < n_cls) ? cls[c0].nk_col : 0;
    const int32_t nk1 = (c1 < n_cls) ? cls[c1].nk_col : 0;
    const int32_t nk2 = (c2 < n_cls) ? cls[c2].nk_col : 0;
    const int32_t nk3 = (c3 < n_cls) ? cls[c3].nk_col : 0;

    const int blk_full4 = (c3 < n_cls) &&
                          (k_blk >= klo_arr[c0] && k_blk + 1023 < khi_arr[c0]) &&
                          (k_blk >= klo_arr[c1] && k_blk + 1023 < khi_arr[c1]) &&
                          (k_blk >= klo_arr[c2] && k_blk + 1023 < khi_arr[c2]) &&
                          (k_blk >= klo_arr[c3] && k_blk + 1023 < khi_arr[c3]);

    if (blk_full4) {
        const int64_t *rb0 = row_base + (size_t)c0 * (size_t)M_act;
        const int64_t *rb1 = row_base + (size_t)c1 * (size_t)M_act;
        const int64_t *rb2 = row_base + (size_t)c2 * (size_t)M_act;
        const int64_t *rb3 = row_base + (size_t)c3 * (size_t)M_act;
        const int64_t *bo0 = boff + (size_t)c0 * (size_t)M_act;
        const int64_t *bo1 = boff + (size_t)c1 * (size_t)M_act;
        const int64_t *bo2 = boff + (size_t)c2 * (size_t)M_act;
        const int64_t *bo3 = boff + (size_t)c3 * (size_t)M_act;

        /* Thread tid screens k = k_blk + 8 tid + {0..7} of each class (128 threads, 1024 bins): two words per
         * row from two or three aligned 32-bit loads (id_ld8_u8) instead of eight byte loads, summed as 2 x 16-bit SWAR
         * lanes (e: k+0 | k+2, o: k+1 | k+3, E/O the same for k+4..7; overflow-free for M_act <= 255). Same sums. */
        uint32_t s0e = 0u, s1e = 0u, s2e = 0u, s3e = 0u, s0o = 0u, s1o = 0u, s2o = 0u, s3o = 0u;
        uint32_t s0E = 0u, s1E = 0u, s2E = 0u, s3E = 0u, s0O = 0u, s1O = 0u, s2O = 0u, s3O = 0u;
        uint32_t sat_all = 0u;

        for (int32_t m0 = 0; m0 < M_act; m0 += 64) {
            const int32_t n_cur = (M_act - m0 < 64) ? (M_act - m0) : 64;
            for (int32_t t = tid; t < 256; t += 128) {
                int32_t e = t >> 6;
                int32_t j = t & 63;
                if (j < n_cur) {
                    int32_t m = m0 + j;
                    const int64_t *rb = (e == 0) ? rb0 : ((e == 1) ? rb1 : ((e == 2) ? rb2 : rb3));
                    const int64_t *bo = (e == 0) ? bo0 : ((e == 1) ? bo1 : ((e == 2) ? bo2 : bo3));
                    sh_ptr[e][j] = sp_u8 + (rb[m] + bo[m] + (int64_t)k_blk);
                }
            }
            __syncthreads();
            if (tid < 32) {
                const unsigned lmask = (1u << tid) - 1u;
                int32_t ns4 = 0, ns2 = 0, nd4 = 0;
                for (int32_t off = 0; off < n_cur; off += 32) {
                    int32_t jj = off + tid;
                    bool vld = (jj < n_cur);
                    const uint8_t *p0 = vld ? sh_ptr[0][jj] : NULL;
                    const uint8_t *p1 = vld ? sh_ptr[1][jj] : NULL;
                    const uint8_t *p2 = vld ? sh_ptr[2][jj] : NULL;
                    const uint8_t *p3 = vld ? sh_ptr[3][jj] : NULL;
                    bool pair = vld && (p0 == p1) && (p2 == p3);
                    bool is_s4 = pair && (p0 == p2);
                    bool is_s2 = pair && (p0 != p2);
                    bool is_d4 = vld && !pair;
                    unsigned m4 = __ballot_sync(0xFFFFFFFFu, is_s4);
                    unsigned m2 = __ballot_sync(0xFFFFFFFFu, is_s2);
                    unsigned md = __ballot_sync(0xFFFFFFFFu, is_d4);
                    if (is_s4) sh_s4_p[ns4 + __popc(m4 & lmask)] = p0;
                    if (is_s2) {
                        int32_t idx = ns2 + __popc(m2 & lmask);
                        sh_s2_p0[idx] = p0;
                        sh_s2_p2[idx] = p2;
                    }
                    if (is_d4) sh_d4_idx[nd4 + __popc(md & lmask)] = (uint8_t)jj;
                    ns4 += __popc(m4);
                    ns2 += __popc(m2);
                    nd4 += __popc(md);
                }
                if (tid == 0) { sh_cnt[0] = ns4; sh_cnt[1] = ns2; sh_cnt[2] = nd4; }
            }
            __syncthreads();
            const int32_t ns4 = sh_cnt[0], ns2 = sh_cnt[1], nd4 = sh_cnt[2];
            if (ns4 > 0) {
                uint32_t ve = 0u, vo = 0u, vE = 0u, vO = 0u;
                #pragma unroll 4
                for (int32_t u = 0; u < ns4; u++) {
                    uint32_t q, Q;
                    id_ld8_u8(sh_s4_p[u] + 8 * tid, q, Q);
                    ve += id_lo2(q); vo += id_hi2(q); vE += id_lo2(Q); vO += id_hi2(Q);
                    if constexpr (CHECK_SAT) sat_all |= id_has_ff(q) | id_has_ff(Q);
                }
                s0e += ve; s1e += ve; s2e += ve; s3e += ve; s0o += vo; s1o += vo; s2o += vo; s3o += vo;
                s0E += vE; s1E += vE; s2E += vE; s3E += vE; s0O += vO; s1O += vO; s2O += vO; s3O += vO;
            }
            if (ns2 > 0) {
                uint32_t v0e = 0u, v0o = 0u, v2e = 0u, v2o = 0u, v0E = 0u, v0O = 0u, v2E = 0u, v2O = 0u;
                #pragma unroll 4
                for (int32_t u = 0; u < ns2; u++) {
                    uint32_t q0, Q0, q2, Q2;
                    id_ld8_u8(sh_s2_p0[u] + 8 * tid, q0, Q0);
                    id_ld8_u8(sh_s2_p2[u] + 8 * tid, q2, Q2);
                    v0e += id_lo2(q0); v0o += id_hi2(q0); v0E += id_lo2(Q0); v0O += id_hi2(Q0);
                    v2e += id_lo2(q2); v2o += id_hi2(q2); v2E += id_lo2(Q2); v2O += id_hi2(Q2);
                    if constexpr (CHECK_SAT) sat_all |= id_has_ff(q0) | id_has_ff(Q0) | id_has_ff(q2) | id_has_ff(Q2);
                }
                s0e += v0e; s1e += v0e; s2e += v2e; s3e += v2e; s0o += v0o; s1o += v0o; s2o += v2o; s3o += v2o;
                s0E += v0E; s1E += v0E; s2E += v2E; s3E += v2E; s0O += v0O; s1O += v0O; s2O += v2O; s3O += v2O;
            }
            #pragma unroll 1
            for (int32_t u = 0; u < nd4; u++) {
                int32_t jj = (int32_t)sh_d4_idx[u];
                uint32_t q0, Q0, q1, Q1, q2, Q2, q3, Q3;
                id_ld8_u8(sh_ptr[0][jj] + 8 * tid, q0, Q0);
                id_ld8_u8(sh_ptr[1][jj] + 8 * tid, q1, Q1);
                id_ld8_u8(sh_ptr[2][jj] + 8 * tid, q2, Q2);
                id_ld8_u8(sh_ptr[3][jj] + 8 * tid, q3, Q3);
                s0e += id_lo2(q0); s0o += id_hi2(q0); s0E += id_lo2(Q0); s0O += id_hi2(Q0);
                s1e += id_lo2(q1); s1o += id_hi2(q1); s1E += id_lo2(Q1); s1O += id_hi2(Q1);
                s2e += id_lo2(q2); s2o += id_hi2(q2); s2E += id_lo2(Q2); s2O += id_hi2(Q2);
                s3e += id_lo2(q3); s3o += id_hi2(q3); s3E += id_lo2(Q3); s3O += id_hi2(Q3);
                if constexpr (CHECK_SAT)
                    sat_all |= id_has_ff(q0) | id_has_ff(Q0) | id_has_ff(q1) | id_has_ff(Q1) | id_has_ff(q2) |
                               id_has_ff(Q2) | id_has_ff(q3) | id_has_ff(Q3);
            }
            if (m0 + 64 < M_act) __syncthreads();
        }

        const uint32_t qs[4][8] = {
            {s0e & 0xFFFFu, s0o & 0xFFFFu, s0e >> 16, s0o >> 16, s0E & 0xFFFFu, s0O & 0xFFFFu, s0E >> 16, s0O >> 16},
            {s1e & 0xFFFFu, s1o & 0xFFFFu, s1e >> 16, s1o >> 16, s1E & 0xFFFFu, s1O & 0xFFFFu, s1E >> 16, s1O >> 16},
            {s2e & 0xFFFFu, s2o & 0xFFFFu, s2e >> 16, s2o >> 16, s2E & 0xFFFFu, s2O & 0xFFFFu, s2E >> 16, s2O >> 16},
            {s3e & 0xFFFFu, s3o & 0xFFFFu, s3e >> 16, s3o >> 16, s3E & 0xFFFFu, s3O & 0xFFFFu, s3E >> 16, s3O >> 16}
        };
        uint32_t vmax = 0u;
        #pragma unroll
        for (int e = 0; e < 4; e++)
            #pragma unroll
            for (int b2 = 0; b2 < 8; b2++) vmax = max(vmax, qs[e][b2]);
        bool hit_sat = CHECK_SAT && (sat_all != 0u);
        if (__any_sync(0xFFFFFFFFu, (vmax >= C_thr) || hit_sat)) {
            /* Replay lane-contiguously (coalesced fp32 loads): warp bin idx = r * 32 + lane belongs to lane idx / 8. */
            const int64_t *rbs[4] = {rb0, rb1, rb2, rb3};
            const int64_t *bos[4] = {bo0, bo1, bo2, bo3};
            const int32_t kw = k_blk + 8 * (tid & ~31);
            const int lane = tid & 31;
            #pragma unroll
            for (int e = 0; e < 4; e++) {
                uint32_t cm = 0u;
                #pragma unroll
                for (int b = 0; b < 8; b++) cm |= ((qs[e][b] >= C_thr) || hit_sat) ? (1u << b) : 0u;
                if (!__any_sync(0xFFFFFFFFu, cm != 0u)) continue;
                const int64_t *rb = rbs[e];
                const int64_t *bo = bos[e];
                for (int r = 0; r < 8; r++) {
                    const int idx = r * 32 + lane;
                    const bool cand = (__shfl_sync(0xFFFFFFFFu, cm, idx >> 3) >> (idx & 7)) & 1u;
                    const int64_t kk = (int64_t)(kw + idx);
                    float sf = 0.0f;
                    if (cand) {
                        for (int32_t m = 0; m < M_act; m++) sf += __ldg(sp_f32 + rb[m] + bo[m] + kk);
                    }
                    id_emit_warp(cand && (sf >= thr), cls_base + c0 + e, kw + idx, sf, d_nsurv, d_surv, max_surv);
                }
            }
        }
    } else {
        if (k0 >= nk0 && k0 >= nk1 && k0 >= nk2 && k0 >= nk3) return;
        for (int u = 0; u < 8; u++) {
            int32_t k = k0 + u * 128;
            for (int e = 0; e < 4; e++) {
                int32_t ci = c0 + e;
                if (ci >= n_cls || k >= cls[ci].nk_col) continue;
                const int64_t *rb = row_base + (size_t)ci * (size_t)M_act;
                const int64_t *bo = boff + (size_t)ci * (size_t)M_act;
                float s = 0.0f;
                if (k >= klo_arr[ci] && k < khi_arr[ci]) {
                    for (int32_t m = 0; m < M_act; m++) s += __ldg(sp_f32 + rb[m] + bo[m] + (int64_t)k);
                } else {
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t j = bo[m] + (int64_t)k;
                        int64_t orig_idx = j;
                        if (q0_deint > 1) {
                            int32_t r = (int32_t)(((size_t)rb[m] / sub_stride_deint) % (size_t)q0_deint);
                            orig_idx = (int64_t)r + j * (int64_t)q0_deint;
                        }
                        if ((uint64_t)orig_idx < (uint64_t)row_len) s += __ldg(sp_f32 + rb[m] + j);
                    }
                }
                id_emit_warp(s >= thr, cls_base + ci, k, s, d_nsurv, d_surv, max_surv);
            }
        }
    }
}

/* ---- kernel 1c: integer-strided (q0 > 1) 4-classes x 2-k fused sliding sum with smem offsets (N4 sc_bcc!)
 * Grid layout: blockIdx.x = class_group (varies fastest!), blockIdx.y = k_blk (512-bin frequency tile).
 * 4x2 avoids register spilling on strided loads while preserving L2 tile sharing via swap_xy! ------------------ */
template <typename SpT>
__global__
void k_incoh_slide_strided4(const SpT *__restrict__ sp_data, int64_t row_len,
                            const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls, int32_t M_act,
                            int32_t q0_stride, int swap_xy, int32_t cls_base,
                            const int64_t *__restrict__ row_base, const int64_t *__restrict__ boff,
                            const int32_t *__restrict__ klo_arr, const int32_t *__restrict__ khi_arr,
                            float thr, float fp16_centre, int32_t *__restrict__ d_nsurv,
                            vn_id_surv_gpu_t *__restrict__ d_surv, int32_t max_surv) {
    __shared__ const SpT *sh_ptr[4][64];
    const int tid = (int)threadIdx.x;
    const int32_t c0 = 4 * (int32_t)(swap_xy ? blockIdx.x : blockIdx.y);
    const int32_t k_blk = (int32_t)(swap_xy ? blockIdx.y : blockIdx.x) * 512;
    const int32_t k0 = k_blk + tid;
    const int32_t k1 = k0 + 256;

    const int32_t c1 = c0 + 1, c2 = c0 + 2, c3 = c0 + 3;
    const int32_t nk0 = (c0 < n_cls) ? cls[c0].nk_col : 0;
    const int32_t nk1 = (c1 < n_cls) ? cls[c1].nk_col : 0;
    const int32_t nk2 = (c2 < n_cls) ? cls[c2].nk_col : 0;
    const int32_t nk3 = (c3 < n_cls) ? cls[c3].nk_col : 0;

    const float bias = (float)M_act * fp16_centre;
    const float thr_c = thr - bias;
    const int blk_full4 = (c3 < n_cls) &&
                          (k_blk >= klo_arr[c0] && k_blk + 511 < khi_arr[c0]) &&
                          (k_blk >= klo_arr[c1] && k_blk + 511 < khi_arr[c1]) &&
                          (k_blk >= klo_arr[c2] && k_blk + 511 < khi_arr[c2]) &&
                          (k_blk >= klo_arr[c3] && k_blk + 511 < khi_arr[c3]);

    if (blk_full4) {
        const int64_t *rb0 = row_base + (size_t)c0 * (size_t)M_act;
        const int64_t *rb1 = row_base + (size_t)c1 * (size_t)M_act;
        const int64_t *rb2 = row_base + (size_t)c2 * (size_t)M_act;
        const int64_t *rb3 = row_base + (size_t)c3 * (size_t)M_act;
        const int64_t *bo0 = boff + (size_t)c0 * (size_t)M_act;
        const int64_t *bo1 = boff + (size_t)c1 * (size_t)M_act;
        const int64_t *bo2 = boff + (size_t)c2 * (size_t)M_act;
        const int64_t *bo3 = boff + (size_t)c3 * (size_t)M_act;

        const int64_t kblk_q = (int64_t)k_blk * (int64_t)q0_stride;
        const int32_t tq = tid * q0_stride;
        const int32_t dq = 256 * q0_stride;
        float s0a = 0.0f, s1a = 0.0f, s2a = 0.0f, s3a = 0.0f;
        float s0b = 0.0f, s1b = 0.0f, s2b = 0.0f, s3b = 0.0f;

        if (M_act <= 64) {
            int32_t e = tid >> 6;
            int32_t j = tid & 63;
            if (j < M_act) {
                const int64_t *rb = (e == 0) ? rb0 : ((e == 1) ? rb1 : ((e == 2) ? rb2 : rb3));
                const int64_t *bo = (e == 0) ? bo0 : ((e == 1) ? bo1 : ((e == 2) ? bo2 : bo3));
                sh_ptr[e][j] = sp_data + (rb[j] + bo[j] + kblk_q);
            }
            __syncthreads();
            #pragma unroll 4
            for (int32_t m = 0; m < M_act; m++) {
                const SpT *p0 = sh_ptr[0][m] + tq, *p1 = sh_ptr[1][m] + tq;
                const SpT *p2 = sh_ptr[2][m] + tq, *p3 = sh_ptr[3][m] + tq;
                s0a += id_ldg(p0);      s1a += id_ldg(p1);      s2a += id_ldg(p2);      s3a += id_ldg(p3);
                s0b += id_ldg(p0 + dq); s1b += id_ldg(p1 + dq); s2b += id_ldg(p2 + dq); s3b += id_ldg(p3 + dq);
            }
        } else {
            for (int32_t m0 = 0; m0 < M_act; m0 += 64) {
                int32_t n_cur = (M_act - m0 < 64) ? (M_act - m0) : 64;
                int32_t e = tid >> 6;
                int32_t j = tid & 63;
                if (j < n_cur) {
                    int32_t m = m0 + j;
                    const int64_t *rb = (e == 0) ? rb0 : ((e == 1) ? rb1 : ((e == 2) ? rb2 : rb3));
                    const int64_t *bo = (e == 0) ? bo0 : ((e == 1) ? bo1 : ((e == 2) ? bo2 : bo3));
                    sh_ptr[e][j] = sp_data + (rb[m] + bo[m] + kblk_q);
                }
                __syncthreads();
                #pragma unroll 4
                for (int32_t j = 0; j < n_cur; j++) {
                    const SpT *p0 = sh_ptr[0][j] + tq, *p1 = sh_ptr[1][j] + tq;
                    const SpT *p2 = sh_ptr[2][j] + tq, *p3 = sh_ptr[3][j] + tq;
                    s0a += id_ldg(p0);      s1a += id_ldg(p1);      s2a += id_ldg(p2);      s3a += id_ldg(p3);
                    s0b += id_ldg(p0 + dq); s1b += id_ldg(p1 + dq); s2b += id_ldg(p2 + dq); s3b += id_ldg(p3 + dq);
                }
                __syncthreads();
            }
        }
        float vmax = fmaxf(fmaxf(fmaxf(s0a, s1a), fmaxf(s2a, s3a)),
                           fmaxf(fmaxf(s0b, s1b), fmaxf(s2b, s3b)));
        if (__any_sync(0xFFFFFFFFu, vmax >= thr_c)) {
            int32_t e0 = cls_base + c0, e1 = cls_base + c1, e2 = cls_base + c2, e3 = cls_base + c3;
            id_emit_warp(s0a >= thr_c, e0, k0, s0a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1a >= thr_c, e1, k0, s1a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2a >= thr_c, e2, k0, s2a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3a >= thr_c, e3, k0, s3a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s0b >= thr_c, e0, k1, s0b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1b >= thr_c, e1, k1, s1b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2b >= thr_c, e2, k1, s2b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3b >= thr_c, e3, k1, s3b + bias, d_nsurv, d_surv, max_surv);
        }
    } else {
        if (k0 >= nk0 && k0 >= nk1 && k0 >= nk2 && k0 >= nk3) return;
        for (int u = 0; u < 2; u++) {
            int32_t k = k0 + u * 256;
            int64_t kq = (int64_t)k * (int64_t)q0_stride;
            for (int e = 0; e < 4; e++) {
                int32_t ci = c0 + e;
                if (ci >= n_cls || k >= cls[ci].nk_col) continue;
                const int64_t *rb = row_base + (size_t)ci * (size_t)M_act;
                const int64_t *bo = boff + (size_t)ci * (size_t)M_act;
                float s = 0.0f;
                if (k >= klo_arr[ci] && k < khi_arr[ci]) {
                    for (int32_t m = 0; m < M_act; m++) s += id_ldg(sp_data + rb[m] + bo[m] + kq);
                    s += bias;
                } else {
                    int32_t hit = 0;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = bo[m] + kq;
                        if ((uint64_t)idx < (uint64_t)row_len) { s += id_ldg(sp_data + rb[m] + idx); hit++; }
                    }
                    s += (float)hit * fp16_centre;
                }
                id_emit_warp(s >= thr, cls_base + ci, k, s, d_nsurv, d_surv, max_surv);
            }
        }
    }
}

/* ---- kernel 1d: general fractional-stride (e.g. 1.08 bins at b1e20/b1e22) fixed-point carry sliding sum --------- */
__global__ void k_incoh_prep_frac(const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls,
                                  const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                  vn_id_col_lk_t lk, size_t seg_stride, size_t sp_stride,
                                  int64_t row_len, int32_t pad_bins, double inv_df, double f_step_bins_unit,
                                  uint2 *__restrict__ meta_out, int64_t *__restrict__ rb_out,
                                  double *__restrict__ xbase_out,
                                  int32_t *__restrict__ klo_out, int32_t *__restrict__ khi_out) {
    int32_t c = (int32_t)blockIdx.x;
    if (c >= n_cls) return;
    const vn_id_cls_desc_t C = cls[c];
    const double step = (double)C.c0_step * f_step_bins_unit;
    int32_t loc_klo = 0, loc_khi = C.nk_col;
    for (int32_t m = threadIdx.x; m < M_act; m += blockDim.x) {
        const vn_id_act_seg_t S = aseg[m];
        double t = S.t_mid;
        int32_t ci = id_col_find_seg(&lk, S.col_fd_u, C.fd + C.fdd * t, C.fdd);
        double nu0 = fma(0.5 * t * t, C.fdd, fma(t, C.fd, C.f0));
        int64_t rb = (int64_t)((size_t)S.s * seg_stride + (size_t)ci * sp_stride);
        double xb = nu0 * inv_df - S.u_s + 0.5 - (double)(S.k0 - (int64_t)pad_bins);
        int64_t xi = (int64_t)floor(xb);
        uint64_t qf = (uint64_t)llround((xb - (double)xi) * 4294967296.0);
        if (qf >= 4294967296ULL) { xi += 1; qf = 0; }

        size_t off = (size_t)c * (size_t)M_act + (size_t)m;
        meta_out[off] = make_uint2((uint32_t)(int32_t)(rb + xi), (uint32_t)qf);
        rb_out[off] = rb;
        xbase_out[off] = xb;

        if (step > 0.0 && C.nk_col > 0) {
            if (xb < 1.0) {
                int64_t lo_m = (int64_t)ceil((1.0 - xb) / step);
                if (lo_m > loc_klo) loc_klo = (lo_m > C.nk_col) ? C.nk_col : (int32_t)lo_m;
            }
            if (xb + (double)(C.nk_col - 1) * step >= (double)(row_len - 1)) {
                int64_t hi_m = (int64_t)floor(((double)(row_len - 1) - xb) / step);
                if (hi_m < loc_khi) loc_khi = (hi_m < 0) ? 0 : (int32_t)hi_m;
            }
        } else {
            loc_klo = C.nk_col;
            loc_khi = 0;
        }
    }
    __shared__ int32_t sh_lo[128], sh_hi[128];
    int tid = threadIdx.x;
    sh_lo[tid] = loc_klo;
    sh_hi[tid] = loc_khi;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (tid < off) {
            if (sh_lo[tid + off] > sh_lo[tid]) sh_lo[tid] = sh_lo[tid + off];
            if (sh_hi[tid + off] < sh_hi[tid]) sh_hi[tid] = sh_hi[tid + off];
        }
        __syncthreads();
    }
    if (tid == 0) {
        int32_t lo = sh_lo[0], hi = sh_hi[0];
        if (hi < lo) hi = lo;
        klo_out[c] = lo;
        khi_out[c] = hi;
    }
}

template <typename SpT>
__global__ __launch_bounds__(256, 4)
void k_incoh_slide_frac4(const SpT *__restrict__ sp_data, int64_t row_len,
                         const vn_id_cls_desc_t *__restrict__ cls, int32_t n_cls, int32_t M_act,
                         double f_step_bins_unit, int32_t use_i32_fast,
                         const uint2 *__restrict__ meta,
                         const int64_t *__restrict__ row_base, const double *__restrict__ xbase,
                         const int32_t *__restrict__ klo_arr, const int32_t *__restrict__ khi_arr,
                         float thr, float fp16_centre, int32_t *__restrict__ d_nsurv,
                         vn_id_surv_gpu_t *__restrict__ d_surv, int32_t max_surv) {
    /* L2-blocked grid: blockIdx.x = c_group (4 classes), blockIdx.y = k_tile (512 bins, 2 bins/thread).
       All classes at the same k_tile run concurrently on SMs, sharing the ~100 KiB slice of sp_data in L2! */
    __shared__ uint2 sh_meta[4][128];
    const int32_t c0 = 4 * (int32_t)blockIdx.x;
    const int32_t c1 = c0 + 1, c2 = c0 + 2, c3 = c0 + 3;
    const int32_t tid = (int32_t)threadIdx.x;
    const int use_sh = (use_i32_fast && c3 < n_cls && M_act <= 128) ? 1 : 0;

    if (use_sh) {
        const int32_t total_m = 4 * M_act;
        for (int32_t idx = tid; idx < total_m; idx += 256) {
            int32_t e = idx / M_act;
            int32_t m = idx - e * M_act;
            sh_meta[e][m] = __ldg(meta + (size_t)(c0 + e) * (size_t)M_act + (size_t)m);
        }
        __syncthreads();
    }

    const int32_t k_base = (int32_t)blockIdx.y * 512 + tid;
    const int32_t k0 = k_base;
    const int32_t k1 = k_base + 256;

    const int32_t nk0 = (c0 < n_cls) ? cls[c0].nk_col : 0;
    const int32_t nk1 = (c1 < n_cls) ? cls[c1].nk_col : 0;
    const int32_t nk2 = (c2 < n_cls) ? cls[c2].nk_col : 0;
    const int32_t nk3 = (c3 < n_cls) ? cls[c3].nk_col : 0;
    if (k0 >= nk0 && k0 >= nk1 && k0 >= nk2 && k0 >= nk3) return;

    const int same_step4 = (c3 < n_cls) &&
                           (cls[c0].c0_step == cls[c1].c0_step) &&
                           (cls[c0].c0_step == cls[c2].c0_step) &&
                           (cls[c0].c0_step == cls[c3].c0_step);
    const int32_t klo_max = (c3 < n_cls) ? max(max(klo_arr[c0], klo_arr[c1]), max(klo_arr[c2], klo_arr[c3])) : 1;
    const int32_t khi_min = (c3 < n_cls) ? min(min(khi_arr[c0], khi_arr[c1]), min(khi_arr[c2], khi_arr[c3])) : 0;

    const float bias = (float)M_act * fp16_centre;
    const float thr_c = thr - bias;
    if (use_i32_fast && same_step4 && k0 >= klo_max && k1 < khi_min) {
        /* 8-ILP interior fast path: 4 classes x 2 bins per thread, sharing sh_meta broadcast! */
        const double step = (double)cls[c0].c0_step * f_step_bins_unit;
        double kf0 = (double)k0 * step;
        int32_t kf0_int = (int32_t)floor(kf0);
        uint64_t qk0 = (uint64_t)llround((kf0 - (double)kf0_int) * 4294967296.0);
        if (qk0 >= 4294967296ULL) { kf0_int += 1; qk0 = 0; }
        const uint32_t kf0_frac = (uint32_t)qk0;

        double kf1 = (double)k1 * step;
        int32_t kf1_int = (int32_t)floor(kf1);
        uint64_t qk1 = (uint64_t)llround((kf1 - (double)kf1_int) * 4294967296.0);
        if (qk1 >= 4294967296ULL) { kf1_int += 1; qk1 = 0; }
        const uint32_t kf1_frac = (uint32_t)qk1;

        float s0a = 0.0f, s1a = 0.0f, s2a = 0.0f, s3a = 0.0f;
        float s0b = 0.0f, s1b = 0.0f, s2b = 0.0f, s3b = 0.0f;
        if (use_sh) {
            #pragma unroll 4
            for (int32_t m = 0; m < M_act; m++) {
                uint2 p0 = sh_meta[0][m];
                uint2 p1 = sh_meta[1][m];
                uint2 p2 = sh_meta[2][m];
                uint2 p3 = sh_meta[3][m];
                int32_t i0a = (int32_t)p0.x + kf0_int + (int32_t)((uint32_t)(p0.y + kf0_frac) < kf0_frac);
                int32_t i1a = (int32_t)p1.x + kf0_int + (int32_t)((uint32_t)(p1.y + kf0_frac) < kf0_frac);
                int32_t i2a = (int32_t)p2.x + kf0_int + (int32_t)((uint32_t)(p2.y + kf0_frac) < kf0_frac);
                int32_t i3a = (int32_t)p3.x + kf0_int + (int32_t)((uint32_t)(p3.y + kf0_frac) < kf0_frac);
                int32_t i0b = (int32_t)p0.x + kf1_int + (int32_t)((uint32_t)(p0.y + kf1_frac) < kf1_frac);
                int32_t i1b = (int32_t)p1.x + kf1_int + (int32_t)((uint32_t)(p1.y + kf1_frac) < kf1_frac);
                int32_t i2b = (int32_t)p2.x + kf1_int + (int32_t)((uint32_t)(p2.y + kf1_frac) < kf1_frac);
                int32_t i3b = (int32_t)p3.x + kf1_int + (int32_t)((uint32_t)(p3.y + kf1_frac) < kf1_frac);
                s0a += id_ldg(sp_data + (uint32_t)i0a);
                s1a += id_ldg(sp_data + (uint32_t)i1a);
                s2a += id_ldg(sp_data + (uint32_t)i2a);
                s3a += id_ldg(sp_data + (uint32_t)i3a);
                s0b += id_ldg(sp_data + (uint32_t)i0b);
                s1b += id_ldg(sp_data + (uint32_t)i1b);
                s2b += id_ldg(sp_data + (uint32_t)i2b);
                s3b += id_ldg(sp_data + (uint32_t)i3b);
            }
        } else {
            const uint2 *m0 = meta + (size_t)c0 * (size_t)M_act;
            const uint2 *m1 = meta + (size_t)c1 * (size_t)M_act;
            const uint2 *m2 = meta + (size_t)c2 * (size_t)M_act;
            const uint2 *m3 = meta + (size_t)c3 * (size_t)M_act;
            #pragma unroll 2
            for (int32_t m = 0; m < M_act; m++) {
                uint2 p0 = __ldg(m0 + m), p1 = __ldg(m1 + m), p2 = __ldg(m2 + m), p3 = __ldg(m3 + m);
                int32_t i0a = (int32_t)p0.x + kf0_int + (int32_t)((uint32_t)(p0.y + kf0_frac) < kf0_frac);
                int32_t i1a = (int32_t)p1.x + kf0_int + (int32_t)((uint32_t)(p1.y + kf0_frac) < kf0_frac);
                int32_t i2a = (int32_t)p2.x + kf0_int + (int32_t)((uint32_t)(p2.y + kf0_frac) < kf0_frac);
                int32_t i3a = (int32_t)p3.x + kf0_int + (int32_t)((uint32_t)(p3.y + kf0_frac) < kf0_frac);
                int32_t i0b = (int32_t)p0.x + kf1_int + (int32_t)((uint32_t)(p0.y + kf1_frac) < kf1_frac);
                int32_t i1b = (int32_t)p1.x + kf1_int + (int32_t)((uint32_t)(p1.y + kf1_frac) < kf1_frac);
                int32_t i2b = (int32_t)p2.x + kf1_int + (int32_t)((uint32_t)(p2.y + kf1_frac) < kf1_frac);
                int32_t i3b = (int32_t)p3.x + kf1_int + (int32_t)((uint32_t)(p3.y + kf1_frac) < kf1_frac);
                s0a += id_ldg(sp_data + (uint32_t)i0a);
                s1a += id_ldg(sp_data + (uint32_t)i1a);
                s2a += id_ldg(sp_data + (uint32_t)i2a);
                s3a += id_ldg(sp_data + (uint32_t)i3a);
                s0b += id_ldg(sp_data + (uint32_t)i0b);
                s1b += id_ldg(sp_data + (uint32_t)i1b);
                s2b += id_ldg(sp_data + (uint32_t)i2b);
                s3b += id_ldg(sp_data + (uint32_t)i3b);
            }
        }
        float vmax = fmaxf(fmaxf(fmaxf(s0a, s1a), fmaxf(s2a, s3a)),
                           fmaxf(fmaxf(s0b, s1b), fmaxf(s2b, s3b)));
        if (__any_sync(0xFFFFFFFFu, vmax >= thr_c)) {
            id_emit_warp(s0a >= thr_c, c0, k0, s0a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1a >= thr_c, c1, k0, s1a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2a >= thr_c, c2, k0, s2a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3a >= thr_c, c3, k0, s3a + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s0b >= thr_c, c0, k1, s0b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s1b >= thr_c, c1, k1, s1b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s2b >= thr_c, c2, k1, s2b + bias, d_nsurv, d_surv, max_surv);
            id_emit_warp(s3b >= thr_c, c3, k1, s3b + bias, d_nsurv, d_surv, max_surv);
        }
    } else {
        for (int u = 0; u < 2; u++) {
            int32_t k = (u == 0) ? k0 : k1;
            for (int e = 0; e < 4; e++) {
                int32_t ci = c0 + e;
                if (ci >= n_cls || k >= cls[ci].nk_col) continue;
                double kf = (double)k * (double)cls[ci].c0_step * f_step_bins_unit;
                float s = 0.0f;
                if (use_i32_fast && k >= klo_arr[ci] && k < khi_arr[ci]) {
                    int32_t kf_int = (int32_t)floor(kf);
                    uint64_t qk = (uint64_t)llround((kf - (double)kf_int) * 4294967296.0);
                    if (qk >= 4294967296ULL) { kf_int += 1; qk = 0; }
                    const uint32_t kf_frac = (uint32_t)qk;
                    if (use_sh) {
                        for (int32_t m = 0; m < M_act; m++) {
                            uint2 p = sh_meta[e][m];
                            int32_t idx = (int32_t)p.x + kf_int + (int32_t)((uint32_t)(p.y + kf_frac) < kf_frac);
                            s += id_ldg(sp_data + (uint32_t)idx);
                        }
                    } else {
                        const uint2 *mc = meta + (size_t)ci * (size_t)M_act;
                        for (int32_t m = 0; m < M_act; m++) {
                            uint2 p = __ldg(mc + m);
                            int32_t idx = (int32_t)p.x + kf_int + (int32_t)((uint32_t)(p.y + kf_frac) < kf_frac);
                            s += id_ldg(sp_data + (uint32_t)idx);
                        }
                    }
                    s += bias;
                } else {
                    const int64_t *rb = row_base + (size_t)ci * (size_t)M_act;
                    const double *xb = xbase + (size_t)ci * (size_t)M_act;
                    int32_t hit = 0;
                    for (int32_t m = 0; m < M_act; m++) {
                        int64_t idx = (int64_t)floor(xb[m] + kf);
                        if ((uint64_t)idx < (uint64_t)row_len) { s += id_ldg(sp_data + rb[m] + idx); hit++; }
                    }
                    s += (float)hit * fp16_centre;
                }
                id_emit_warp(s >= thr, ci, k, s, d_nsurv, d_surv, max_surv);
            }
        }
    }
}

/* ---- kernels 1e/1f: GPU canonical sort + chunked SoA materialization of stage-0 survivors (eliminates 45M-item host permute!) ---- */
__global__ void k_id_add_coff(vn_id_surv_gpu_t *__restrict__ s, int32_t n, int32_t c_off) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i < n) s[i].cls_idx += c_off;
}

__global__ void k_id_surv_sort_keys(const vn_id_surv_gpu_t *__restrict__ raw, const vn_id_cls_desc_t *__restrict__ cls,
                                    int32_t n, int64_t lo0, int64_t lo1, int64_t lo2, int64_t lo3,
                                    int sh0, int sh1, int sh2, uint64_t *__restrict__ k_out, int32_t *__restrict__ v_out) {
    int32_t i = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (i >= n) return;
    vn_id_surv_gpu_t r = raw[i];
    const vn_id_cls_desc_t C = cls[r.cls_idx];
    int64_t c0 = (int64_t)C.c0_lo + (int64_t)r.k * (int64_t)C.c0_step;
    uint64_t key = ((uint64_t)(c0 - lo0) << sh0) |
                   ((uint64_t)((int64_t)C.c1 - lo1) << sh1) |
                   ((uint64_t)((int64_t)C.c2 - lo2) << sh2) |
                   (uint64_t)((int64_t)C.c3 - lo3);
    k_out[i] = key;
    v_out[i] = i;
}

__global__ void k_id_materialize_soa(const vn_id_surv_gpu_t *__restrict__ raw, const vn_id_cls_desc_t *__restrict__ cls,
                                     const int32_t *__restrict__ ord, int32_t off, int32_t cn, double gen00,
                                     int32_t *__restrict__ c0_out, int32_t *__restrict__ c1_out,
                                     int32_t *__restrict__ c2_out, int32_t *__restrict__ c3_out,
                                     double *__restrict__ l0_out, double *__restrict__ l1_out,
                                     double *__restrict__ l2_out, float *__restrict__ st_out) {
    int32_t j = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (j >= cn) return;
    vn_id_surv_gpu_t r = raw[ord[off + j]];
    const vn_id_cls_desc_t C = cls[r.cls_idx];
    int32_t kc = r.k * C.c0_step;
    c0_out[j] = C.c0_lo + kc;
    c1_out[j] = C.c1;
    c2_out[j] = C.c2;
    c3_out[j] = C.c3;
    l0_out[j] = C.f0 + (double)kc * gen00;
    l1_out[j] = C.fd;
    l2_out[j] = C.fdd;
    st_out[j] = r.stat;
}

/* ---- kernel 2a: build locality sort key (fd_order << 32 | f_bin_u32) for child gather sorting ------------------- */
__device__ __forceinline__ uint32_t float_order_u32(float x) {
    uint32_t u = __float_as_uint(x);
    return (u & 0x80000000u) ? ~u : (u ^ 0x80000000u);
}

__global__ void k_incoh_child_keys(const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                   int64_t n_tpl, double inv_df, int64_t k0_ref, int32_t pad_bins,
                                   uint64_t *__restrict__ keys_out, int32_t *__restrict__ idx_out) {
    int64_t i = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (i >= n_tpl) return;
    uint32_t hi = lam_fd ? float_order_u32((float)lam_fd[i]) : 0u;
    int64_t b = (int64_t)floor(lam_f[i] * inv_df + 0.5) - k0_ref + (int64_t)pad_bins;
    uint32_t lo = (b < 0) ? 0u : ((b > 0x7fffffffLL) ? 0x7fffffffu : (uint32_t)b);
    keys_out[i] = ((uint64_t)hi << 32) | (uint64_t)lo;
    idx_out[i] = (int32_t)i;
}

/* ---- kernel 2a-1blk: 1-block CUB sort (<=8192 templates) for coalesced child gather! ---------------------------- */
template <int BLOCK_THREADS, int ITEMS>
__global__ void k_incoh_child_block_sort(const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                         int32_t n_tpl, double inv_df, int64_t k0_ref, int32_t pad_bins,
                                         int32_t *__restrict__ perm_out) {
    typedef cub::BlockRadixSort<uint32_t, BLOCK_THREADS, ITEMS, int32_t> BlockSort;
    __shared__ typename BlockSort::TempStorage temp_storage;
    uint32_t keys[ITEMS];
    int32_t vals[ITEMS];
    const int tid = (int)threadIdx.x;
    #pragma unroll
    for (int i = 0; i < ITEMS; i++) {
        int32_t idx = tid * ITEMS + i;
        if (idx < n_tpl) {
            int64_t b = (int64_t)floor(lam_f[idx] * inv_df + 0.5) - k0_ref + (int64_t)pad_bins;
            uint32_t lo = (b < 0) ? 0u : ((b > 0x7fffffffLL) ? 0x7fffffffu : (uint32_t)b);
            if (lam_fd) {
                uint32_t hi = float_order_u32((float)lam_fd[idx]);
                keys[i] = (hi & 0xFFF00000u) | (lo & 0x000FFFFFu);
            } else {
                keys[i] = lo;
            }
            vals[i] = idx;
        } else {
            keys[i] = 0xffffffffu;
            vals[i] = -1;
        }
    }
    BlockSort(temp_storage).Sort(keys, vals);
    #pragma unroll
    for (int i = 0; i < ITEMS; i++) {
        int32_t pos = tid * ITEMS + i;
        if (pos < n_tpl) perm_out[pos] = vals[i];
    }
}

/* ---- kernel 2b-fast: zero-fp64-loop 32.32 fixed-point / constant-bin sorted child gather (2D chunked) ----------- */
template <typename SpT>
__global__ __launch_bounds__(128, 10)
void k_incoh_child_gather_fast_2d(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                                  int64_t row_len, int32_t pad_bins, double inv_df,
                                  const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                  int32_t n_chunks, double h_glob, int32_t all_k0_eq, int32_t all_u_zero,
                                  int64_t k0_0, int32_t all_cont_s, int32_t s_start0,
                                  vn_id_col_lk_t lk,
                                  const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                  double fd_const, const int32_t *__restrict__ perm,
                                  int64_t n_tpl, float fp16_centre, float *__restrict__ stat_out) {
    const int64_t pos = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const int32_t ch = (int32_t)blockIdx.y;
    if (pos >= n_tpl || ch >= n_chunks) return;
    const int32_t m0 = (ch * M_act) / n_chunks;
    const int32_t m1 = ((ch + 1) * M_act) / n_chunks;
    if (m0 >= m1) return;

    const int32_t orig = perm ? perm[pos] : (int32_t)pos;
    const double f = lam_f[orig];
    const double fd = lam_fd ? lam_fd[orig] : fd_const;
    const int32_t ci = (lk.n_col <= 1) ? 0 : id_col_find(&lk, fd, 0.0);
    const SpT *col_base = sp_data + (size_t)ci * sp_stride;

    float sum = 0.0f;
    int32_t hit = 0;
    if (fd == 0.0 && all_k0_eq && all_u_zero && all_cont_s) {
        const int64_t b = (int64_t)floor(f * inv_df + 0.5) - k0_0 + (int64_t)pad_bins;
        if ((uint64_t)b < (uint64_t)row_len) {
            const SpT *p = col_base + (size_t)(s_start0 + m0) * seg_stride + (size_t)b;
            int32_t rem = m1 - m0;
            hit = rem;
            int32_t i = 0;
            for (; i + 4 <= rem; i += 4) {
                float v0 = id_ldg(p);
                float v1 = id_ldg(p + seg_stride);
                float v2 = id_ldg(p + 2u * seg_stride);
                float v3 = id_ldg(p + 3u * seg_stride);
                p += 4u * seg_stride;
                sum += (v0 + v1) + (v2 + v3);
            }
            for (; i < rem; i++) {
                sum += id_ldg(p);
                p += seg_stride;
            }
        }
    } else {
        const int64_t k0_anc = aseg[m0].k0;
        const double x0_rel = fma(aseg[m0].t_mid, fd, f) * inv_df - (double)k0_anc;
        const double dx1 = fd * h_glob * inv_df;
        const int use_fp = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7) ? 1 : 0;
        int64_t x_fp = use_fp ? (int64_t)llround(x0_rel * 4294967296.0) : 0;
        const int64_t dx1_fp = use_fp ? (int64_t)llround(dx1 * 4294967296.0) : 0;

        for (int32_t m = m0; m < m1; m++) {
            const vn_id_act_seg_t S = aseg[m];
            int64_t idx;
            if (use_fp) {
                int64_t hmu = all_u_zero ? 2147483648LL : (int64_t)llround((0.5 - S.u_s) * 4294967296.0);
                int64_t v = x_fp + hmu;
                if (((uint32_t)(v + 256LL)) < 512u) {
                    double nu = fma(S.t_mid, fd, f);
                    idx = (int64_t)floor(nu * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
                } else {
                    idx = (v >> 32) + (k0_anc - S.k0) + (int64_t)pad_bins;
                }
                x_fp += dx1_fp;
            } else {
                double nu = fma(S.t_mid, fd, f);
                idx = (int64_t)floor(nu * inv_df - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
            }
            if ((uint64_t)idx < (uint64_t)row_len) {
                sum += id_ldg(col_base + (size_t)S.s * seg_stride + (size_t)idx);
                hit++;
            }
        }
    }
    sum += (float)hit * fp16_centre;
    if (n_chunks == 1) stat_out[orig] = sum;
    else atomicAdd(stat_out + orig, sum);
}

/* Exact-guarded fp32 bin & column lookup for INCOH_DIRECT child gathers (0 fp64 in 99.9%+ of segs, bit-exact). */
__device__ __forceinline__ int64_t id_bin_fast(const vn_id_act_seg_t &S, int64_t k0_anc, int64_t f_int,
                                               float f_frac, float fd_inv_f, float hfdd_inv_f,
                                               double f_inv, double fd_inv, double hfdd_inv, int32_t pad_bins) {
    float tf = S.t_mid_f;
    float df = fmaf(tf, fmaf(tf, hfdd_inv_f, fd_inv_f), f_frac - S.u_s_f + 0.5f);
    float err = 4.0e-6f * (fabsf(tf * fd_inv_f) + fabsf(tf * tf * hfdd_inv_f) + 2.0f);
    if (err < 0.25f) {
        float fl_l = floorf(df - err), fl_h = floorf(df + err);
        if (fl_l == fl_h) {
            return f_int + (int64_t)fl_l + (k0_anc - S.k0) + (int64_t)pad_bins;
        }
    }
    double t = S.t_mid;
    double b_f = fma(t, fma(t, hfdd_inv, fd_inv), f_inv);
    return (int64_t)floor(b_f - S.u_s + 0.5) - S.k0 + (int64_t)pad_bins;
}

__device__ __forceinline__ int32_t id_col_fast(const vn_id_col_lk_t *lk, const vn_id_act_seg_t &S,
                                               int use_fp_col, float col_a, float col_b,
                                               double fd, double fdd) {
    if (use_fp_col) {
        float tf = S.t_mid_f;
        float vc = fmaf(tf, col_b, col_a) - S.col_fd_u_f + 0.5f;
        float cerr = 4.0e-5f * (fabsf(col_a) + fabsf(tf * col_b) + 2.0f);
        if (cerr < 0.25f) {
            float fl_l = floorf(vc - cerr), fl_h = floorf(vc + cerr);
            if (fl_l == fl_h) {
                int32_t ci = (int32_t)fl_l;
                if (ci < 0) ci = 0;
                if (ci >= lk->n_col) ci = lk->n_col - 1;
                return ci;
            }
        }
    }
    return id_col_find_seg(lk, S.col_fd_u, fd + fdd * S.t_mid, fdd);
}

/* ---- kernel 2b-nofdd: hoisted col lookup + zero-fdd 2D/1D gather for gapped non-uniform segments (all_fdd_zero) -- */
template <typename SpT>
__global__ void k_incoh_child_gather_nofdd_2d(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                                              int64_t row_len, int32_t pad_bins, double inv_df,
                                              const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                              int32_t n_chunks, vn_id_col_lk_t lk,
                                              const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                              double fd_const, const int32_t *__restrict__ perm,
                                              int64_t n_tpl, float fp16_centre, float *__restrict__ stat_out) {
    int64_t pos = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int32_t ch = (int32_t)blockIdx.y;
    if (pos >= n_tpl || ch >= n_chunks) return;
    int32_t m0 = (ch * M_act) / n_chunks;
    int32_t m1 = ((ch + 1) * M_act) / n_chunks;
    if (m0 >= m1) return;

    int32_t orig = perm ? perm[pos] : (int32_t)pos;
    double f = lam_f[orig];
    double fd = lam_fd ? lam_fd[orig] : fd_const;
    int32_t ci = (lk.n_col <= 1) ? 0 : id_col_find(&lk, fd, 0.0);
    const SpT *col_base = sp_data + (size_t)ci * sp_stride;
    const double f_inv = f * inv_df;
    const double fd_inv = fd * inv_df;
    const int64_t k0_anc = aseg[m0].k0;
    const double x0_rel = f_inv - (double)k0_anc;
    const double fl0 = floor(x0_rel);
    const int64_t f_int = (int64_t)fl0;
    const float f_frac = (float)(x0_rel - fl0);
    const float fd_inv_f = (float)fd_inv;
    float sum = 0.0f;
    int32_t hit = 0;
    for (int32_t m = m0; m < m1; m++) {
        const vn_id_act_seg_t S = aseg[m];
        int64_t idx = id_bin_fast(S, k0_anc, f_int, f_frac, fd_inv_f, 0.0f, f_inv, fd_inv, 0.0, pad_bins);
        if ((uint64_t)idx < (uint64_t)row_len) {
            sum += id_ldg(col_base + (size_t)S.s * seg_stride + (size_t)idx);
            hit++;
        }
    }
    sum += (float)hit * fp16_centre;
    if (n_chunks == 1) stat_out[orig] = sum;
    else atomicAdd(stat_out + orig, sum);
}

/* ---- kernel 2b: coalesced sorted child gather (1D when n_tpl large, 2D segment-chunked when M_act large) -------- */
template <typename SpT>
__global__ void k_incoh_child_gather_1d(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                                        int64_t row_len, int32_t pad_bins, double inv_df,
                                        const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                                        vn_id_col_lk_t lk,
                                        const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                        const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                                        int64_t n_tpl, float fp16_centre, float *__restrict__ stat_out) {
    int64_t pos = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (pos >= n_tpl) return;
    int32_t orig = perm ? perm[pos] : (int32_t)pos;
    double f = lam_f[orig], fd = lam_fd[orig], fdd = lam_fdd[orig];
    const double f_inv = f * inv_df;
    const double fd_inv = fd * inv_df;
    const double hfdd_inv = 0.5 * fdd * inv_df;
    const int64_t k0_anc = aseg[0].k0;
    const double x0_rel = f_inv - (double)k0_anc;
    const double fl0 = floor(x0_rel);
    const int64_t f_int = (int64_t)fl0;
    const float f_frac = (float)(x0_rel - fl0);
    const float fd_inv_f = (float)fd_inv;
    const float hfdd_inv_f = (float)hfdd_inv;
    const int single_col = (lk.n_col <= 1);
    const int use_fp_col = (!single_col && lk.uniform_1d) ? 1 : 0;
    const float col_a = use_fp_col ? (float)((fd - lk.fd0) * lk.inv_dfd) : 0.0f;
    const float col_b = use_fp_col ? (float)(fdd * lk.inv_dfd) : 0.0f;
    float sum = 0.0f;
    int32_t hit = 0;
    for (int32_t m = 0; m < M_act; m++) {
        const vn_id_act_seg_t S = aseg[m];
        int32_t ci = single_col ? 0 : id_col_fast(&lk, S, use_fp_col, col_a, col_b, fd, fdd);
        int64_t idx = id_bin_fast(S, k0_anc, f_int, f_frac, fd_inv_f, hfdd_inv_f, f_inv, fd_inv, hfdd_inv, pad_bins);
        if ((uint64_t)idx < (uint64_t)row_len) {
            sum += id_ldg(sp_data + (size_t)S.s * seg_stride + (size_t)ci * sp_stride + (size_t)idx);
            hit++;
        }
    }
    stat_out[orig] = sum + (float)hit * fp16_centre;
}

template <typename SpT>
__global__ __launch_bounds__(256, 4)
void k_incoh_child_gather_2d(const SpT *__restrict__ sp_data, size_t seg_stride, size_t sp_stride,
                             int64_t row_len, int32_t pad_bins, double inv_df,
                             const vn_id_act_seg_t *__restrict__ aseg, int32_t M_act,
                             int32_t chunk_sz, vn_id_col_lk_t lk,
                             const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                             const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                             int64_t n_tpl, float fp16_centre, float *__restrict__ stat_out) {
    __shared__ vn_id_act_seg_t sh_seg[64];
    const int tid = (int)threadIdx.x;
    const int64_t pos = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)tid;
    const int32_t m0 = (int32_t)blockIdx.y * chunk_sz;
    int32_t m1 = m0 + chunk_sz;
    if (m1 > M_act) m1 = M_act;
    if (m0 >= m1) return;

    const int valid = (pos < n_tpl) ? 1 : 0;
    const int32_t orig = valid ? (perm ? perm[pos] : (int32_t)pos) : 0;
    const double f = valid ? lam_f[orig] : 0.0;
    const double fd = valid ? lam_fd[orig] : 0.0;
    const double fdd = valid ? lam_fdd[orig] : 0.0;
    const double f_inv = f * inv_df;
    const double fd_inv = fd * inv_df;
    const double hfdd_inv = 0.5 * fdd * inv_df;
    const int64_t k0_anc = aseg[m0].k0;
    const double x0_rel = f_inv - (double)k0_anc;
    const double fl0 = floor(x0_rel);
    const int64_t f_int = (int64_t)fl0;
    const float f_frac = (float)(x0_rel - fl0);
    const float fd_inv_f = (float)fd_inv;
    const float hfdd_inv_f = (float)hfdd_inv;
    const int single_col = (lk.n_col <= 1);
    const int use_fp_col = (!single_col && lk.uniform_1d) ? 1 : 0;
    const float col_a = use_fp_col ? (float)((fd - lk.fd0) * lk.inv_dfd) : 0.0f;
    const float col_b = use_fp_col ? (float)(fdd * lk.inv_dfd) : 0.0f;
    float sum = 0.0f;
    int32_t hit = 0;

    for (int32_t mb = m0; mb < m1; mb += 64) {
        int32_t n_cur = (m1 - mb < 64) ? (m1 - mb) : 64;
        if (tid < n_cur) sh_seg[tid] = aseg[mb + tid];
        __syncthreads();
        if (valid) {
            if (single_col) {
                for (int32_t j = 0; j < n_cur; j++) {
                    const vn_id_act_seg_t S = sh_seg[j];
                    int64_t idx = id_bin_fast(S, k0_anc, f_int, f_frac, fd_inv_f, hfdd_inv_f, f_inv, fd_inv, hfdd_inv, pad_bins);
                    if ((uint64_t)idx < (uint64_t)row_len) {
                        sum += id_ldg(sp_data + (size_t)S.s * seg_stride + (size_t)idx);
                        hit++;
                    }
                }
            } else {
                for (int32_t j = 0; j < n_cur; j++) {
                    const vn_id_act_seg_t S = sh_seg[j];
                    int32_t ci = id_col_fast(&lk, S, use_fp_col, col_a, col_b, fd, fdd);
                    int64_t idx = id_bin_fast(S, k0_anc, f_int, f_frac, fd_inv_f, hfdd_inv_f, f_inv, fd_inv, hfdd_inv, pad_bins);
                    if ((uint64_t)idx < (uint64_t)row_len) {
                        sum += id_ldg(sp_data + (size_t)S.s * seg_stride + (size_t)ci * sp_stride + (size_t)idx);
                        hit++;
                    }
                }
            }
        }
        __syncthreads();
    }
    if (valid) atomicAdd(stat_out + orig, sum + (float)hit * fp16_centre);
}

/* ---- host helpers ----------------------------------------------------------------------------------------------- */
static inline vn_status id_column(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                  const int32_t c_rest[3], int32_t *c0_lo, int32_t *c0_hi, int32_t *c0_step) {
    if (box && tile) return vn_bank_column(bank, box, tile, c_rest, c0_lo, c0_hi, c0_step);
    int32_t step = (bank->kind == VN_BANK_A3STAR || bank->kind == VN_BANK_A2STAR) ? 2 : 1;
    *c0_step = step;
    int32_t lo = bank->lo[0], hi = bank->hi[0] - 1;
    if (bank->kind == VN_BANK_A3STAR && ((c_rest[0] & 1) != (c_rest[1] & 1))) {
        *c0_lo = 1; *c0_hi = 0; return VN_OK;
    }
    if (step == 2) {
        int p = c_rest[0] & 1;
        if ((lo & 1) != p) lo++;
        if ((hi & 1) != p) hi--;
    }
    *c0_lo = lo; *c0_hi = hi;
    return VN_OK;
}

static void id_init_col_lk(vn_id_col_lk_t *lk, const vn_segspectra *sp, double *d_col_fd, double *d_col_fdd) {
    memset(lk, 0, sizeof *lk);
    lk->n_col = sp->n_col;
    lk->has_col_shift = (sp->col_fd_u != NULL) ? 1 : 0;
    lk->col_dfd = sp->col_dfd;
    lk->col_fd = d_col_fd;
    lk->col_fdd = d_col_fdd;
    if (sp->n_col <= 1 || !sp->col_fd) { lk->uniform_1d = 1; return; }
    int has_fdd = 0;
    if (sp->col_fdd) {
        for (int32_t c = 1; c < sp->n_col; c++)
            if (sp->col_fdd[c] != sp->col_fdd[0]) { has_fdd = 1; break; }
    }
    if (!has_fdd) {
        double d0 = sp->col_fd[1] - sp->col_fd[0];
        if (d0 != 0.0) {
            int ok = 1;
            double tol = fabs(d0) * 1.0e-6 + 1.0e-30;
            for (int32_t c = 2; c < sp->n_col; c++) {
                if (fabs(sp->col_fd[c] - (sp->col_fd[0] + (double)c * d0)) > tol) { ok = 0; break; }
            }
            if (ok) {
                lk->uniform_1d = 1;
                lk->fd0 = sp->col_fd[0];
                lk->inv_dfd = 1.0 / d0;
                return;
            }
        }
    }
    double fd_lo = sp->col_fd[0], fd_hi = sp->col_fd[0];
    double fdd_lo = sp->col_fdd ? sp->col_fdd[0] : 0.0, fdd_hi = fdd_lo;
    for (int32_t c = 1; c < sp->n_col; c++) {
        if (sp->col_fd[c] < fd_lo) fd_lo = sp->col_fd[c];
        if (sp->col_fd[c] > fd_hi) fd_hi = sp->col_fd[c];
        if (sp->col_fdd) {
            if (sp->col_fdd[c] < fdd_lo) fdd_lo = sp->col_fdd[c];
            if (sp->col_fdd[c] > fdd_hi) fdd_hi = sp->col_fdd[c];
        }
    }
    lk->inv_scale_fd = (fd_hi > fd_lo) ? 1.0 / (fd_hi - fd_lo) : 1.0;
    lk->inv_scale_fdd = (fdd_hi > fdd_lo) ? 1.0 / (fdd_hi - fdd_lo) : 1.0;
}

typedef struct {
    int32_t c[VN_NDIM];
    double lam[VN_NPHYS];
    float stat;
} id_host_surv_t;

static int cmp_id_host_surv(const void *pa, const void *pb) {
    const id_host_surv_t *a = (const id_host_surv_t *)pa, *b = (const id_host_surv_t *)pb;
    for (int d = 0; d < VN_NDIM; d++) {
        if (a->c[d] < b->c[d]) return -1;
        if (a->c[d] > b->c[d]) return 1;
    }
    return 0;
}

/* Cached segment/column metadata for repeated calls on same power spectra */
static const void *g_id_meta_sp = NULL;
static int32_t g_id_meta_nseg = 0, g_id_meta_ncol = 0, g_id_meta_N = 0, g_id_meta_Mact = 0;
static uint64_t g_id_meta_hash = 0;
static int64_t g_id_meta_k0_ref = 0;
static int32_t g_id_uniform = 0, g_id_all_k0_eq = 0, g_id_all_u_zero = 0, g_id_all_cont_s = 0, g_id_s_start0 = 0;
static int64_t g_id_k0_0 = 0;
static double g_id_h_glob = 0.0;
static void *g_id_meta_dev = NULL;
static size_t g_id_meta_cap = 0;
static vn_id_act_seg_t *g_id_d_aseg = NULL;
static vn_id_col_lk_t g_id_lk_cached = {0};

static inline uint64_t id_fnv_mix(uint64_t h, const void *p, size_t n) {
    if (!p || n == 0) return (h ^ 0x9e3779b97f4a7c15ULL) * 1099511628211ULL;
    const uint8_t *b = (const uint8_t *)p;
    h ^= (uint64_t)(uintptr_t)p;
    h *= 1099511628211ULL;
    h ^= (uint64_t)n;
    h *= 1099511628211ULL;
    if (n <= 1024u) {
        size_t i = 0;
        for (; i + 8u <= n; i += 8u) {
            uint64_t w;
            memcpy(&w, b + i, 8u);
            h ^= w;
            h *= 1099511628211ULL;
        }
        for (; i < n; i++) {
            h ^= (uint64_t)b[i];
            h *= 1099511628211ULL;
        }
    } else {
        size_t n_words = n >> 3;
        for (size_t k = 0; k < 32u; k++) {
            size_t wi = (k * (n_words - 1u)) / 31u;
            uint64_t w;
            memcpy(&w, b + (wi << 3), 8u);
            h ^= w;
            h *= 1099511628211ULL;
        }
    }
    return h;
}

static uint64_t id_meta_sig(const vn_segspectra *sp, int32_t N) {
    uint64_t h = 14695981039346656037ULL;
    h = id_fnv_mix(h, &sp->n_seg, sizeof(sp->n_seg));
    h = id_fnv_mix(h, &sp->n_col, sizeof(sp->n_col));
    h = id_fnv_mix(h, &N, sizeof(N));
    h = id_fnv_mix(h, &sp->T_seg, sizeof(sp->T_seg));
    h = id_fnv_mix(h, &sp->P, sizeof(sp->P));
    if (sp->t_mid) h = id_fnv_mix(h, sp->t_mid, (size_t)sp->n_seg * sizeof(double));
    if (sp->subbin_u) h = id_fnv_mix(h, sp->subbin_u, (size_t)sp->n_seg * sizeof(double));
    if (sp->k0) h = id_fnv_mix(h, sp->k0, (size_t)sp->n_seg * sizeof(int64_t));
    if (sp->seg_active) h = id_fnv_mix(h, sp->seg_active, (size_t)sp->n_seg * sizeof(uint8_t));
    if (sp->col_fd) h = id_fnv_mix(h, sp->col_fd, (size_t)sp->n_col * sizeof(double));
    if (sp->col_fdd) h = id_fnv_mix(h, sp->col_fdd, (size_t)sp->n_col * sizeof(double));
    h = id_fnv_mix(h, &sp->col_dfd, sizeof(sp->col_dfd));
    if (sp->col_fd_u) h = id_fnv_mix(h, sp->col_fd_u, (size_t)sp->n_seg * sizeof(double));
    else h = id_fnv_mix(h, NULL, 0);
    return h;
}

extern "C" void vn_gpu_incoh_direct_invalidate_cache(void) {
    g_id_meta_sp = NULL;
    g_id_meta_hash = 0;
    if (g_id_meta_dev) {
        vn_gpu_free(g_id_meta_dev, g_id_meta_cap);
        g_id_meta_dev = NULL;
        g_id_meta_cap = 0;
    }
}

static vn_status id_ensure_meta(const vn_segspectra *sp, int32_t N, cudaStream_t stream,
                                int32_t *M_act_out, int64_t *k0_ref_out,
                                vn_id_act_seg_t **d_aseg_out, vn_id_col_lk_t *lk_out) {
    uint64_t sig = id_meta_sig(sp, N);
    int hit = (g_id_meta_dev != NULL && g_id_meta_sp == sp->data &&
               g_id_meta_nseg == sp->n_seg && g_id_meta_ncol == sp->n_col &&
               g_id_meta_N == N && g_id_meta_hash == sig);
    if (hit) {
        *M_act_out = g_id_meta_Mact;
        *k0_ref_out = g_id_meta_k0_ref;
        *d_aseg_out = g_id_d_aseg;
        *lk_out = g_id_lk_cached;
        return VN_OK;
    }

    const int32_t s_start = (sp->n_seg - N) / 2;
    vn_id_act_seg_t *h_aseg = (vn_id_act_seg_t *)malloc((size_t)N * sizeof(vn_id_act_seg_t));
    if (!h_aseg) return VN_ENOMEM;
    int32_t M_act = 0;
    int all_k0_eq = 1, all_u_zero = 1, all_cont_s = 1;
    int64_t k0_0 = 0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s = s_start + g;
        if (!sp->seg_active || sp->seg_active[s]) {
            double us = sp->subbin_u ? sp->subbin_u[s] : 0.0;
            int64_t ks = sp->k0 ? sp->k0[s] : 0;
            if (M_act == 0) k0_0 = ks;
            else {
                if (ks != k0_0) all_k0_eq = 0;
                if (s != h_aseg[M_act - 1].s + 1) all_cont_s = 0;
            }
            if (us != 0.0) all_u_zero = 0;
            h_aseg[M_act].t_mid = sp->t_mid[s];
            h_aseg[M_act].u_s = us;
            h_aseg[M_act].col_fd_u = sp->col_fd_u ? sp->col_fd_u[s] : 0.0;
            h_aseg[M_act].k0 = ks;
            h_aseg[M_act].s = s;
            h_aseg[M_act].t_mid_f = (float)sp->t_mid[s];
            h_aseg[M_act].u_s_f = (float)us;
            h_aseg[M_act].col_fd_u_f = (float)(sp->col_fd_u ? sp->col_fd_u[s] : 0.0);
            M_act++;
        }
    }
    int is_uniform = 1;
    double h_glob = 0.0;
    if (M_act > 1) {
        h_glob = h_aseg[1].t_mid - h_aseg[0].t_mid;
        if (h_glob == 0.0) {
            is_uniform = 0;
        } else {
            double tol = fabs(h_glob) * 1.0e-8 + 1.0e-12;
            for (int32_t m = 2; m < M_act; m++) {
                if (fabs(h_aseg[m].t_mid - (h_aseg[0].t_mid + (double)m * h_glob)) > tol) {
                    is_uniform = 0; break;
                }
            }
        }
    }
    int32_t s_start0 = (M_act > 0) ? h_aseg[0].s : 0;
    int64_t k0_ref = (M_act > 0) ? h_aseg[M_act / 2].k0 : 0;

    size_t aseg_bytes = (size_t)(M_act > 0 ? M_act : 1) * sizeof(vn_id_act_seg_t);
    size_t col_fd_bytes = (sp->n_col > 1 && sp->col_fd) ? (size_t)sp->n_col * sizeof(double) : 0;
    size_t col_fdd_bytes = (sp->n_col > 1 && sp->col_fdd) ? (size_t)sp->n_col * sizeof(double) : 0;
    size_t total = aseg_bytes + col_fd_bytes + col_fdd_bytes + 128;

    if (total > g_id_meta_cap || !g_id_meta_dev) {
        if (g_id_meta_dev) {
            cudaStreamSynchronize(stream);
            vn_gpu_free(g_id_meta_dev, g_id_meta_cap);
            g_id_meta_dev = NULL; g_id_meta_cap = 0;
        }
        vn_status st = vn_gpu_alloc(total, &g_id_meta_dev);
        if (st != VN_OK) { free(h_aseg); return st; }
        g_id_meta_cap = total;
    }

    char *mp = (char *)g_id_meta_dev;
    vn_id_act_seg_t *d_aseg = (vn_id_act_seg_t *)mp; mp += ((aseg_bytes + 15) & ~15u);
    double *d_col_fd = NULL, *d_col_fdd = NULL;
    if (col_fd_bytes) { d_col_fd = (double *)mp; mp += ((col_fd_bytes + 15) & ~15u); }
    if (col_fdd_bytes) { d_col_fdd = (double *)mp; mp += ((col_fdd_bytes + 15) & ~15u); }

    if (M_act > 0) cudaMemcpyAsync(d_aseg, h_aseg, (size_t)M_act * sizeof(vn_id_act_seg_t), cudaMemcpyHostToDevice, stream);
    if (d_col_fd) cudaMemcpyAsync(d_col_fd, sp->col_fd, col_fd_bytes, cudaMemcpyHostToDevice, stream);
    if (d_col_fdd) cudaMemcpyAsync(d_col_fdd, sp->col_fdd, col_fdd_bytes, cudaMemcpyHostToDevice, stream);
    cudaStreamSynchronize(stream);
    free(h_aseg);

    vn_id_col_lk_t lk;
    id_init_col_lk(&lk, sp, d_col_fd, d_col_fdd);

    g_id_meta_sp = sp->data;
    g_id_meta_nseg = sp->n_seg;
    g_id_meta_ncol = sp->n_col;
    g_id_meta_N = N;
    g_id_meta_Mact = M_act;
    g_id_meta_k0_ref = k0_ref;
    g_id_uniform = is_uniform;
    g_id_h_glob = h_glob;
    g_id_all_k0_eq = all_k0_eq;
    g_id_all_u_zero = all_u_zero;
    g_id_all_cont_s = all_cont_s;
    g_id_k0_0 = k0_0;
    g_id_s_start0 = s_start0;
    g_id_meta_hash = sig;
    g_id_d_aseg = d_aseg;
    g_id_lk_cached = lk;

    *M_act_out = M_act;
    *k0_ref_out = k0_ref;
    *d_aseg_out = d_aseg;
    *lk_out = lk;
    return VN_OK;
}

/* ---- public entry point 1: vn_gpu_incoh_direct_full ------------------------------------------------------------- */
extern "C" vn_status vn_gpu_incoh_direct_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                              const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                              const vn_select_spec *sel, vn_arena *arena, vn_survivors *out,
                                              vn_counters *cnt) {
    if (!spec || !sp || !bank || !sel || !arena || !out) return VN_EINVAL;
    if (sp->emit != VN_EMIT_POWER || !sp->data || !sp->t_mid || sp->n_seg < spec->N) return VN_EINVAL;
    /* Coupled gen matrix (extremely rare) falls back to CPU */
    if (bank->gen[1][0] != 0.0 || bank->gen[2][0] != 0.0) return VN_ENOTIMPL;

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    /* Bank bounds */
    int32_t lo[VN_NDIM], hi[VN_NDIM];
    int nd = bank->ndim < 1 ? 1 : (bank->ndim > VN_NDIM ? VN_NDIM : bank->ndim);
    int64_t total_box = 1;
    for (int d = 0; d < VN_NDIM; d++) {
        if (d < nd || bank->hi[d] > bank->lo[d]) {
            lo[d] = bank->lo[d]; hi[d] = bank->hi[d];
            if (hi[d] <= lo[d]) total_box = 0;
            else total_box *= (int64_t)(hi[d] - lo[d]);
        } else {
            lo[d] = bank->lo[d]; hi[d] = bank->lo[d] + 1;
        }
    }
    if (total_box == 0) {
        if (!out->stat || out->t.cap < 1) {
            st = vn_survivors_alloc(arena, 1, out->stage, out);
            if (st != VN_OK) return st;
        }
        out->t.n = 0;
        return VN_OK;
    }

    const int32_t N = spec->N;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const size_t sp_bytes = (size_t)sp->n_seg * seg_stride * sizeof(float);
    const double inv_df = (double)sp->P * sp->T_seg;
    const float thr = sel->x * (1.0f - VN_THRESH_GUARD);

    /* Enumerate active classes (c1, c2, c3): on high-VRAM GPUs with large (c1, c2) grids (max_cls >= 65536),
     * enumerate directly on GPU into d_cls_all_buf (~0.8 ms vs 1.5-2.5 s CPU + 515 MB malloc + 515 MB H2D!). */
    const int high_vram = (vn_gpu_vram_budget() >= (12ULL << 30)) ? 1 : 0;
    int64_t n1 = (int64_t)hi[1] - lo[1], n2 = (int64_t)hi[2] - lo[2], n3 = (int64_t)hi[3] - lo[3];
    int64_t max_cls = n1 * n2 * n3;
    vn_id_cls_desc_t h_cls_stk[16];
    int own_h_cls = 0;
    vn_id_cls_desc_t *h_cls = h_cls_stk;

    int64_t n_cls = 0;
    uint64_t total_tpl = 0;
    int32_t common_step = 0;
    int all_same_step = 1;
    int gpu_cls_enum = 0;
    int32_t gpu_max_nk = 0;
    int64_t gpu_clo[4] = {0, 0, 0, 0}, gpu_chi[4] = {0, 0, 0, 0};
    void *d_cls_all_buf = NULL;
    size_t d_cls_all_bytes = 0;

    /* Hoist vn__region_make ONCE before the (c1, c2) class loop (avoids millions of redundant matrix inversions!). */
    int use_fast_reg = 0;
    vn__region reg;
    if (box && tile) {
        st = vn__region_make(bank, box, tile, 1, &reg);
        if (st != VN_OK) return st;
        if (reg.cv) return VN_ENOTIMPL; /* the curved braking test is CPU-only (bank.c) */
        use_fast_reg = 1;
    }
    const int32_t reg_step = vn__is_parity(bank->kind) ? 2 : 1;
    const int is_a3star = (bank->kind == VN_BANK_A3STAR) ? 1 : 0;

    if (use_fast_reg && max_cls >= 16384 && lo[3] <= 0 && hi[3] > 0) {
        int32_t c1_lo = (lo[1] > bank->lo[1]) ? lo[1] : bank->lo[1];
        int32_t c1_hi = (hi[1] < bank->hi[1]) ? hi[1] : bank->hi[1];
        int32_t c2_lo = (lo[2] > bank->lo[2]) ? lo[2] : bank->lo[2];
        int32_t c2_hi = (hi[2] < bank->hi[2]) ? hi[2] : bank->hi[2];
        int64_t en1 = (c1_hi > c1_lo) ? ((int64_t)c1_hi - c1_lo) : 0;
        int64_t en2 = (c2_hi > c2_lo) ? ((int64_t)c2_hi - c2_lo) : 0;
        if (en1 == 0 || en2 == 0) {
            gpu_cls_enum = 1;
            n_cls = 0;
        } else if (en1 <= (int64_t)INT32_MAX && en2 <= (int64_t)INT32_MAX && en1 * en2 <= (int64_t)INT32_MAX) {
            int32_t en1_32 = (int32_t)en1;
            size_t scan_tb = 0;
            cub::DeviceScan::ExclusiveSum((void *)NULL, scan_tb, (int32_t *)NULL, (int32_t *)NULL, en1_32, stream);
            size_t o_ctx = 0;
            size_t o_st  = VN_ROUND_UP(o_ctx + sizeof(vn_id_enum_ctx_t), 64);
            size_t o_cnt = VN_ROUND_UP(o_st + sizeof(vn_id_enum_stats_t), 64);
            size_t o_off = VN_ROUND_UP(o_cnt + (size_t)en1_32 * sizeof(int32_t), 64);
            size_t o_stb = VN_ROUND_UP(o_off + (size_t)en1_32 * sizeof(int32_t), 64);
            uint8_t *d_ews = NULL;
            if (vn_gpu_scratch_get(0, o_stb + scan_tb + 64u, (void **)&d_ews) == VN_OK) {
                vn_id_enum_ctx_t h_ectx;
                h_ectx.bank = *bank; h_ectx.reg = reg;
                h_ectx.c1_lo = c1_lo; h_ectx.c1_hi = c1_hi;
                h_ectx.c2_lo = c2_lo; h_ectx.c2_hi = c2_hi;
                h_ectx.reg_step = reg_step; h_ectx.is_a3star = is_a3star;
                vn_id_enum_stats_t h_est;
                h_est.mm[0] = INT32_MAX; h_est.mm[1] = INT32_MIN;
                h_est.mm[2] = INT32_MAX; h_est.mm[3] = INT32_MIN;
                h_est.mm[4] = INT32_MAX; h_est.mm[5] = INT32_MIN;
                h_est.max_nk = 0; h_est._pad = 0; h_est.total_tpl = 0ULL;

                vn_id_enum_ctx_t *d_ectx = (vn_id_enum_ctx_t *)(d_ews + o_ctx);
                vn_id_enum_stats_t *d_est = (vn_id_enum_stats_t *)(d_ews + o_st);
                int32_t *d_cnt = (int32_t *)(d_ews + o_cnt);
                int32_t *d_off = (int32_t *)(d_ews + o_off);
                cudaMemcpyAsync(d_ectx, &h_ectx, sizeof h_ectx, cudaMemcpyHostToDevice, stream);
                cudaMemcpyAsync(d_est, &h_est, sizeof h_est, cudaMemcpyHostToDevice, stream);
                k_id_enum_count<<<(unsigned)en1_32, 256, 0, stream>>>(d_ectx, d_cnt, d_est);
                cub::DeviceScan::ExclusiveSum(d_ews + o_stb, scan_tb, d_cnt, d_off, en1_32, stream);

                int32_t last_cnt = 0, last_off = 0;
                cudaMemcpyAsync(&h_est, d_est, sizeof h_est, cudaMemcpyDeviceToHost, stream);
                cudaMemcpyAsync(&last_cnt, d_cnt + (en1_32 - 1), sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                cudaMemcpyAsync(&last_off, d_off + (en1_32 - 1), sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                if (cudaStreamSynchronize(stream) == cudaSuccess) {
                    int64_t gn_cls = (int64_t)last_off + (int64_t)last_cnt;
                    if (gn_cls == 0) {
                        gpu_cls_enum = 1;
                        n_cls = 0;
                    } else if (gn_cls > 0 && gn_cls <= (int64_t)INT32_MAX) {
                        size_t cls_b = (size_t)gn_cls * sizeof(vn_id_cls_desc_t);
                        size_t v_bud = vn_gpu_vram_budget(), v_used = vn_gpu_vram_used();
                        size_t v_avail = (v_bud > v_used + (512ULL << 20)) ? (v_bud - v_used - (512ULL << 20)) : 0;
                        if (cls_b < v_avail / 3 && vn_gpu_alloc(cls_b, &d_cls_all_buf) == VN_OK) {
                            d_cls_all_bytes = cls_b;
                            k_id_enum_emit<<<(unsigned)en1_32, 256, 0, stream>>>(
                                d_ectx, d_cnt, d_off, (vn_id_cls_desc_t *)d_cls_all_buf);
                            if (cudaGetLastError() == cudaSuccess) {
                                n_cls = gn_cls;
                                total_tpl = (uint64_t)h_est.total_tpl;
                                common_step = reg_step;
                                all_same_step = 1;
                                gpu_max_nk = h_est.max_nk;
                                gpu_clo[0] = h_est.mm[0]; gpu_chi[0] = h_est.mm[1];
                                gpu_clo[1] = h_est.mm[2]; gpu_chi[1] = h_est.mm[3];
                                gpu_clo[2] = h_est.mm[4]; gpu_chi[2] = h_est.mm[5];
                                gpu_clo[3] = 0;           gpu_chi[3] = 0;
                                gpu_cls_enum = 1;
                            } else {
                                cudaGetLastError();
                                vn_gpu_free(d_cls_all_buf, d_cls_all_bytes);
                                d_cls_all_buf = NULL; d_cls_all_bytes = 0;
                            }
                        }
                    }
                } else {
                    cudaGetLastError();
                }
            }
        }
    }

    if (!gpu_cls_enum) {
        own_h_cls = (max_cls > 16) ? 1 : 0;
        h_cls = own_h_cls
            ? (vn_id_cls_desc_t *)malloc((size_t)(max_cls > 0 ? max_cls : 1) * sizeof(vn_id_cls_desc_t))
            : h_cls_stk;
        if (!h_cls) return VN_ENOMEM;
        /* Enumerate c1 (fd) outer, c2 (fdd) inner so consecutive classes share the SAME fd spectrum column -> L1/L2 reuse! */
        for (int32_t c3 = lo[3]; c3 < hi[3]; c3++) {
            if (use_fast_reg && c3 != 0) continue;
            for (int32_t c1 = lo[1]; c1 < hi[1]; c1++) {
                if (use_fast_reg && (c1 < bank->lo[1] || c1 >= bank->hi[1])) continue;
                double x1 = (double)c1 + bank->shift[1];
                double f0_c1 = bank->origin[0] + bank->gen[0][1] * x1;
                double fd_c1 = bank->origin[1] + bank->gen[1][1] * x1;
                double fdd_c1 = bank->origin[2] + bank->gen[2][1] * x1;
                int64_t N1 = use_fast_reg ? ((int64_t)c1 + reg.nt[1]) : 0;
                for (int32_t c2 = lo[2]; c2 < hi[2]; c2++) {
                    int32_t c0_lo = 1, c0_hi = 0, c0_step = reg_step;
                    if (use_fast_reg) {
                        if (c2 < bank->lo[2] || c2 >= bank->hi[2]) continue;
                        int64_t N2 = (int64_t)c2 + reg.nt[2];
                        if (is_a3star && ((N1 & 1) != (N2 & 1))) continue;
                        int64_t rlo = 1, rhi = 0;
                        if (!vn__column_range(bank, &reg, N1, N2, &rlo, &rhi)) continue;
                        c0_lo = (int32_t)(rlo - reg.nt[0]);
                        c0_hi = (int32_t)(rhi - reg.nt[0]);
                    } else {
                        int32_t c_rest[3] = {c1, c2, c3};
                        st = id_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step);
                        if (st != VN_OK) { if (own_h_cls) free(h_cls); return st; }
                        if (c0_lo > c0_hi) continue;
                    }
                    int32_t nk = (c0_hi - c0_lo) / c0_step + 1;
                    if (n_cls == 0) common_step = c0_step;
                    else if (c0_step != common_step) all_same_step = 0;

                    double x0 = (double)c0_lo + bank->shift[0];
                    double x2 = (double)c2 + bank->shift[2];
                    vn_id_cls_desc_t D;
                    D.c1 = c1; D.c2 = c2; D.c3 = c3;
                    D.c0_lo = c0_lo; D.c0_step = c0_step; D.nk_col = nk;
                    D.f0  = bank->origin[0] + bank->gen[0][0] * x0 + bank->gen[0][1] * x1 + bank->gen[0][2] * x2;
                    D.fd  = fd_c1 + bank->gen[1][2] * x2;
                    D.fdd = fdd_c1 + bank->gen[2][2] * x2;
                    (void)f0_c1;
                    h_cls[n_cls++] = D;
                    total_tpl += (uint64_t)nk;
                }
            }
        }
    }

    if (n_cls == 0) {
        if (d_cls_all_buf) vn_gpu_free(d_cls_all_buf, d_cls_all_bytes);
        if (own_h_cls) free(h_cls);
        if (!out->stat || out->t.cap < 1) {
            st = vn_survivors_alloc(arena, 1, out->stage, out);
            if (st != VN_OK) return st;
        }
        out->t.n = 0;
        return VN_OK;
    }

    const int use_fp16 = vn_gpu_should_use_fp16_combine(spec, sp);
    float fp16_centre = 0.0f;
    void *d_sp = NULL;
    if (use_fp16) {
        size_t sp_elems = (size_t)sp->n_seg * seg_stride;
        st = vn_gpu_res_get_ro_fp16(sp->data, sp_elems, VN_GPU_FP16_CENTRE, &d_sp, &fp16_centre);
    } else {
        st = vn_gpu_res_get_ro(sp->data, sp_bytes, &d_sp);
    }
    if (st != VN_OK) {
        if (d_cls_all_buf) vn_gpu_free(d_cls_all_buf, d_cls_all_bytes);
        if (own_h_cls) free(h_cls);
        return st;
    }

    int32_t M_act = 0;
    int64_t k0_ref = 0;
    vn_id_act_seg_t *d_aseg = NULL;
    vn_id_col_lk_t lk;
    if ((st = id_ensure_meta(sp, N, stream, &M_act, &k0_ref, &d_aseg, &lk)) != VN_OK) {
        if (d_cls_all_buf) vn_gpu_free(d_cls_all_buf, d_cls_all_bytes);
        if (own_h_cls) free(h_cls);
        return st;
    }

    if (n_cls == 0 || M_act == 0) {
        if (gpu_cls_enum && M_act == 0 && 0.0f >= thr && n_cls > 0) {
            h_cls = (vn_id_cls_desc_t *)malloc((size_t)n_cls * sizeof(vn_id_cls_desc_t));
            if (!h_cls) { vn_gpu_free(d_cls_all_buf, d_cls_all_bytes); return VN_ENOMEM; }
            own_h_cls = 1;
            cudaMemcpyAsync(h_cls, d_cls_all_buf, d_cls_all_bytes, cudaMemcpyDeviceToHost, stream);
            cudaStreamSynchronize(stream);
        }
        if (d_cls_all_buf) { vn_gpu_free(d_cls_all_buf, d_cls_all_bytes); d_cls_all_buf = NULL; d_cls_all_bytes = 0; }
        /* Handle M_act == 0 with 0.0f >= thr on host (rare) */
        id_host_surv_t *h_survs = NULL;
        int64_t n_surv = 0, cap_surv = 0;
        if (M_act == 0 && 0.0f >= thr) {
            for (int64_t ci = 0; ci < n_cls; ci++) {
                for (int32_t k = 0; k < h_cls[ci].nk_col; k++) {
                    if (n_surv == cap_surv) {
                        cap_surv = cap_surv ? cap_surv * 2 : 256;
                        h_survs = (id_host_surv_t *)realloc(h_survs, (size_t)cap_surv * sizeof(*h_survs));
                        if (!h_survs) { if (own_h_cls) free(h_cls); return VN_ENOMEM; }
                    }
                    int32_t c0 = h_cls[ci].c0_lo + k * h_cls[ci].c0_step;
                    h_survs[n_surv].c[0] = c0; h_survs[n_surv].c[1] = h_cls[ci].c1;
                    h_survs[n_surv].c[2] = h_cls[ci].c2; h_survs[n_surv].c[3] = h_cls[ci].c3;
                    h_survs[n_surv].lam[0] = h_cls[ci].f0 + (double)(k * h_cls[ci].c0_step) * bank->gen[0][0];
                    h_survs[n_surv].lam[1] = h_cls[ci].fd;
                    h_survs[n_surv].lam[2] = h_cls[ci].fdd;
                    h_survs[n_surv].stat = 0.0f;
                    n_surv++;
                }
            }
        }
        if (own_h_cls) free(h_cls);
        if (n_surv > 1) qsort(h_survs, (size_t)n_surv, sizeof(*h_survs), cmp_id_host_surv);
        if (!out->stat || out->t.cap < n_surv) {
            st = vn_survivors_alloc(arena, n_surv > 0 ? n_surv : 1, out->stage, out);
            if (st != VN_OK) { free(h_survs); return st; }
        }
        out->t.n = n_surv;
        for (int64_t i = 0; i < n_surv; i++) {
            for (int d = 0; d < VN_NDIM; d++) out->t.c[d][i] = h_survs[i].c[d];
            for (int d = 0; d < VN_NPHYS; d++) out->t.lam[d][i] = h_survs[i].lam[d];
            out->t.parent[i] = -1; out->t.shift_id[i] = bank->shift_id;
            out->stat[i] = h_survs[i].stat; out->flags[i] = 0; out->cluster[i] = 0;
            if (out->aux) out->aux[i] = 0;
        }
        free(h_survs);
        vn_count(cnt, VN_U_TEMPLATE, total_tpl);
        return VN_OK;
    }

    /* Check integer f-stride */
    double f_step_unit = bank->gen[0][0] * inv_df;
    int32_t q0_stride = 0;
    if (all_same_step && f_step_unit * (double)common_step > 0.5) {
        double fsb = f_step_unit * (double)common_step;
        double q_rnd = floor(fsb + 0.5);
        if (q_rnd >= 1.0 && q_rnd < 1e6 && fabs(fsb - q_rnd) <= 1.0e-7 * q_rnd) {
            q0_stride = (int32_t)q_rnd;
        }
    }

    /* Batch classes so per-class GPU tables stay bounded */
    int64_t per_cls_bytes = (int64_t)M_act * 16 + 128;
    int64_t tbl_cap = high_vram ? (256LL << 20) : (64LL << 20);
    int64_t max_batch_cls = tbl_cap / (per_cls_bytes > 1 ? per_cls_bytes : 1);
    if (max_batch_cls < 64) max_batch_cls = 64;
    if (max_batch_cls > (high_vram ? 65536 : 16384)) max_batch_cls = high_vram ? 65536 : 16384;

    /* GPU-resident survivor accumulator: appends all batch survivors directly into d_all_surv on GPU (VRAM-checked!) */
    vn_id_surv_gpu_t *d_all_surv = NULL;
    int64_t d_all_surv_cap = 0;
    int use_gpu_acc = 0;

    if (n_cls > 64 && n_cls <= (int64_t)INT32_MAX) {
        size_t cls_all_b = (size_t)n_cls * sizeof(vn_id_cls_desc_t);
        size_t v_bud = vn_gpu_vram_budget(), v_used = vn_gpu_vram_used();
        size_t v_avail = (v_bud > v_used + (512ULL << 20)) ? (v_bud - v_used - (512ULL << 20)) : 0;
        int64_t cap_max = high_vram ? 33554432 : 4194304;
        int64_t init_cap = (int64_t)(total_tpl / 128u);
        if (init_cap < 262144) init_cap = 262144;
        if (init_cap > cap_max) init_cap = cap_max;
        size_t init_surv_b = (size_t)init_cap * sizeof(vn_id_surv_gpu_t);
        if (gpu_cls_enum && d_cls_all_buf) {
            void *dp = NULL;
            if (init_surv_b < v_avail / 2 && vn_gpu_alloc(init_surv_b, &dp) == VN_OK) {
                d_all_surv = (vn_id_surv_gpu_t *)dp;
                d_all_surv_cap = init_cap;
                use_gpu_acc = 1;
            }
        } else if (cls_all_b + init_surv_b < v_avail / 2) {
            if (vn_gpu_alloc(cls_all_b, &d_cls_all_buf) == VN_OK) {
                d_cls_all_bytes = cls_all_b;
                void *dp = NULL;
                if (vn_gpu_alloc(init_surv_b, &dp) == VN_OK) {
                    d_all_surv = (vn_id_surv_gpu_t *)dp;
                    d_all_surv_cap = init_cap;
                    /* Pinned chunked H2D of h_cls once (never unpinned per-batch!) */
                    size_t stg_sz = (cls_all_b < (32ULL << 20)) ? cls_all_b : (32ULL << 20);
                    uint8_t *pin_c = (uint8_t *)vn_gpu_staging_get(stg_sz);
                    if (pin_c) {
                        for (size_t off = 0; off < cls_all_b; off += stg_sz) {
                            size_t nb = (off + stg_sz <= cls_all_b) ? stg_sz : (cls_all_b - off);
                            memcpy(pin_c, (const uint8_t *)h_cls + off, nb);
                            cudaMemcpyAsync((uint8_t *)d_cls_all_buf + off, pin_c, nb, cudaMemcpyHostToDevice, stream);
                            cudaStreamSynchronize(stream);
                        }
                    } else {
                        cudaMemcpyAsync(d_cls_all_buf, h_cls, cls_all_b, cudaMemcpyHostToDevice, stream);
                    }
                    use_gpu_acc = 1;
                } else {
                    vn_gpu_free(d_cls_all_buf, d_cls_all_bytes);
                    d_cls_all_buf = NULL; d_cls_all_bytes = 0;
                }
            }
        }
    }

    /* One-shot GPU de-interleave of d_sp for q0_stride in [2..8]: turns 3-cache-line strided loads (e.g. smb-b2000
     * q0=3!) into 100% coalesced unit-stride k_incoh_slide4 loads (~2.1x faster, bit-exact, <0.3 ms setup!). */
    void *d_sp_deint = NULL;
    size_t d_sp_deint_bytes = 0;
    size_t sub_stride_deint = 0;
    int use_deint = 0;
    if (q0_stride >= 2 && q0_stride <= 8 && n_cls >= 64) {
        size_t sub_s = (size_t)((row_len + q0_stride - 1) / q0_stride);
        size_t elem_sz = use_fp16 ? sizeof(__half) : sizeof(float);
        size_t need_b = (size_t)sp->n_seg * (size_t)sp->n_col * (size_t)q0_stride * sub_s * elem_sz;
        size_t v_bud = vn_gpu_vram_budget(), v_used = vn_gpu_vram_used();
        /* De-interleave VRAM guard (default): d_sp_deint is freed right after the combine loop (before the survivor
         * sort / materialisation); loop scratch needs <= 70 MiB on tight cards (<= 620 MiB on high_vram), so keep
         * that headroom instead of dividing by 3. The chosen kernel only changes the fp32 summation order of the
         * same terms (rounding class). VERNIER_GPU_DEINT_GUARD=legacy restores the older rule (avail/3 after a
         * 512 MiB reserve, no early free). */
        int ok_deint;
        if (id_deint_guard_legacy()) {
            size_t v_avail = (v_bud > v_used + (512ULL << 20)) ? (v_bud - v_used - (512ULL << 20)) : 0;
            ok_deint = (need_b > 0 && need_b < v_avail / 3);
        } else {
            size_t loop_reserve = high_vram ? (768ULL << 20) : (160ULL << 20);
            size_t v_avail = (v_bud > v_used + loop_reserve) ? (v_bud - v_used - loop_reserve) : 0;
            ok_deint = (need_b > 0 && need_b <= v_avail);
        }
        if (ok_deint) {
            if (vn_gpu_alloc(need_b, &d_sp_deint) == VN_OK) {
                d_sp_deint_bytes = need_b;
                sub_stride_deint = sub_s;
                dim3 g_di((unsigned)((row_len + 255) / 256), (unsigned)(sp->n_seg * sp->n_col), 1);
                if (use_fp16) {
                    k_incoh_deint_sp<__half><<<g_di, 256, 0, stream>>>(
                        (const __half *)d_sp, sp->n_seg, sp->n_col, seg_stride, (size_t)sp->stride,
                        row_len, q0_stride, sub_s, (__half *)d_sp_deint);
                } else {
                    k_incoh_deint_sp<float><<<g_di, 256, 0, stream>>>(
                        (const float *)d_sp, sp->n_seg, sp->n_col, seg_stride, (size_t)sp->stride,
                        row_len, q0_stride, sub_s, (float *)d_sp_deint);
                }
                use_deint = 1;
            }
        }
    }

    /* Exact bit-identical uint8 screen tier (GPU analogue of the CPU tier) for fp32 unit-stride / de-interleaved slide4! */
    void *d_sp_u8 = NULL;
    size_t d_sp_u8_bytes = 0;
    int use_u8_screen = 0;
    int32_t u8_any_sat = 0;
    uint32_t u8_C = 0;
    {
        const char *u8_env = getenv("VERNIER_GPU_U8_SCREEN");
        int u8_force = (u8_env && u8_env[0]) ? atoi(u8_env) : -1;
        int want_u8 = (u8_force == 1) || (u8_force != 0 && total_tpl >= 2000000000ULL);
        if (want_u8 && !use_fp16 && (q0_stride == 1 || use_deint) && M_act >= 4 && M_act <= 255 &&
            thr > 0.0f && thr <= FLT_MAX && isfinite(thr)) {
            double u_eps = ldexp(1.0, -24);
            double g_hi = (double)(M_act - 1) * u_eps;
            g_hi = g_hi / (1.0 - g_hi);
            double a_lim1 = 40.0 * (double)M_act / (double)thr;
            if (thr >= 32.0f && a_lim1 > 4.0) a_lim1 = 4.0; /* cap A <= 4.0 (sat >= 63.75) so normal 2F noise never saturates */
            double a_lim2 = 60000.0 / (double)thr;
            double a_lim = (a_lim1 < a_lim2) ? a_lim1 : a_lim2;
            int e_pow = 0;
            (void)frexp(a_lim, &e_pow);
            e_pow -= 1;
            if (e_pow > 40) e_pow = 40;
            if (e_pow >= -120) {
                double A_d = ldexp(1.0, e_pow);
                double T_d = (A_d * (double)thr / (1.0 + g_hi)) * (1.0 - 1.0e-12);
                double C_d = floor(T_d) - (double)M_act;
                /* Require screen z-score >= 2.8 sigma above chi^2_{4*M_act} noise mean unless forced, so replays stay < 0.3%. */
                double z_scr = ((double)thr - (double)M_act / A_d - 4.0 * (double)M_act) / sqrt(8.0 * (double)M_act);
                int sel_ok = (u8_force == 1) || (z_scr >= 2.8);
                if (sel_ok && C_d >= 1.0 && C_d <= 65000.0) {
                    size_t n_u8_elems = use_deint
                        ? ((size_t)sp->n_seg * (size_t)sp->n_col * (size_t)q0_stride * sub_stride_deint)
                        : ((size_t)sp->n_seg * seg_stride);
                    size_t u8_alloc = n_u8_elems + 64u;
                    size_t v_bud = vn_gpu_vram_budget(), v_used = vn_gpu_vram_used();
                    size_t loop_res = high_vram ? (512ULL << 20) : (160ULL << 20);
                    size_t v_avail = (v_bud > v_used + loop_res) ? (v_bud - v_used - loop_res) : 0;
                    if (n_u8_elems > 0 && u8_alloc <= v_avail && vn_gpu_alloc(u8_alloc, &d_sp_u8) == VN_OK) {
                        void *d_sat_flag = NULL;
                        if (vn_gpu_scratch_get(5, 64u, &d_sat_flag) == VN_OK) {
                            d_sp_u8_bytes = u8_alloc;
                            cudaMemsetAsync(d_sat_flag, 0, sizeof(int32_t), stream);
                            const float *src_f32 = (const float *)(use_deint ? d_sp_deint : d_sp);
                            unsigned gq = (unsigned)((n_u8_elems + 255u) / 256u);
                            k_incoh_quant_u8<<<gq, 256, 0, stream>>>(
                                src_f32, n_u8_elems, (float)A_d, (uint8_t *)d_sp_u8, (int32_t *)d_sat_flag);
                            cudaMemcpyAsync(&u8_any_sat, d_sat_flag, sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                            if (cudaStreamSynchronize(stream) == cudaSuccess) {
                                u8_C = (uint32_t)C_d;
                                use_u8_screen = 1;
                            } else {
                                cudaGetLastError();
                                vn_gpu_free(d_sp_u8, d_sp_u8_bytes);
                                d_sp_u8 = NULL; d_sp_u8_bytes = 0;
                            }
                        } else {
                            vn_gpu_free(d_sp_u8, u8_alloc);
                            d_sp_u8 = NULL;
                        }
                    }
                }
            }
        }
    }

    vn_id_surv_gpu_t stk_raw[512];
    vn_id_surv_gpu_t *raw_survs = stk_raw;
    int own_raw_survs = 0;
    int64_t n_all_survs = 0, cap_all_survs = 512;
    int32_t learned_max_surv = 0;

    auto cleanup_all = [&]() {
        if (d_sp_u8) {
            vn_gpu_free(d_sp_u8, d_sp_u8_bytes);
            d_sp_u8 = NULL; d_sp_u8_bytes = 0;
        }
        if (d_sp_deint) {
            vn_gpu_free(d_sp_deint, d_sp_deint_bytes);
            d_sp_deint = NULL; d_sp_deint_bytes = 0;
        }
        if (d_all_surv) {
            vn_gpu_free(d_all_surv, (size_t)d_all_surv_cap * sizeof(vn_id_surv_gpu_t));
            d_all_surv = NULL; d_all_surv_cap = 0;
        }
        if (d_cls_all_buf) {
            vn_gpu_free(d_cls_all_buf, d_cls_all_bytes);
            d_cls_all_buf = NULL; d_cls_all_bytes = 0;
        }
        if (own_raw_survs) { free(raw_survs); raw_survs = NULL; own_raw_survs = 0; }
        if (own_h_cls) { free(h_cls); h_cls = NULL; own_h_cls = 0; }
    };

    for (int64_t c_off = 0; c_off < n_cls; c_off += max_batch_cls) {
        int32_t b_cls = (int32_t)((c_off + max_batch_cls <= n_cls) ? max_batch_cls : (n_cls - c_off));
        int32_t max_nk = 0;
        uint64_t batch_tpls = 0;
        if (gpu_cls_enum) {
            max_nk = gpu_max_nk;
            batch_tpls = (n_cls > 0) ? ((total_tpl / (uint64_t)n_cls + 1u) * (uint64_t)b_cls) : 0u;
        } else {
            for (int32_t i = 0; i < b_cls; i++) {
                if (h_cls[c_off + i].nk_col > max_nk) max_nk = h_cls[c_off + i].nk_col;
                batch_tpls += (uint64_t)h_cls[c_off + i].nk_col;
            }
        }

        size_t cls_bytes = (size_t)b_cls * sizeof(vn_id_cls_desc_t);
        size_t tbl_bytes = (size_t)b_cls * (size_t)M_act * sizeof(int64_t);
        size_t bnd_bytes = (size_t)b_cls * sizeof(int32_t);
        int32_t surv_hi = high_vram ? 8388608 : 262144;
        int32_t max_surv = (int32_t)(batch_tpls / 64u);
        if (max_surv < 65536) max_surv = 65536;
        if (max_surv > surv_hi) max_surv = surv_hi;
        if (learned_max_surv > max_surv) max_surv = learned_max_surv;

        const int32_t use_i32_fast = ((size_t)sp->n_seg * seg_stride < 2000000000ULL) ? 1 : 0;
        const int use_small_u1 = (!use_gpu_acc && !gpu_cls_enum && q0_stride == 1 && b_cls <= 8 && M_act <= 64) ? 1 : 0;
        /* Speculatively download first inline_cap survivors WITH d_nsurv in 1 single sync on small/medium batches! */
        int32_t inline_cap = 0;
        if (!use_gpu_acc && batch_tpls <= 600000ULL) {
            if (b_cls == 1) inline_cap = 384;
            else if (b_cls <= 4) inline_cap = 64;
            else inline_cap = 32;
        }
        void *d_cls = NULL, *d_rb = NULL, *d_bo_or_xb = NULL, *d_klo = NULL, *d_khi = NULL, *d_surv_pkg = NULL;
        void *d_fmeta = NULL;

        if (!use_small_u1) {
            if (d_cls_all_buf) {
                d_cls = (vn_id_cls_desc_t *)d_cls_all_buf + c_off;
            } else {
                if ((st = vn_gpu_scratch_get(0, cls_bytes, &d_cls)) != VN_OK) { cleanup_all(); return st; }
            }
            if ((st = vn_gpu_scratch_get(1, tbl_bytes, &d_rb)) != VN_OK ||
                (st = vn_gpu_scratch_get(2, tbl_bytes, &d_bo_or_xb)) != VN_OK ||
                (st = vn_gpu_scratch_get(3, bnd_bytes * 2 + 64, &d_klo)) != VN_OK ||
                (q0_stride < 1 && (st = vn_gpu_scratch_get(6, tbl_bytes, &d_fmeta)) != VN_OK)) {
                cleanup_all();
                return st;
            }
            d_khi = (char *)d_klo + ((bnd_bytes + 15) & ~15u);

            if (!d_cls_all_buf) {
                cudaMemcpyAsync(d_cls, h_cls + c_off, cls_bytes, cudaMemcpyHostToDevice, stream);
            }

            if (use_deint) {
                k_incoh_prep_int_deint<<<(unsigned)b_cls, 128, 0, stream>>>(
                    (const vn_id_cls_desc_t *)d_cls, b_cls, d_aseg, M_act, lk, sp->n_col,
                    row_len, sp->pad_bins, inv_df, q0_stride, sub_stride_deint,
                    (int64_t *)d_rb, (int64_t *)d_bo_or_xb, (int32_t *)d_klo, (int32_t *)d_khi);
            } else if (q0_stride >= 1) {
                k_incoh_prep_int<<<(unsigned)b_cls, 128, 0, stream>>>(
                    (const vn_id_cls_desc_t *)d_cls, b_cls, d_aseg, M_act, lk,
                    seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df, q0_stride,
                    (int64_t *)d_rb, (int64_t *)d_bo_or_xb, (int32_t *)d_klo, (int32_t *)d_khi);
            } else {
                k_incoh_prep_frac<<<(unsigned)b_cls, 128, 0, stream>>>(
                    (const vn_id_cls_desc_t *)d_cls, b_cls, d_aseg, M_act, lk,
                    seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df, f_step_unit,
                    (uint2 *)d_fmeta, (int64_t *)d_rb, (double *)d_bo_or_xb, (int32_t *)d_klo, (int32_t *)d_khi);
            }
        }

        int32_t h_nsurv = 0;
        const size_t inline_bytes = 16u + (size_t)inline_cap * sizeof(vn_id_surv_gpu_t);
        uint8_t *pin_inline = (uint8_t *)vn_gpu_staging_get(inline_bytes);
        int32_t *d_nsurv = NULL;
        vn_id_surv_gpu_t *d_surv = NULL;
        int32_t cls_base_arg = use_gpu_acc ? (int32_t)c_off : 0;
        for (int attempt = 0; attempt < 2; attempt++) {
            int32_t cur_cap = max_surv;
            if (use_gpu_acc) {
                /* Ensure d_all_surv has at least max_surv spare slots before launching (grow on GPU via D2D if needed!) */
                if (n_all_survs + (int64_t)max_surv > d_all_surv_cap) {
                    int64_t need_cap = n_all_survs + (int64_t)max_surv;
                    int64_t new_cap = d_all_surv_cap * 2;
                    if (new_cap < need_cap) new_cap = need_cap + (need_cap >> 2);
                    if (c_off + b_cls < n_cls && n_all_survs > 0) {
                        int64_t est_tot = (int64_t)((double)(n_all_survs + max_surv) * (double)n_cls /
                                                    (double)(c_off + b_cls) * 1.15) + 65536;
                        if (est_tot > new_cap) new_cap = est_tot;
                    }
                    if (new_cap > (int64_t)INT32_MAX) new_cap = (int64_t)INT32_MAX;
                    void *d_new = NULL;
                    size_t new_b = (size_t)new_cap * sizeof(vn_id_surv_gpu_t);
                    if (vn_gpu_alloc(new_b, &d_new) == VN_OK) {
                        if (n_all_survs > 0) {
                            cudaMemcpyAsync(d_new, d_all_surv, (size_t)n_all_survs * sizeof(vn_id_surv_gpu_t),
                                            cudaMemcpyDeviceToDevice, stream);
                            cudaStreamSynchronize(stream);
                        }
                        vn_gpu_free(d_all_surv, (size_t)d_all_surv_cap * sizeof(vn_id_surv_gpu_t));
                        d_all_surv = (vn_id_surv_gpu_t *)d_new;
                        d_all_surv_cap = new_cap;
                    } else {
                        /* Fallback to host raw_survs if VRAM is too full to grow d_all_surv */
                        if (n_all_survs > 0) {
                            vn_id_surv_gpu_t *na = (vn_id_surv_gpu_t *)malloc((size_t)n_all_survs * sizeof(*na));
                            if (!na) { cleanup_all(); return VN_ENOMEM; }
                            cudaMemcpyAsync(na, d_all_surv, (size_t)n_all_survs * sizeof(*na),
                                            cudaMemcpyDeviceToHost, stream);
                            cudaStreamSynchronize(stream);
                            raw_survs = na; cap_all_survs = n_all_survs; own_raw_survs = 1;
                        }
                        vn_gpu_free(d_all_surv, (size_t)d_all_surv_cap * sizeof(vn_id_surv_gpu_t));
                        d_all_surv = NULL; d_all_surv_cap = 0;
                        use_gpu_acc = 0;
                        cls_base_arg = 0;
                    }
                }
            }
            if (use_gpu_acc) {
                if ((st = vn_gpu_scratch_get(5, 64u, &d_surv_pkg)) != VN_OK) { cleanup_all(); return st; }
                d_nsurv = (int32_t *)d_surv_pkg;
                d_surv  = d_all_surv + n_all_survs;
                int64_t rem64 = d_all_surv_cap - n_all_survs;
                cur_cap = (rem64 > (int64_t)INT32_MAX) ? INT32_MAX : (int32_t)rem64;
            } else {
                size_t pkg_bytes = 16u + (size_t)max_surv * sizeof(vn_id_surv_gpu_t);
                if ((st = vn_gpu_scratch_get(5, pkg_bytes, &d_surv_pkg)) != VN_OK) { cleanup_all(); return st; }
                d_nsurv = (int32_t *)d_surv_pkg;
                d_surv  = (vn_id_surv_gpu_t *)((char *)d_surv_pkg + 16u);
                cur_cap = max_surv;
            }
            /* With the inline download the whole package [count | pad | inline_cap entries] is copied back in one
             * D2H (one sync); the host reads only the first min(count, inline_cap) entries. Clear the whole package
             * once per scratch allocation (largest inline size, 16 + 384 entries) so the copy never reads device
             * memory that was never written; per batch only the count is reset (a 4.6 KiB memset per batch costs
             * ~3 us more than a 4 B one). */
            {
                static uint64_t s_pkg_cleared_gen = 0;
                const size_t pkg_clear_b = 16u + 384u * sizeof(vn_id_surv_gpu_t);
                uint64_t gen = vn_gpu_scratch_gen(5);
                if (!use_gpu_acc && gen != s_pkg_cleared_gen && pkg_clear_b <= 16u + (size_t)cur_cap * sizeof(vn_id_surv_gpu_t)) {
                    cudaMemsetAsync(d_surv_pkg, 0, pkg_clear_b, stream);
                    s_pkg_cleared_gen = gen;
                } else {
                    cudaMemsetAsync(d_nsurv, 0, sizeof(int32_t), stream);
                }
            }

            const unsigned blk = 256;
            if (use_small_u1) {
                vn_id_small8_t pkg;
                for (int32_t i = 0; i < b_cls; i++) pkg.c[i] = h_cls[c_off + i];
                if ((b_cls == 4 || b_cls == 8) && use_i32_fast && max_nk >= 8192) {
                    unsigned gx = (unsigned)((max_nk + blk - 1) / blk);
                    if (use_fp16) {
                        k_incoh_slide_small_u1_all8<__half><<<gx, blk, 0, stream>>>(
                            (const __half *)d_sp, row_len, pkg, b_cls, d_aseg, M_act, lk,
                            seg_stride, (size_t)sp->stride, sp->pad_bins, inv_df,
                            thr, fp16_centre, d_nsurv, d_surv, cur_cap);
                    } else {
                        k_incoh_slide_small_u1_all8<float><<<gx, blk, 0, stream>>>(
                            (const float *)d_sp, row_len, pkg, b_cls, d_aseg, M_act, lk,
                            seg_stride, (size_t)sp->stride, sp->pad_bins, inv_df,
                            thr, 0.0f, d_nsurv, d_surv, cur_cap);
                    }
                } else if (max_nk >= 16384) {
                    unsigned gx4 = (unsigned)((max_nk + 1023) / 1024);
                    dim3 grd(gx4, (unsigned)b_cls, 1);
                    if (use_fp16) {
                        k_incoh_slide_small_u1<__half, 4><<<grd, blk, 0, stream>>>(
                            (const __half *)d_sp, row_len, pkg, b_cls, d_aseg, M_act, lk,
                            seg_stride, (size_t)sp->stride, sp->pad_bins, inv_df,
                            thr, fp16_centre, d_nsurv, d_surv, cur_cap);
                    } else {
                        k_incoh_slide_small_u1<float, 4><<<grd, blk, 0, stream>>>(
                            (const float *)d_sp, row_len, pkg, b_cls, d_aseg, M_act, lk,
                            seg_stride, (size_t)sp->stride, sp->pad_bins, inv_df,
                            thr, 0.0f, d_nsurv, d_surv, cur_cap);
                    }
                } else {
                    unsigned gx2 = (unsigned)((max_nk + 511) / 512);
                    dim3 grd(gx2, (unsigned)b_cls, 1);
                    if (use_fp16) {
                        k_incoh_slide_small_u1<__half, 2><<<grd, blk, 0, stream>>>(
                            (const __half *)d_sp, row_len, pkg, b_cls, d_aseg, M_act, lk,
                            seg_stride, (size_t)sp->stride, sp->pad_bins, inv_df,
                            thr, fp16_centre, d_nsurv, d_surv, cur_cap);
                    } else {
                        k_incoh_slide_small_u1<float, 2><<<grd, blk, 0, stream>>>(
                            (const float *)d_sp, row_len, pkg, b_cls, d_aseg, M_act, lk,
                            seg_stride, (size_t)sp->stride, sp->pad_bins, inv_df,
                            thr, 0.0f, d_nsurv, d_surv, cur_cap);
                    }
                }
            } else if (q0_stride == 1 || use_deint) {
                unsigned gx = (unsigned)((max_nk + 1023) / 1024);
                unsigned gy = (unsigned)((b_cls + 3) / 4);
                int swap_xy = (gx <= 65535u && gy >= 16u) ? 1 : 0;
                dim3 grd = swap_xy ? dim3(gy, gx, 1) : dim3(gx, gy, 1);
                const void *sp_ptr = use_deint ? d_sp_deint : d_sp;
                int32_t q0_arg = use_deint ? q0_stride : 1;
                if (use_u8_screen) {
                    const int blk_u8 = 128; /* 8 bins per thread, 1024 bins per block */
                    if (u8_any_sat) {
                        k_incoh_slide4_u8<1><<<grd, blk_u8, 0, stream>>>(
                            (const uint8_t *)d_sp_u8, (const float *)sp_ptr, row_len,
                            (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, swap_xy, cls_base_arg,
                            q0_arg, sub_stride_deint,
                            (const int64_t *)d_rb, (const int64_t *)d_bo_or_xb,
                            (const int32_t *)d_klo, (const int32_t *)d_khi,
                            u8_C, thr, d_nsurv, d_surv, cur_cap);
                    } else {
                        k_incoh_slide4_u8<0><<<grd, blk_u8, 0, stream>>>(
                            (const uint8_t *)d_sp_u8, (const float *)sp_ptr, row_len,
                            (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, swap_xy, cls_base_arg,
                            q0_arg, sub_stride_deint,
                            (const int64_t *)d_rb, (const int64_t *)d_bo_or_xb,
                            (const int32_t *)d_klo, (const int32_t *)d_khi,
                            u8_C, thr, d_nsurv, d_surv, cur_cap);
                    }
                } else if (use_fp16) {
                    k_incoh_slide4<__half><<<grd, blk, 0, stream>>>(
                        (const __half *)sp_ptr, row_len, (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, swap_xy, cls_base_arg,
                        q0_arg, sub_stride_deint,
                        (const int64_t *)d_rb, (const int64_t *)d_bo_or_xb, (const int32_t *)d_klo, (const int32_t *)d_khi,
                        thr, fp16_centre, d_nsurv, d_surv, cur_cap);
                } else {
                    k_incoh_slide4<float><<<grd, blk, 0, stream>>>(
                        (const float *)sp_ptr, row_len, (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, swap_xy, cls_base_arg,
                        q0_arg, sub_stride_deint,
                        (const int64_t *)d_rb, (const int64_t *)d_bo_or_xb, (const int32_t *)d_klo, (const int32_t *)d_khi,
                        thr, 0.0f, d_nsurv, d_surv, cur_cap);
                }
            } else if (q0_stride > 1) {
                unsigned gx = (unsigned)((max_nk + 511) / 512);
                unsigned gy = (unsigned)((b_cls + 3) / 4);
                int swap_xy = (gx <= 65535u && gy >= 16u) ? 1 : 0;
                dim3 grd = swap_xy ? dim3(gy, gx, 1) : dim3(gx, gy, 1);
                if (use_fp16) {
                    k_incoh_slide_strided4<__half><<<grd, blk, 0, stream>>>(
                        (const __half *)d_sp, row_len, (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, q0_stride, swap_xy, cls_base_arg,
                        (const int64_t *)d_rb, (const int64_t *)d_bo_or_xb, (const int32_t *)d_klo, (const int32_t *)d_khi,
                        thr, fp16_centre, d_nsurv, d_surv, cur_cap);
                } else {
                    k_incoh_slide_strided4<float><<<grd, blk, 0, stream>>>(
                        (const float *)d_sp, row_len, (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, q0_stride, swap_xy, cls_base_arg,
                        (const int64_t *)d_rb, (const int64_t *)d_bo_or_xb, (const int32_t *)d_klo, (const int32_t *)d_khi,
                        thr, 0.0f, d_nsurv, d_surv, cur_cap);
                }
            } else {
                unsigned gy2 = (unsigned)((max_nk + 511) / 512);
                dim3 grd((unsigned)((b_cls + 3) / 4), gy2, 1);
                if (use_fp16) {
                    k_incoh_slide_frac4<__half><<<grd, blk, 0, stream>>>(
                        (const __half *)d_sp, row_len, (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, f_step_unit,
                        use_i32_fast, (const uint2 *)d_fmeta,
                        (const int64_t *)d_rb, (const double *)d_bo_or_xb, (const int32_t *)d_klo, (const int32_t *)d_khi,
                        thr, fp16_centre, d_nsurv, d_surv, cur_cap);
                } else {
                    k_incoh_slide_frac4<float><<<grd, blk, 0, stream>>>(
                        (const float *)d_sp, row_len, (const vn_id_cls_desc_t *)d_cls, b_cls, M_act, f_step_unit,
                        use_i32_fast, (const uint2 *)d_fmeta,
                        (const int64_t *)d_rb, (const double *)d_bo_or_xb, (const int32_t *)d_klo, (const int32_t *)d_khi,
                        thr, 0.0f, d_nsurv, d_surv, cur_cap);
                }
            }
            if (inline_cap > 0 && pin_inline) {
                cudaMemcpyAsync(pin_inline, d_surv_pkg, inline_bytes, cudaMemcpyDeviceToHost, stream);
            } else {
                cudaMemcpyAsync(pin_inline ? (int32_t *)pin_inline : &h_nsurv, d_nsurv, sizeof(int32_t),
                                cudaMemcpyDeviceToHost, stream);
            }
            if (cudaStreamSynchronize(stream) != cudaSuccess) {
                cleanup_all();
                return VN_EINTERNAL;
            }
            if (pin_inline) h_nsurv = *(const int32_t *)pin_inline;
            if (h_nsurv <= cur_cap) break;
            max_surv = h_nsurv;
        }

        if (h_nsurv > 0) {
            int32_t next_est = h_nsurv + (h_nsurv >> 2) + 4096;
            if (next_est > learned_max_surv) learned_max_surv = next_est;
            if (use_gpu_acc) {
                if (q0_stride < 1 && c_off != 0) {
                    unsigned ga = (unsigned)((h_nsurv + 255) / 256);
                    k_id_add_coff<<<ga, 256, 0, stream>>>(d_all_surv + n_all_survs, h_nsurv, (int32_t)c_off);
                }
                n_all_survs += h_nsurv;
            } else {
                if (n_all_survs + h_nsurv > cap_all_survs) {
                    int64_t ncap = (n_all_survs + h_nsurv) * 2;
                    if (c_off + b_cls < n_cls) {
                        int64_t est_tot = (int64_t)((double)(n_all_survs + h_nsurv) * (double)n_cls /
                                                    (double)(c_off + b_cls) * 1.15) + 4096;
                        if (est_tot > ncap) ncap = est_tot;
                    }
                    if (ncap < 1024) ncap = 1024;
                    vn_id_surv_gpu_t *na = own_raw_survs
                        ? (vn_id_surv_gpu_t *)realloc(raw_survs, (size_t)ncap * sizeof(*na))
                        : (vn_id_surv_gpu_t *)malloc((size_t)ncap * sizeof(*na));
                    if (!na) { cleanup_all(); return VN_ENOMEM; }
                    if (!own_raw_survs && n_all_survs > 0) {
                        memcpy(na, stk_raw, (size_t)n_all_survs * sizeof(*na));
                    }
                    raw_survs = na; cap_all_survs = ncap; own_raw_survs = 1;
                }
                vn_id_surv_gpu_t *dst_raw = raw_survs + n_all_survs;
                if (inline_cap > 0 && pin_inline && h_nsurv <= inline_cap) {
                    const vn_id_surv_gpu_t *src_in = (const vn_id_surv_gpu_t *)(pin_inline + 16u);
                    for (int32_t i = 0; i < h_nsurv; i++) {
                        dst_raw[i].cls_idx = (int32_t)c_off + src_in[i].cls_idx;
                        dst_raw[i].k = src_in[i].k;
                        dst_raw[i].stat = src_in[i].stat;
                    }
                } else {
                    size_t tmp_bytes = (size_t)h_nsurv * sizeof(vn_id_surv_gpu_t);
                    size_t pin_cap = high_vram ? (64ULL << 20) : (4ULL << 20);
                    vn_id_surv_gpu_t *pin_tmp = (tmp_bytes <= pin_cap) ? (vn_id_surv_gpu_t *)vn_gpu_staging_get(tmp_bytes) : NULL;
                    if (pin_tmp) {
                        cudaMemcpyAsync(pin_tmp, d_surv, tmp_bytes, cudaMemcpyDeviceToHost, stream);
                        cudaStreamSynchronize(stream);
                        for (int32_t i = 0; i < h_nsurv; i++) {
                            dst_raw[i].cls_idx = (int32_t)c_off + pin_tmp[i].cls_idx;
                            dst_raw[i].k = pin_tmp[i].k;
                            dst_raw[i].stat = pin_tmp[i].stat;
                        }
                    } else {
                        cudaMemcpyAsync(dst_raw, d_surv, tmp_bytes, cudaMemcpyDeviceToHost, stream);
                        cudaStreamSynchronize(stream);
                        if (c_off != 0) {
                            for (int32_t i = 0; i < h_nsurv; i++) dst_raw[i].cls_idx += (int32_t)c_off;
                        }
                    }
                }
                n_all_survs += h_nsurv;
            }
        }
    }

    /* Release the uint8 screen and de-interleaved spectrum copies before the survivor radix-sort scratch. */
    if (d_sp_u8) {
        vn_gpu_free(d_sp_u8, d_sp_u8_bytes);
        d_sp_u8 = NULL; d_sp_u8_bytes = 0;
    }
    if (d_sp_deint && !id_deint_guard_legacy()) {
        vn_gpu_free(d_sp_deint, d_sp_deint_bytes);
        d_sp_deint = NULL; d_sp_deint_bytes = 0;
    }

    if (!out->stat || out->t.cap < n_all_survs) {
        int64_t need = n_all_survs > 0 ? n_all_survs : (out->t.cap > 0 ? out->t.cap : 1);
        st = vn_survivors_alloc(arena, need, out->stage, out);
        if (st != VN_OK) { cleanup_all(); return st; }
    }
    out->t.n = n_all_survs;

    /* Fast path: GPU canonical sort + chunked SoA materialization directly into out->t (zero host 10-array permute!) */
    int gpu_sorted_done = 0;
    if (n_all_survs > 4096 && n_all_survs <= (int64_t)INT32_MAX && n_cls <= (int64_t)INT32_MAX) {
        int64_t clo[4] = {INT64_MAX, INT64_MAX, INT64_MAX, INT64_MAX};
        int64_t chi[4] = {INT64_MIN, INT64_MIN, INT64_MIN, INT64_MIN};
        if (gpu_cls_enum) {
            for (int d = 0; d < 4; d++) { clo[d] = gpu_clo[d]; chi[d] = gpu_chi[d]; }
        } else {
            for (int64_t i = 0; i < n_cls; i++) {
                int64_t a0 = h_cls[i].c0_lo;
                int64_t b0 = a0 + (int64_t)(h_cls[i].nk_col - 1) * (int64_t)h_cls[i].c0_step;
                if (a0 < clo[0]) clo[0] = a0;
                if (b0 > chi[0]) chi[0] = b0;
                if (h_cls[i].c1 < clo[1]) clo[1] = h_cls[i].c1;
                if (h_cls[i].c1 > chi[1]) chi[1] = h_cls[i].c1;
                if (h_cls[i].c2 < clo[2]) clo[2] = h_cls[i].c2;
                if (h_cls[i].c2 > chi[2]) chi[2] = h_cls[i].c2;
                if (h_cls[i].c3 < clo[3]) clo[3] = h_cls[i].c3;
                if (h_cls[i].c3 > chi[3]) chi[3] = h_cls[i].c3;
            }
        }
        int bits[4], tot_bits = 0;
        for (int d = 0; d < 4; d++) {
            uint64_t spn = (uint64_t)(chi[d] - clo[d]);
            int b = 1;
            while (b < 64 && ((1ULL << b) - 1ULL) < spn) b++;
            bits[d] = b;
            tot_bits += b;
        }
        if (tot_bits <= 64) {
            int32_t ns32 = (int32_t)n_all_survs;
            size_t sort_tb = 0;
            cub::DeviceRadixSort::SortPairs((void *)NULL, sort_tb, (uint64_t *)NULL, (uint64_t *)NULL,
                                            (int32_t *)NULL, (int32_t *)NULL, ns32, 0, tot_bits, stream);
            size_t cls_all_b = (size_t)n_cls * sizeof(vn_id_cls_desc_t);
            size_t raw_all_b = (size_t)ns32 * sizeof(vn_id_surv_gpu_t);
            size_t ok0 = 0;
            size_t ok1 = VN_ROUND_UP(ok0 + (size_t)ns32 * sizeof(uint64_t), 64);
            size_t ov0 = VN_ROUND_UP(ok1 + (size_t)ns32 * sizeof(uint64_t), 64);
            size_t ov1 = VN_ROUND_UP(ov0 + (size_t)ns32 * sizeof(int32_t), 64);
            size_t otb = VN_ROUND_UP(ov1 + (size_t)ns32 * sizeof(int32_t), 64);
            size_t ws2_b = otb + sort_tb + 64u;
            int32_t chunk_n = (ns32 < 524288) ? ns32 : 524288;
            size_t ws3_b = (size_t)chunk_n * (4u * sizeof(int32_t) + 3u * sizeof(double) + sizeof(float)) + 512u;

            void *d_cls_all = d_cls_all_buf;
            void *d_raw_all = use_gpu_acc ? (void *)d_all_surv : NULL;
            void *d_ws2 = NULL, *d_ws3 = NULL;
            int ok_bufs = 1;
            if (!d_cls_all) ok_bufs = ok_bufs && (vn_gpu_scratch_get(0, cls_all_b, &d_cls_all) == VN_OK);
            if (!d_raw_all) ok_bufs = ok_bufs && (vn_gpu_scratch_get(1, raw_all_b, &d_raw_all) == VN_OK);
            ok_bufs = ok_bufs && (vn_gpu_scratch_get(2, ws2_b, &d_ws2) == VN_OK) &&
                                 (vn_gpu_scratch_get(3, ws3_b, &d_ws3) == VN_OK);
            if (ok_bufs) {
                if (!d_cls_all_buf) cudaMemcpyAsync(d_cls_all, h_cls, cls_all_b, cudaMemcpyHostToDevice, stream);
                if (!use_gpu_acc)   cudaMemcpyAsync(d_raw_all, raw_survs, raw_all_b, cudaMemcpyHostToDevice, stream);

                uint8_t *w2 = (uint8_t *)d_ws2;
                uint64_t *d_k0 = (uint64_t *)(w2 + ok0);
                uint64_t *d_k1 = (uint64_t *)(w2 + ok1);
                int32_t  *d_v0 = (int32_t *)(w2 + ov0);
                int32_t  *d_v1 = (int32_t *)(w2 + ov1);
                void     *d_tb = (void *)(w2 + otb);

                int sh2 = bits[3];
                int sh1 = sh2 + bits[2];
                int sh0 = sh1 + bits[1];
                unsigned grd_k = (unsigned)((ns32 + 255) / 256);
                k_id_surv_sort_keys<<<grd_k, 256, 0, stream>>>(
                    (const vn_id_surv_gpu_t *)d_raw_all, (const vn_id_cls_desc_t *)d_cls_all,
                    ns32, clo[0], clo[1], clo[2], clo[3], sh0, sh1, sh2, d_k0, d_v0);
                cub::DeviceRadixSort::SortPairs(d_tb, sort_tb, d_k0, d_k1, d_v0, d_v1, ns32, 0, tot_bits, stream);

                uint8_t *w3 = (uint8_t *)d_ws3;
                size_t oc0 = 0;
                size_t oc1 = VN_ROUND_UP(oc0 + (size_t)chunk_n * sizeof(int32_t), 64);
                size_t oc2 = VN_ROUND_UP(oc1 + (size_t)chunk_n * sizeof(int32_t), 64);
                size_t oc3 = VN_ROUND_UP(oc2 + (size_t)chunk_n * sizeof(int32_t), 64);
                size_t ol0 = VN_ROUND_UP(oc3 + (size_t)chunk_n * sizeof(int32_t), 64);
                size_t ol1 = VN_ROUND_UP(ol0 + (size_t)chunk_n * sizeof(double), 64);
                size_t ol2 = VN_ROUND_UP(ol1 + (size_t)chunk_n * sizeof(double), 64);
                size_t ost = VN_ROUND_UP(ol2 + (size_t)chunk_n * sizeof(double), 64);
                size_t soa_b = ost + (size_t)chunk_n * sizeof(float);
                int32_t *dc0 = (int32_t *)(w3 + oc0), *dc1 = (int32_t *)(w3 + oc1);
                int32_t *dc2 = (int32_t *)(w3 + oc2), *dc3 = (int32_t *)(w3 + oc3);
                double  *dl0 = (double *)(w3 + ol0),  *dl1 = (double *)(w3 + ol1), *dl2 = (double *)(w3 + ol2);
                float   *dst = (float *)(w3 + ost);
                size_t soa_stride = VN_ROUND_UP(soa_b, 64);
                int dbl_pin = (high_vram && ns32 > chunk_n && 2u * soa_stride <= (64ULL << 20)) ? 1 : 0;
                uint8_t *pin_soa = (high_vram && soa_stride <= (64ULL << 20))
                    ? (uint8_t *)vn_gpu_staging_get(dbl_pin ? (2u * soa_stride) : soa_stride) : NULL;
                cudaEvent_t ev_soa[2] = {NULL, NULL};
                if (dbl_pin && pin_soa) {
                    cudaEventCreateWithFlags(&ev_soa[0], cudaEventDisableTiming);
                    cudaEventCreateWithFlags(&ev_soa[1], cudaEventDisableTiming);
                }
                int prev_slot = -1;
                int32_t prev_off = 0, prev_cn = 0, cur_slot = 0;

                for (int32_t off = 0; off < ns32; off += chunk_n) {
                    int32_t cn = (off + chunk_n <= ns32) ? chunk_n : (ns32 - off);
                    unsigned grd_c = (unsigned)((cn + 255) / 256);
                    k_id_materialize_soa<<<grd_c, 256, 0, stream>>>(
                        (const vn_id_surv_gpu_t *)d_raw_all, (const vn_id_cls_desc_t *)d_cls_all,
                        d_v1, off, cn, bank->gen[0][0], dc0, dc1, dc2, dc3, dl0, dl1, dl2, dst);
                    if (dbl_pin && pin_soa) {
                        /* Double-buffered pinned D2H: GPU materializes+DMAs chunk c into slot cur while CPU copies prev! */
                        uint8_t *pcur = pin_soa + (size_t)cur_slot * soa_stride;
                        cudaMemcpyAsync(pcur, w3, soa_b, cudaMemcpyDeviceToHost, stream);
                        cudaEventRecord(ev_soa[cur_slot], stream);
                        if (prev_slot >= 0) {
                            cudaEventSynchronize(ev_soa[prev_slot]);
                            uint8_t *pprev = pin_soa + (size_t)prev_slot * soa_stride;
                            memcpy(out->t.c[0] + prev_off, pprev + oc0, (size_t)prev_cn * sizeof(int32_t));
                            memcpy(out->t.c[1] + prev_off, pprev + oc1, (size_t)prev_cn * sizeof(int32_t));
                            memcpy(out->t.c[2] + prev_off, pprev + oc2, (size_t)prev_cn * sizeof(int32_t));
                            memcpy(out->t.c[3] + prev_off, pprev + oc3, (size_t)prev_cn * sizeof(int32_t));
                            memcpy(out->t.lam[0] + prev_off, pprev + ol0, (size_t)prev_cn * sizeof(double));
                            memcpy(out->t.lam[1] + prev_off, pprev + ol1, (size_t)prev_cn * sizeof(double));
                            memcpy(out->t.lam[2] + prev_off, pprev + ol2, (size_t)prev_cn * sizeof(double));
                            memcpy(out->stat + prev_off, pprev + ost, (size_t)prev_cn * sizeof(float));
                        }
                        prev_slot = cur_slot; prev_off = off; prev_cn = cn;
                        cur_slot ^= 1;
                    } else if (pin_soa) {
                        cudaMemcpyAsync(pin_soa, w3, soa_b, cudaMemcpyDeviceToHost, stream);
                        if (cudaStreamSynchronize(stream) != cudaSuccess) break;
                        memcpy(out->t.c[0] + off, pin_soa + oc0, (size_t)cn * sizeof(int32_t));
                        memcpy(out->t.c[1] + off, pin_soa + oc1, (size_t)cn * sizeof(int32_t));
                        memcpy(out->t.c[2] + off, pin_soa + oc2, (size_t)cn * sizeof(int32_t));
                        memcpy(out->t.c[3] + off, pin_soa + oc3, (size_t)cn * sizeof(int32_t));
                        memcpy(out->t.lam[0] + off, pin_soa + ol0, (size_t)cn * sizeof(double));
                        memcpy(out->t.lam[1] + off, pin_soa + ol1, (size_t)cn * sizeof(double));
                        memcpy(out->t.lam[2] + off, pin_soa + ol2, (size_t)cn * sizeof(double));
                        memcpy(out->stat + off, pin_soa + ost, (size_t)cn * sizeof(float));
                    } else {
                        cudaMemcpyAsync(out->t.c[0] + off, dc0, (size_t)cn * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->t.c[1] + off, dc1, (size_t)cn * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->t.c[2] + off, dc2, (size_t)cn * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->t.c[3] + off, dc3, (size_t)cn * sizeof(int32_t), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->t.lam[0] + off, dl0, (size_t)cn * sizeof(double), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->t.lam[1] + off, dl1, (size_t)cn * sizeof(double), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->t.lam[2] + off, dl2, (size_t)cn * sizeof(double), cudaMemcpyDeviceToHost, stream);
                        cudaMemcpyAsync(out->stat + off, dst, (size_t)cn * sizeof(float), cudaMemcpyDeviceToHost, stream);
                    }
                }
                if (dbl_pin && pin_soa) {
                    if (prev_slot >= 0) {
                        cudaEventSynchronize(ev_soa[prev_slot]);
                        uint8_t *pprev = pin_soa + (size_t)prev_slot * soa_stride;
                        memcpy(out->t.c[0] + prev_off, pprev + oc0, (size_t)prev_cn * sizeof(int32_t));
                        memcpy(out->t.c[1] + prev_off, pprev + oc1, (size_t)prev_cn * sizeof(int32_t));
                        memcpy(out->t.c[2] + prev_off, pprev + oc2, (size_t)prev_cn * sizeof(int32_t));
                        memcpy(out->t.c[3] + prev_off, pprev + oc3, (size_t)prev_cn * sizeof(int32_t));
                        memcpy(out->t.lam[0] + prev_off, pprev + ol0, (size_t)prev_cn * sizeof(double));
                        memcpy(out->t.lam[1] + prev_off, pprev + ol1, (size_t)prev_cn * sizeof(double));
                        memcpy(out->t.lam[2] + prev_off, pprev + ol2, (size_t)prev_cn * sizeof(double));
                        memcpy(out->stat + prev_off, pprev + ost, (size_t)prev_cn * sizeof(float));
                    }
                    cudaEventDestroy(ev_soa[0]);
                    cudaEventDestroy(ev_soa[1]);
                }
                if (cudaStreamSynchronize(stream) == cudaSuccess) {
                    memset(out->t.parent, 0xFF, (size_t)ns32 * sizeof(int64_t));
                    memset(out->flags, 0, (size_t)ns32 * sizeof(uint32_t));
                    memset(out->cluster, 0, (size_t)ns32 * sizeof(uint32_t));
                    if (out->aux) memset(out->aux, 0, (size_t)ns32 * sizeof(int32_t));
                    if (bank->shift_id == 0) {
                        memset(out->t.shift_id, 0, (size_t)ns32 * sizeof(uint32_t));
                    } else {
                        for (int32_t i = 0; i < ns32; i++) out->t.shift_id[i] = bank->shift_id;
                    }
                    gpu_sorted_done = 1;
                } else {
                    cudaGetLastError();
                }
            }
        }
    }

    if (!gpu_sorted_done && n_all_survs > 0) {
        if (gpu_cls_enum && !own_h_cls && d_cls_all_buf) {
            h_cls = (vn_id_cls_desc_t *)malloc((size_t)n_cls * sizeof(vn_id_cls_desc_t));
            if (!h_cls) { cleanup_all(); return VN_ENOMEM; }
            own_h_cls = 1;
            cudaMemcpyAsync(h_cls, d_cls_all_buf, d_cls_all_bytes, cudaMemcpyDeviceToHost, stream);
            cudaStreamSynchronize(stream);
        }
        if (use_gpu_acc) {
            raw_survs = (vn_id_surv_gpu_t *)malloc((size_t)n_all_survs * sizeof(*raw_survs));
            if (!raw_survs) { cleanup_all(); return VN_ENOMEM; }
            own_raw_survs = 1;
            cudaMemcpyAsync(raw_survs, d_all_surv, (size_t)n_all_survs * sizeof(*raw_survs),
                            cudaMemcpyDeviceToHost, stream);
            cudaStreamSynchronize(stream);
        }
        if (n_all_survs <= 4096) {
            id_host_surv_t *hs = (id_host_surv_t *)malloc((size_t)n_all_survs * sizeof(*hs));
            if (!hs) { cleanup_all(); return VN_ENOMEM; }
            for (int64_t i = 0; i < n_all_survs; i++) {
                const vn_id_cls_desc_t *C = &h_cls[raw_survs[i].cls_idx];
                int32_t kc = raw_survs[i].k * C->c0_step;
                hs[i].c[0] = C->c0_lo + kc; hs[i].c[1] = C->c1; hs[i].c[2] = C->c2; hs[i].c[3] = C->c3;
                hs[i].lam[0] = C->f0 + (double)kc * bank->gen[0][0];
                hs[i].lam[1] = C->fd; hs[i].lam[2] = C->fdd;
                hs[i].stat = raw_survs[i].stat;
            }
            if (n_all_survs > 1) qsort(hs, (size_t)n_all_survs, sizeof(*hs), cmp_id_host_surv);
            for (int64_t i = 0; i < n_all_survs; i++) {
                for (int d = 0; d < VN_NDIM; d++) out->t.c[d][i] = hs[i].c[d];
                for (int d = 0; d < VN_NPHYS; d++) out->t.lam[d][i] = hs[i].lam[d];
                out->t.parent[i] = -1; out->t.shift_id[i] = bank->shift_id;
                out->stat[i] = hs[i].stat; out->flags[i] = 0; out->cluster[i] = 0;
                if (out->aux) out->aux[i] = 0;
            }
            free(hs);
        } else {
            for (int64_t i = 0; i < n_all_survs; i++) {
                const vn_id_cls_desc_t *C = &h_cls[raw_survs[i].cls_idx];
                int32_t kc = raw_survs[i].k * C->c0_step;
                out->t.c[0][i] = C->c0_lo + kc; out->t.c[1][i] = C->c1;
                out->t.c[2][i] = C->c2; out->t.c[3][i] = C->c3;
                out->t.lam[0][i] = C->f0 + (double)kc * bank->gen[0][0];
                out->t.lam[1][i] = C->fd; out->t.lam[2][i] = C->fdd;
                out->t.parent[i] = -1; out->t.shift_id[i] = bank->shift_id;
                out->stat[i] = raw_survs[i].stat; out->flags[i] = 0; out->cluster[i] = 0;
                if (out->aux) out->aux[i] = 0;
            }
            vn_status sst = vn_gpu_survivors_sort(out, arena);
            if (sst != VN_OK) sst = vn_survivors_sort_arena(out, arena);
            if (sst != VN_OK) { cleanup_all(); return sst; }
        }
    }
    cleanup_all();

    vn_count(cnt, VN_U_TEMPLATE, total_tpl);
    vn_count(cnt, VN_U_SUM_TERM, total_tpl * (uint64_t)M_act);
    return VN_OK;
}

/* ---- shared device-resident launch for INCOH_DIRECT list (slots 4 only; leaves slots 8, 9 untouched) ----------- */
static vn_status incoh_direct_list_launch_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                              const double *d_f, const double *d_fd, const double *d_fdd,
                                              int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                              int already_sorted, float *d_stat, vn_counters *cnt, cudaStream_t stream) {
    const int32_t N = spec->N;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const size_t seg_stride = (size_t)sp->n_col * (size_t)sp->stride;
    const size_t sp_bytes = (size_t)sp->n_seg * seg_stride * sizeof(float);
    const double inv_df = (double)sp->P * sp->T_seg;

    const int use_fp16 = vn_gpu_should_use_fp16_combine(spec, sp);
    float fp16_centre = 0.0f;
    void *d_sp = NULL;
    vn_status st;
    if (use_fp16) {
        size_t sp_elems = (size_t)sp->n_seg * seg_stride;
        st = vn_gpu_res_get_ro_fp16(sp->data, sp_elems, VN_GPU_FP16_CENTRE, &d_sp, &fp16_centre);
    } else {
        st = vn_gpu_res_get_ro(sp->data, sp_bytes, &d_sp);
    }
    if (st != VN_OK) return st;

    int32_t M_act = 0;
    int64_t k0_ref = 0;
    vn_id_act_seg_t *d_aseg = NULL;
    vn_id_col_lk_t lk;
    if ((st = id_ensure_meta(sp, N, stream, &M_act, &k0_ref, &d_aseg, &lk)) != VN_OK) return st;

    if (M_act == 0) {
        cudaMemsetAsync(d_stat, 0, (size_t)n_tpl * sizeof(float), stream);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
        return VN_OK;
    }

    const int use_fast_gather = (all_fdd_zero && g_id_uniform && !lk.has_col_shift) ? 1 : 0;
    const int sm_cnt = vn_gpu_sm_count();
    const int use_1blk_sort = (n_tpl <= ((sm_cnt >= 64) ? 2048 : 8192)) ? 1 : 0;
    size_t stat_bytes = (size_t)n_tpl * sizeof(float);
    size_t key_bytes = (size_t)n_tpl * sizeof(uint64_t);
    size_t idx_bytes = (size_t)n_tpl * sizeof(int32_t);

    const double *eff_fd = (use_fast_gather && all_fd_eq) ? NULL : d_fd;
    const unsigned blk = 256;
    unsigned gx = (unsigned)((n_tpl + blk - 1) / blk);
    int32_t *d_idx_out = NULL;

    /* Step 1: GPU locality sort by (fd, f_bin) — skipped when already_sorted==1 (children emitted in (c1,c2,c0) order!) */
    if (!already_sorted) {
        size_t cub_tmp_bytes = 0;
        size_t sort_buf_bytes = ((idx_bytes + 63u) & ~63u);
        if (!use_1blk_sort) {
            cub::DeviceRadixSort::SortPairs(NULL, cub_tmp_bytes, (uint64_t *)NULL, (uint64_t *)NULL,
                                            (int32_t *)NULL, (int32_t *)NULL, (int)n_tpl, 0, 64, stream);
            sort_buf_bytes = 2 * ((key_bytes + 15) & ~15u) + 2 * ((idx_bytes + 15) & ~15u) +
                             ((cub_tmp_bytes + 63) & ~63u) + 128;
        }
        void *d_sort = NULL;
        if ((st = vn_gpu_scratch_get(4, sort_buf_bytes, &d_sort)) != VN_OK) return st;

        if (use_1blk_sort) {
            d_idx_out = (int32_t *)d_sort;
            if (n_tpl <= 4096) {
                k_incoh_child_block_sort<256, 16><<<1, 256, 0, stream>>>(
                    d_f, eff_fd, (int32_t)n_tpl, inv_df, k0_ref, sp->pad_bins, d_idx_out);
            } else {
                k_incoh_child_block_sort<512, 16><<<1, 512, 0, stream>>>(
                    d_f, eff_fd, (int32_t)n_tpl, inv_df, k0_ref, sp->pad_bins, d_idx_out);
            }
        } else {
            char *sp_p = (char *)d_sort;
            uint64_t *d_keys_in  = (uint64_t *)sp_p; sp_p += ((key_bytes + 15) & ~15u);
            uint64_t *d_keys_out = (uint64_t *)sp_p; sp_p += ((key_bytes + 15) & ~15u);
            int32_t  *d_idx_in   = (int32_t *)sp_p;  sp_p += ((idx_bytes + 15) & ~15u);
            d_idx_out            = (int32_t *)sp_p;  sp_p += ((idx_bytes + 15) & ~15u);
            void     *d_cub_tmp  = (void *)sp_p;
            k_incoh_child_keys<<<gx, blk, 0, stream>>>(
                d_f, eff_fd, n_tpl, inv_df, k0_ref, sp->pad_bins, d_keys_in, d_idx_in);
            cub::DeviceRadixSort::SortPairs(d_cub_tmp, cub_tmp_bytes, d_keys_in, d_keys_out,
                                            d_idx_in, d_idx_out, (int)n_tpl, 0, 64, stream);
        }
    }

    /* Step 2: Coalesced sorted gather */
    if (use_fast_gather) {
        const unsigned blk2 = 128;
        unsigned gx2 = (unsigned)((n_tpl + blk2 - 1) / blk2);
        int32_t n_chunks = 1;
        if (M_act >= 64) {
            unsigned target_blks = (unsigned)((sm_cnt > 0 ? sm_cnt : 30) * 8);
            if (target_blks < 240u) target_blks = 240u;
            int32_t target_y = (int32_t)((target_blks + gx2 - 1u) / gx2);
            int32_t max_ch = (sm_cnt >= 64) ? 64 : 32;
            n_chunks = target_y;
            if (n_chunks > M_act / 32) n_chunks = M_act / 32;
            if (n_chunks > max_ch) n_chunks = max_ch;
            if (n_chunks < 1) n_chunks = 1;
        }
        if (n_chunks > 1) cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
        dim3 grd(gx2, (unsigned)n_chunks, 1);
        if (use_fp16) {
            k_incoh_child_gather_fast_2d<__half><<<grd, blk2, 0, stream>>>(
                (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, n_chunks, g_id_h_glob, g_id_all_k0_eq, g_id_all_u_zero, g_id_k0_0,
                g_id_all_cont_s, g_id_s_start0, lk,
                d_f, eff_fd, fd_const, d_idx_out, n_tpl, fp16_centre, d_stat);
        } else {
            k_incoh_child_gather_fast_2d<float><<<grd, blk2, 0, stream>>>(
                (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, n_chunks, g_id_h_glob, g_id_all_k0_eq, g_id_all_u_zero, g_id_k0_0,
                g_id_all_cont_s, g_id_s_start0, lk,
                d_f, eff_fd, fd_const, d_idx_out, n_tpl, 0.0f, d_stat);
        }
    } else if (all_fdd_zero && !lk.has_col_shift) {
        const unsigned blk2 = 128;
        unsigned gx2 = (unsigned)((n_tpl + blk2 - 1) / blk2);
        int32_t n_chunks = 1;
        if (M_act >= 64) {
            unsigned target_blks = (unsigned)((sm_cnt > 0 ? sm_cnt : 30) * 8);
            if (target_blks < 240u) target_blks = 240u;
            int32_t target_y = (int32_t)((target_blks + gx2 - 1u) / gx2);
            int32_t max_ch = (sm_cnt >= 64) ? 64 : 32;
            n_chunks = target_y;
            if (n_chunks > M_act / 32) n_chunks = M_act / 32;
            if (n_chunks > max_ch) n_chunks = max_ch;
            if (n_chunks < 1) n_chunks = 1;
        }
        if (n_chunks > 1) cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
        dim3 grd(gx2, (unsigned)n_chunks, 1);
        const double *eff_fd_nf = all_fd_eq ? NULL : d_fd;
        if (use_fp16) {
            k_incoh_child_gather_nofdd_2d<__half><<<grd, blk2, 0, stream>>>(
                (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, n_chunks, lk, d_f, eff_fd_nf, fd_const, d_idx_out, n_tpl, fp16_centre, d_stat);
        } else {
            k_incoh_child_gather_nofdd_2d<float><<<grd, blk2, 0, stream>>>(
                (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, n_chunks, lk, d_f, eff_fd_nf, fd_const, d_idx_out, n_tpl, 0.0f, d_stat);
        }
    } else if (M_act >= 128 &&
               (n_tpl < (int64_t)((sm_cnt > 0 ? sm_cnt : 30) * 512) ||
                ((size_t)M_act * seg_stride * (use_fp16 ? sizeof(uint16_t) : sizeof(float)) > (24ULL << 20)))) {
        int32_t max_ch = (sm_cnt >= 64) ? 64 : 16;
        int32_t n_chunks = M_act / 64;
        size_t sp_act_bytes = (size_t)M_act * seg_stride * (use_fp16 ? sizeof(uint16_t) : sizeof(float));
        if (n_tpl >= (int64_t)((sm_cnt > 0 ? sm_cnt : 30) * 512) && sp_act_bytes > (24ULL << 20)) {
            /* L2-tile segments so each blockIdx.y slice (~16 MiB) stays hot in A100 L2 across all templates! */
            int32_t l2_ch = (int32_t)((sp_act_bytes + (16ULL << 20) - 1) / (16ULL << 20));
            if (l2_ch < n_chunks) n_chunks = l2_ch;
        }
        if (n_chunks > max_ch) n_chunks = max_ch;
        if (n_chunks < 2) n_chunks = 2;
        int32_t chunk_sz = (M_act + n_chunks - 1) / n_chunks;
        cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
        dim3 grd(gx, (unsigned)n_chunks, 1);
        if (use_fp16) {
            k_incoh_child_gather_2d<__half><<<grd, blk, 0, stream>>>(
                (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, chunk_sz, lk,
                d_f, d_fd, d_fdd, d_idx_out, n_tpl, fp16_centre, d_stat);
        } else {
            k_incoh_child_gather_2d<float><<<grd, blk, 0, stream>>>(
                (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, chunk_sz, lk,
                d_f, d_fd, d_fdd, d_idx_out, n_tpl, 0.0f, d_stat);
        }
    } else {
        if (use_fp16) {
            k_incoh_child_gather_1d<__half><<<gx, blk, 0, stream>>>(
                (const __half *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, lk,
                d_f, d_fd, d_fdd, d_idx_out, n_tpl, fp16_centre, d_stat);
        } else {
            k_incoh_child_gather_1d<float><<<gx, blk, 0, stream>>>(
                (const float *)d_sp, seg_stride, (size_t)sp->stride, row_len, sp->pad_bins, inv_df,
                d_aseg, M_act, lk,
                d_f, d_fd, d_fdd, d_idx_out, n_tpl, 0.0f, d_stat);
        }
    }
    if (cudaGetLastError() != cudaSuccess) return VN_EINTERNAL;

    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
    vn_count(cnt, VN_U_SUM_TERM, (uint64_t)n_tpl * (uint64_t)M_act);
    return VN_OK;
}

extern "C" vn_status vn_gpu_incoh_direct_list_dev_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                                     const double *d_f, const double *d_fd, const double *d_fdd,
                                                     int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                                     int already_sorted, float *d_stat, vn_counters *cnt) {
    if (!spec || !sp || n_tpl < 0 || (n_tpl > 0 && (!d_f || !d_fd || !d_fdd || !d_stat))) return VN_EINVAL;
    if (sp->emit != VN_EMIT_POWER || !sp->data || !sp->t_mid || sp->n_seg < spec->N) return VN_EINVAL;
    if (n_tpl == 0) return VN_OK;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    return incoh_direct_list_launch_dev(spec, sp, d_f, d_fd, d_fdd, n_tpl, all_fdd_zero, all_fd_eq, fd_const,
                                        already_sorted, d_stat, cnt, stream);
}

extern "C" vn_status vn_gpu_incoh_direct_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                                  const double *d_f, const double *d_fd, const double *d_fdd,
                                                  int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                                  float *d_stat, vn_counters *cnt) {
    return vn_gpu_incoh_direct_list_dev_ex(spec, sp, d_f, d_fd, d_fdd, n_tpl, all_fdd_zero, all_fd_eq, fd_const,
                                           0, d_stat, cnt);
}

/* ---- public entry point 2: vn_gpu_incoh_direct_list (CUB GPU radix sort + coalesced child gather) --------------- */
extern "C" vn_status vn_gpu_incoh_direct_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                              const vn_templates *tpl, float *stat, vn_counters *cnt) {
    if (!spec || !sp || !tpl || (!stat && tpl->n > 0)) return VN_EINVAL;
    if (sp->emit != VN_EMIT_POWER || !sp->data || !sp->t_mid || sp->n_seg < spec->N) return VN_EINVAL;
    if (tpl->n == 0) return VN_OK;

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    int64_t n_tpl = tpl->n;
    size_t d_bytes = (size_t)n_tpl * sizeof(double);
    size_t d_al = (d_bytes + 63u) & ~63u;
    size_t stat_bytes = (size_t)n_tpl * sizeof(float);
    size_t stat_al = (stat_bytes + 63u) & ~63u;

    /* Fast host check for fdd == 0 & constant fd (skips unnecessary H2D + enables zero-fp64 fast gather!). */
    int all_fdd_zero = 1, all_fd_eq = 1;
    const double *h_fd = tpl->lam[1];
    const double *h_fdd = tpl->lam[2];
    const double fd_const = h_fd[0];
    for (int64_t i = 0; i < n_tpl; i++) {
        if (h_fdd[i] != 0.0) { all_fdd_zero = 0; break; }
    }
    if (all_fdd_zero) {
        for (int64_t i = 1; i < n_tpl; i++) {
            if (h_fd[i] != fd_const) { all_fd_eq = 0; break; }
        }
    } else {
        all_fd_eq = 0;
    }

    int32_t M_act = 0;
    int64_t k0_ref = 0;
    vn_id_act_seg_t *d_aseg = NULL;
    vn_id_col_lk_t lk;
    if ((st = id_ensure_meta(sp, spec->N, stream, &M_act, &k0_ref, &d_aseg, &lk)) != VN_OK) return st;
    if (M_act == 0) {
        memset(stat, 0, stat_bytes);
        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
        return VN_OK;
    }

    const int use_fast_gather = (all_fdd_zero && g_id_uniform && !lk.has_col_shift) ? 1 : 0;
    const int need_fd_h2d = (!use_fast_gather || !all_fd_eq) ? 1 : 0;
    const int need_fdd_h2d = (!use_fast_gather) ? 1 : 0;
    const size_t h2d_bytes = (1u + (size_t)need_fd_h2d + (size_t)need_fdd_h2d) * d_al;

    void *d_tpl_pkg = NULL, *d_stat = NULL;
    if ((st = vn_gpu_scratch_get(0, h2d_bytes, &d_tpl_pkg)) != VN_OK ||
        (st = vn_gpu_scratch_get(3, stat_al, &d_stat)) != VN_OK) {
        return st;
    }
    double *d_f = (double *)d_tpl_pkg;
    double *d_fd = need_fd_h2d ? (double *)((char *)d_tpl_pkg + d_al) : NULL;
    double *d_fdd = need_fdd_h2d ? (double *)((char *)d_tpl_pkg + (need_fd_h2d ? 2u : 1u) * d_al) : NULL;

    size_t stage_need = h2d_bytes + stat_al;
    uint8_t *pin_buf = (stage_need <= (32ULL << 20)) ? (uint8_t *)vn_gpu_staging_get(stage_need) : NULL;
    float *pin_stat = pin_buf ? (float *)(pin_buf + h2d_bytes) : NULL;

    if (pin_buf) {
        memcpy(pin_buf, tpl->lam[0], d_bytes);
        if (need_fd_h2d) memcpy(pin_buf + d_al, h_fd, d_bytes);
        if (need_fdd_h2d) memcpy(pin_buf + (need_fd_h2d ? 2u : 1u) * d_al, h_fdd, d_bytes);
        cudaMemcpyAsync(d_tpl_pkg, pin_buf, h2d_bytes, cudaMemcpyHostToDevice, stream);
    } else {
        cudaMemcpyAsync(d_f, tpl->lam[0], d_bytes, cudaMemcpyHostToDevice, stream);
        if (need_fd_h2d) cudaMemcpyAsync(d_fd, h_fd, d_bytes, cudaMemcpyHostToDevice, stream);
        if (need_fdd_h2d) cudaMemcpyAsync(d_fdd, h_fdd, d_bytes, cudaMemcpyHostToDevice, stream);
    }

    st = incoh_direct_list_launch_dev(spec, sp, d_f, d_fd, d_fdd, n_tpl, all_fdd_zero, all_fd_eq, fd_const,
                                      0, (float *)d_stat, cnt, stream);
    if (st != VN_OK) return st;

    if (pin_stat) {
        cudaMemcpyAsync(pin_stat, d_stat, stat_bytes, cudaMemcpyDeviceToHost, stream);
        if (cudaStreamSynchronize(stream) != cudaSuccess) return VN_EINTERNAL;
        memcpy(stat, pin_stat, stat_bytes);
    } else {
        cudaMemcpyAsync(stat, d_stat, stat_bytes, cudaMemcpyDeviceToHost, stream);
        if (cudaStreamSynchronize(stream) != cudaSuccess) return VN_EINTERNAL;
    }
    return VN_OK;
}
