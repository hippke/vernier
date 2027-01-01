/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_coh_segcomb.cu -- CUDA implementation of COH_SEGCOMB (rec, sincos, d4, xfft, auto).
 *
 * High-throughput fp32-tolerance equivalent of src/combine/coh_segcomb.c:
 *  - fp64 phase re-anchoring every 32 segments (prec.h R6) with fp32 cubic phasor recurrence
 *    and fp32 complex FMA accumulation in registers;
 *  - adaptive warp-group parallelism (1, 8, or 16 threads per template via warp shuffle reduction)
 *    to saturate all 30 SMs even on small child batches with large G (b1e16/b1e18: G=2496) or N;
 *  - supports nearest-bin (rec/sincos/xfft) and 4-tap matched Dirichlet (d4 / P=1);
 *  - supports multi-detector (n_det_out >= 1), multi-column (uniform 1D & general 2D), subbin_u, k0, gaps.
 */
#include <cuda_runtime.h>
#include <cub/cub.cuh>

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ---- packed per-segment metadata (compact, L1/L2 friendly) ------------------------------------------------------ */
typedef struct {
    double t_mid;
    double u_s;
    double col_fd_u;
    int64_t k0;
    int64_t half_minus_u_fp; /* round((0.5 - u_s) * 2^32) for fp64-free 32.32 fixed-point bin stepping */
    float2 col_u_ph;         /* (cos(pi*col_fd_u*col_dfd*m2), sin(pi*col_fd_u*col_dfd*m2)) */
    float col_fd_u_f;        /* fp32 mirror of col_fd_u for guarded fp32 uniform_1d column lookup */
    float A, B, C;
    int32_t active;
} vn_gpu_seg_meta_t;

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
    const float2 *col_phasor; /* (cos(pi*col_fd*m2), sin(pi*col_fd*m2)) */
} vn_gpu_col_lk_t;

typedef struct {
    int32_t uniform;
    double h;
} vn_gpu_blk_info_t;

/* ---- device helpers --------------------------------------------------------------------------------------------- */
__device__ __forceinline__ int32_t dev_col_find(const vn_gpu_col_lk_t *lk, double fd_loc, double fdd) {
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
        if (dist2 < best_d2) {
            best_d2 = dist2;
            best = c;
        }
    }
    return best;
}

__device__ __forceinline__ int32_t dev_col_find_seg(const vn_gpu_col_lk_t *lk, double col_fd_u,
                                                    double fd_loc, double fdd) {
    if (lk->n_col <= 1 || !lk->col_fd) return 0;
    if (!lk->has_col_shift) return dev_col_find(lk, fd_loc, fdd);
    if (lk->uniform_1d) {
        int32_t ci = (int32_t)floor((fd_loc - lk->fd0) * lk->inv_dfd - col_fd_u + 0.5);
        if (ci < 0) ci = 0;
        if (ci >= lk->n_col) ci = lk->n_col - 1;
        return ci;
    }
    return dev_col_find(lk, fd_loc - col_fd_u * lk->col_dfd, fdd);
}

/* Exact-guarded fp32 uniform_1d column lookup (falls back to exact fp64 near half-integer boundaries). */
__device__ __forceinline__ int32_t dev_col_find_fast_lin(const vn_gpu_col_lk_t *lk, int use_fp_col,
                                                         float c0_f, float dc_f, int32_t j_off,
                                                         float col_fd_u_f, double col_fd_u,
                                                         double fd, double fdd, double t_mid) {
    if (use_fp_col) {
        float vc = fmaf((float)j_off, dc_f, c0_f) - col_fd_u_f + 0.5f;
        float fl_l = floorf(vc - 5.0e-4f), fl_h = floorf(vc + 5.0e-4f);
        if (fl_l == fl_h) {
            int32_t ci = (int32_t)fl_l;
            if (ci < 0) ci = 0;
            if (ci >= lk->n_col) ci = lk->n_col - 1;
            return ci;
        }
    }
    return dev_col_find_seg(lk, col_fd_u, fd + fdd * t_mid, fdd);
}

__device__ __forceinline__ float2 dev_col_phasor_seg(const vn_gpu_col_lk_t *lk, int32_t ci, float2 col_u_ph) {
    float2 cp = __ldg(lk->col_phasor + ci);
    if (!lk->has_col_shift) return cp;
    return make_float2(fmaf(cp.x, col_u_ph.x, -cp.y * col_u_ph.y),
                       fmaf(cp.x, col_u_ph.y,  cp.y * col_u_ph.x));
}

__device__ __forceinline__ float4 dev_load_fab(const float4 *__restrict__ sp_data4, size_t det_stride4,
                                               size_t seg_stride4, size_t col_stride4, int32_t n_det_out,
                                               int32_t s, int32_t ci, int64_t b) {
    size_t base = (size_t)s * seg_stride4 + (size_t)ci * col_stride4 + (size_t)b;
    float4 v = __ldg(sp_data4 + base);
    if (n_det_out > 1) {
        for (int32_t d = 1; d < n_det_out; d++) {
            float4 vd = __ldg(sp_data4 + (size_t)d * det_stride4 + base);
            v.x += vd.x; v.y += vd.y; v.z += vd.z; v.w += vd.w;
        }
    }
    return v;
}

__device__ __forceinline__ double dev_assemble_2f(double far, double fai, double fbr, double fbi,
                                                  double A, double B, double C) {
    double D = A * B - C * C;
    if (D <= 1.0e-12 * (A * B + 1.0e-300)) return 0.0;
    return 2.0 * (B * (far * far + fai * fai) + A * (fbr * fbr + fbi * fbi) - 2.0 * C * (far * fbr + fai * fbi)) / D;
}

/* Block 2F from fp32-ACCUMULATED norms (A, B, C). The CPU sums the fp64 per-segment norms and drops a block with
 * D = AB - C^2 <= 1e-12 AB (assemble_2f). A rank-1 block (e.g. a block left with one active single-detector segment:
 * D/AB ~ 1e-14 in fp64) shows D ~ 1e-7 AB of pure fp32 rounding here; re-testing those rounded inputs in fp64 against
 * 1e-12 (the former fallback) passed and added a spurious positive "2F" to every template, noise included (+0.6 % mean
 * stage statistic on a gapped braking-wedge design). fp32 sums cannot resolve D below SC_DEGEN_REL AB, so such a block
 * is degenerate on the GPU as on the CPU (0). Only near-rank-1 blocks with 1e-12 < D/AB <= SC_DEGEN_REL (none in the
 * final designs) are treated differently from the CPU. */
#define SC_DEGEN_REL 1.0e-5
__device__ __forceinline__ float dev_assemble_2f_f32(float far, float fai, float fbr, float fbi,
                                                     float A, float B, float C) {
    float D = fmaf(A, B, -C * C);
    if (D > (float)SC_DEGEN_REL * (A * B + 1.0e-30f)) {
        float pA = fmaf(far, far, fai * fai);
        float pB = fmaf(fbr, fbr, fbi * fbi);
        float pC = fmaf(far, fbr, fai * fbi);
        return 2.0f * fmaf(B, pA, fmaf(A, pB, -2.0f * C * pC)) / D;
    }
    return 0.0f;
}

/* fp64 assembly of fp32-accumulated norms (same degeneracy rule as dev_assemble_2f_f32). */
__device__ __forceinline__ double dev_assemble_2f_f32in(float far, float fai, float fbr, float fbi,
                                                        float A, float B, float C) {
    double Ad = (double)A, Bd = (double)B, Cd = (double)C;
    double D = Ad * Bd - Cd * Cd;
    if (D <= SC_DEGEN_REL * (Ad * Bd + 1.0e-300)) return 0.0;
    double r = far, i = fai, br = fbr, bi = fbi;
    return 2.0 * (Bd * (r * r + i * i) + Ad * (br * br + bi * bi) - 2.0 * Cd * (r * br + i * bi)) / D;
}

/* combine.stat == 1 (lmax2): per-block whitening w = sqrt(2) M^{-1/2} (Fa, Fb) and 2x2 Hermitian W = sum w w^H */
__device__ __forceinline__ int dev_lmax_whiten_f32(float A, float B, float C, float &p, float &q, float &r) {
    float D = fmaf(A, B, -C * C);
    if (D <= (float)SC_DEGEN_REL * (A * B + 1.0e-30f)) {
        p = q = r = 0.0f;
        return 0;
    }
    float sd = sqrtf(D);
    float t = sqrtf(A + B + 2.0f * sd);
    float k = 1.4142135623730950488f / (t * sd);
    p = (B + sd) * k;
    q = (A + sd) * k;
    r = -C * k;
    return 1;
}

__device__ __forceinline__ void dev_lmax_acc_pqr(float &W11, float &W22, float &Wre, float &Wim,
                                                 float far, float fai, float fbr, float fbi,
                                                 float p, float q, float r) {
    float w1r = fmaf(p, far, r * fbr);
    float w1i = fmaf(p, fai, r * fbi);
    float w2r = fmaf(r, far, q * fbr);
    float w2i = fmaf(r, fai, q * fbi);
    W11 = fmaf(w1r, w1r, fmaf(w1i, w1i, W11));
    W22 = fmaf(w2r, w2r, fmaf(w2i, w2i, W22));
    Wre = fmaf(w1r, w2r, fmaf(w1i, w2i, Wre));
    Wim = fmaf(w1i, w2r, fmaf(-w1r, w2i, Wim));
}

__device__ __forceinline__ void dev_lmax_acc_abc(float &W11, float &W22, float &Wre, float &Wim,
                                                 float far, float fai, float fbr, float fbi,
                                                 float A, float B, float C) {
    float p, q, r;
    if (dev_lmax_whiten_f32(A, B, C, p, q, r)) {
        dev_lmax_acc_pqr(W11, W22, Wre, Wim, far, fai, fbr, fbi, p, q, r);
    }
}

__device__ __forceinline__ float dev_lmax_final_f32(float W11, float W22, float Wre, float Wim) {
    float h = 0.5f * (W11 - W22);
    return 0.5f * (W11 + W22) + sqrtf(fmaf(h, h, fmaf(Wre, Wre, Wim * Wim)));
}

__device__ __forceinline__ void dev_lmax_emit(int32_t n_chunks, int64_t orig_q,
                                              float W11, float W22, float Wre, float Wim,
                                              float *__restrict__ stat_out, float4 *__restrict__ w4_out) {
    if (n_chunks == 1) {
        stat_out[orig_q] = dev_lmax_final_f32(W11, W22, Wre, Wim);
    } else {
        atomicAdd(&w4_out[orig_q].x, W11);
        atomicAdd(&w4_out[orig_q].y, W22);
        atomicAdd(&w4_out[orig_q].z, Wre);
        atomicAdd(&w4_out[orig_q].w, Wim);
    }
}

__global__ void k_segcomb_lmax_finalize(const float4 *__restrict__ w4, int64_t n_tpl, float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    float4 w = w4[q];
    stat_out[q] = dev_lmax_final_f32(w.x, w.y, w.z, w.w);
}

__device__ __forceinline__ float dev_sinc_f(float x) {
    if (fabsf(x) < 1.0e-6f) return 1.0f;
    float s, c;
    sincospif(x, &s, &c);
    return s / (3.14159265358979323846f * x);
}

/* Re-anchor cubic midpoint phase recurrence in fp64 (prec.h R6) into fp32 phasors. */
__device__ __forceinline__ void dev_reanchor(double f, double fd, double fdd, double m2, double a, double h,
                                             float &zr, float &zi, float &w1r, float &w1i,
                                             float &w2r, float &w2i, float &w3r, float &w3i) {
    double ph0 = f * a + 0.5 * fd * a * a + (fdd / 6.0) * a * a * a + 0.5 * (fd + fdd * a) * m2;
    double d1 = f * h + fd * (a + 0.5 * h) * h +
                fdd * (3.0 * a * a + 3.0 * a * h + h * h) * (h / 6.0) + 0.5 * fdd * h * m2;
    double d2 = fd * h * h + fdd * (a + h) * h * h;
    double d3 = fdd * h * h * h;
    ph0 -= floor(ph0 + 0.5);
    d1 -= floor(d1 + 0.5);
    d2 -= floor(d2 + 0.5);
    d3 -= floor(d3 + 0.5);
    sincospif(-2.0f * (float)ph0, &zi, &zr);
    sincospif(-2.0f * (float)d1, &w1i, &w1r);
    sincospif(-2.0f * (float)d2, &w2i, &w2r);
    sincospif(-2.0f * (float)d3, &w3i, &w3r);
}

/* Evaluate one contiguous segment range [s_beg, s_end) of a coherent block (nearest-bin variant). */
__device__ __forceinline__ void dev_eval_seg_range_nearest(
    const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4, size_t col_stride4,
    int32_t n_det_out, int64_t row_len, int32_t pad_bins, double inv_df, double m2,
    const vn_gpu_seg_meta_t *__restrict__ smeta, const vn_gpu_col_lk_t *lk,
    int32_t s_beg, int32_t s_end, int use_rec, double h,
    double f, double fd, double fdd,
    float &far, float &fai, float &fbr, float &fbi, float &A, float &B, float &C) {

    const int single_col = (lk->n_col <= 1);
    float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f, w3r = 1.0f, w3i = 0.0f;

    if (use_rec) {
        const int has_fdd = (fdd != 0.0);
        const int has_fd  = (fd != 0.0) || has_fdd;
        const int32_t reanch_mask = has_fdd ? 31 : 63;
        int32_t ci_fixed = 0;
        float cp_x = 1.0f, cp_y = 0.0f;
        const int use_fixed_col = (!single_col && !has_fdd && !lk->has_col_shift);
        if (use_fixed_col) {
            ci_fixed = dev_col_find(lk, fd, 0.0);
            float2 cp = __ldg(lk->col_phasor + ci_fixed);
            cp_x = cp.x; cp_y = cp.y;
        }
        int64_t k0_anc = 0, x_fp = 0, dx1_fp = 0, dx2_fp = 0;
        int use_fp_bin = 0;

        for (int32_t s = s_beg; s < s_end; s++) {
            if (((s - s_beg) & reanch_mask) == 0) {
                double t_a = smeta[s].t_mid;
                dev_reanchor(f, fd, fdd, m2, t_a, h, zr, zi, w1r, w1i, w2r, w2i, w3r, w3i);
                if (use_fixed_col) {
                    /* Fold constant column midpoint phasor directly into (zr, zi) once per anchor! */
                    float tr = zr * cp_x - zi * cp_y;
                    zi = zr * cp_y + zi * cp_x;
                    zr = tr;
                }
                k0_anc = smeta[s].k0;
                double x0_rel = fma(0.5 * t_a * t_a, fdd, fma(t_a, fd, f)) * inv_df - (double)k0_anc;
                double dx1 = ((fd + fdd * t_a) * h + 0.5 * fdd * h * h) * inv_df;
                use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7) ? 1 : 0;
                if (use_fp_bin) {
                    x_fp = (int64_t)llround(x0_rel * 4294967296.0);
                    dx1_fp = (int64_t)llround(dx1 * 4294967296.0);
                    dx2_fp = has_fdd ? (int64_t)llround(fdd * h * h * inv_df * 4294967296.0) : 0;
                }
            }
            const vn_gpu_seg_meta_t M = smeta[s];
            if (M.active) {
                int64_t b;
                if (use_fp_bin) {
                    int64_t v = x_fp + M.half_minus_u_fp;
                    if (((uint32_t)(v + 256LL)) < 512u) {
                        double t = M.t_mid;
                        double nu = fma(0.5 * t * t, fdd, fma(t, fd, f));
                        b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                    } else {
                        b = (v >> 32) + (k0_anc - M.k0) + (int64_t)pad_bins;
                    }
                } else {
                    double t = M.t_mid;
                    double nu = fma(0.5 * t * t, fdd, fma(t, fd, f));
                    b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                }
                if ((uint64_t)b < (uint64_t)row_len) {
                    int32_t ci = ci_fixed;
                    float cr = zr, sr = zi;
                    if (!single_col && (has_fdd || lk->has_col_shift)) {
                        ci = dev_col_find_seg(lk, M.col_fd_u, fd + fdd * M.t_mid, fdd);
                        float2 cp = dev_col_phasor_seg(lk, ci, M.col_u_ph);
                        cr = zr * cp.x - zi * cp.y;
                        sr = zr * cp.y + zi * cp.x;
                    }
                    float4 z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, s, ci, b);
                    far = fmaf(z.x, cr, fmaf(-z.y, sr, far));
                    fai = fmaf(z.x, sr, fmaf( z.y, cr, fai));
                    fbr = fmaf(z.z, cr, fmaf(-z.w, sr, fbr));
                    fbi = fmaf(z.z, sr, fmaf( z.w, cr, fbi));
                    A += M.A;
                    B += M.B;
                    C += M.C;
                }
            }
            if (use_fp_bin) {
                x_fp += dx1_fp;
                if (has_fdd) dx1_fp += dx2_fp;
            }
            float tr = zr * w1r - zi * w1i;
            zi = zr * w1i + zi * w1r;
            zr = tr;
            if (has_fd) {
                tr = w1r * w2r - w1i * w2i;
                w1i = w1r * w2i + w1i * w2r;
                w1r = tr;
                if (has_fdd) {
                    tr = w2r * w3r - w2i * w3i;
                    w2i = w2r * w3i + w2i * w3r;
                    w2r = tr;
                }
            }
        }
    } else {
        for (int32_t s = s_beg; s < s_end; s++) {
            const vn_gpu_seg_meta_t M = smeta[s];
            if (!M.active) continue;
            double t = M.t_mid;
            double fds = fd + fdd * t;
            int32_t ci = single_col ? 0 : dev_col_find_seg(lk, M.col_fd_u, fds, fdd);
            double nu = fma(0.5 * t * t, fdd, fma(t, fd, f));
            int64_t b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
            if (b < 0 || b >= row_len) continue;
            double col_fd = ((!single_col && lk->col_fd) ? lk->col_fd[ci] : 0.0) +
                            (lk->has_col_shift ? M.col_fd_u * lk->col_dfd : 0.0);
            double cyc = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * (fds - col_fd) * m2;
            cyc -= floor(cyc + 0.5);
            float sr, cr;
            sincospif(-2.0f * (float)cyc, &sr, &cr);
            float4 z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, s, ci, b);
            far = fmaf(z.x, cr, fmaf(-z.y, sr, far));
            fai = fmaf(z.x, sr, fmaf( z.y, cr, fai));
            fbr = fmaf(z.z, cr, fmaf(-z.w, sr, fbr));
            fbi = fmaf(z.z, sr, fmaf( z.w, cr, fbi));
            A += M.A;
            B += M.B;
            C += M.C;
        }
    }
}

__device__ __forceinline__ uint64_t dev_frac_to_u64(double x) {
    double f = x - floor(x);
    double scaled = f * 4294967296.0;
    double hi = floor(scaled);
    double lo = floor((scaled - hi) * 4294967296.0 + 0.5);
    uint64_t uhi = (uint64_t)hi;
    uint64_t ulo = (uint64_t)lo;
    if (ulo >= 4294967296ULL) { uhi += 1ULL; ulo = 0ULL; }
    return (uhi << 32) | ulo;
}

/* ---- 1-block in-smem 11-bit integer bin radix sort (3x fewer passes than float32 sort!) ------------------------- */
template <int BLOCK_THREADS, int ITEMS>
__global__ void k_segcomb_block_sort_bin(const double *__restrict__ lam_f, int32_t n_tpl,
                                         double inv_df, int64_t pad_minus_k0, int64_t row_len, int32_t sort_bits,
                                         double *__restrict__ f_out, int32_t *__restrict__ perm_out) {
    typedef cub::BlockRadixSort<uint32_t, BLOCK_THREADS, ITEMS, int32_t> BlockSort;
    __shared__ typename BlockSort::TempStorage temp_storage;

    const uint32_t sentinel = (1u << sort_bits) - 1u;
    uint32_t keys[ITEMS];
    int32_t vals[ITEMS];
    const int tid = (int)threadIdx.x;
    #pragma unroll
    for (int i = 0; i < ITEMS; i++) {
        int32_t idx = tid * ITEMS + i;
        if (idx < n_tpl) {
            int64_t b = (int64_t)floor(lam_f[idx] * inv_df + 0.5) + pad_minus_k0;
            keys[i] = ((uint64_t)b < (uint64_t)row_len) ? (uint32_t)b : (sentinel - 1u);
            vals[i] = idx;
        } else {
            keys[i] = sentinel;
            vals[i] = -1;
        }
    }
    BlockSort(temp_storage).Sort(keys, vals, 0, sort_bits);

    #pragma unroll
    for (int i = 0; i < ITEMS; i++) {
        int32_t pos = tid * ITEMS + i;
        if (pos < n_tpl) {
            int32_t orig = vals[i];
            perm_out[pos] = orig;
            f_out[pos] = lam_f[orig];
        }
    }
}

/* ---- 1-block in-shared-memory frequency sort (4K: <256,16>, 8K: <512,16>): coalesces bin gathers! -------------- */
template <int BLOCK_THREADS, int ITEMS>
__global__ void k_segcomb_block_sort(const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                     int32_t n_tpl, double *__restrict__ f_out, double *__restrict__ fd_out,
                                     int32_t *__restrict__ perm_out) {
    typedef cub::BlockRadixSort<float, BLOCK_THREADS, ITEMS, int32_t> BlockSort;
    __shared__ typename BlockSort::TempStorage temp_storage;

    float keys[ITEMS];
    int32_t vals[ITEMS];
    const int tid = (int)threadIdx.x;
    #pragma unroll
    for (int i = 0; i < ITEMS; i++) {
        int32_t idx = tid * ITEMS + i;
        if (idx < n_tpl) {
            keys[i] = (float)lam_f[idx];
            vals[i] = idx;
        } else {
            keys[i] = 3.402823466e+38f; /* FLT_MAX: sorts to end */
            vals[i] = -1;
        }
    }
    BlockSort(temp_storage).Sort(keys, vals);

    #pragma unroll
    for (int i = 0; i < ITEMS; i++) {
        int32_t pos = tid * ITEMS + i;
        if (pos < n_tpl) {
            int32_t orig = vals[i];
            perm_out[pos] = orig;
            f_out[pos] = lam_f[orig];
            if (lam_fd && fd_out) fd_out[pos] = lam_fd[orig];
        }
    }
}

/* ---- Ultra-fast fd==0, fdd==0, uniform, all_active, all_k0_eq, all_u_zero kernels ------------------------------ *
 * Zero smeta loads, zero A/B/C accumulation, zero fp64 divisions (precomputed babc = (2B/D, 2A/D, -4C/D)),         *
 * 4x-unrolled __ldg prefetch for full memory-level parallelism & <= 40 regs for 100% SM occupancy!                 */
__device__ __forceinline__ void dev_fd0_accum_run(const float4 *__restrict__ p_start, size_t seg_stride4,
                                                  int32_t j_base, int32_t count,
                                                  uint64_t &ph_u64, uint64_t d1_u64,
                                                  float w1r, float w1i, float cp_x, float cp_y, int has_col,
                                                  float &zr, float &zi,
                                                  float &far, float &fai, float &fbr, float &fbi) {
    const float u32_to_neg2 = -4.6566128730773926e-10f;
    const float4 *p = p_start;
    int32_t j = 0;
    while (j < count) {
        if (((j_base + j) & 63) == 0) {
            sincospif((float)(uint32_t)(ph_u64 >> 32) * u32_to_neg2, &zi, &zr);
            if (has_col) {
                float tr = fmaf(zr, cp_x, -zi * cp_y);
                zi = fmaf(zr, cp_y, zi * cp_x);
                zr = tr;
            }
            ph_u64 += 64ULL * d1_u64;
        }
        int32_t until_anch = 64 - ((j_base + j) & 63);
        int32_t rem = count - j;
        int32_t run = (rem < until_anch) ? rem : until_anch;
        int32_t k = 0;
        for (; k + 4 <= run; k += 4) {
            float4 z0 = __ldg(p);
            float4 z1 = __ldg(p + seg_stride4);
            float4 z2 = __ldg(p + 2u * seg_stride4);
            float4 z3 = __ldg(p + 3u * seg_stride4);
            p += 4u * seg_stride4;

            far = fmaf(z0.x, zr, fmaf(-z0.y, zi, far));
            fai = fmaf(z0.x, zi, fmaf( z0.y, zr, fai));
            fbr = fmaf(z0.z, zr, fmaf(-z0.w, zi, fbr));
            fbi = fmaf(z0.z, zi, fmaf( z0.w, zr, fbi));
            float tr = fmaf(zr, w1r, -zi * w1i);
            zi = fmaf(zr, w1i, zi * w1r);
            zr = tr;

            far = fmaf(z1.x, zr, fmaf(-z1.y, zi, far));
            fai = fmaf(z1.x, zi, fmaf( z1.y, zr, fai));
            fbr = fmaf(z1.z, zr, fmaf(-z1.w, zi, fbr));
            fbi = fmaf(z1.z, zi, fmaf( z1.w, zr, fbi));
            tr = fmaf(zr, w1r, -zi * w1i);
            zi = fmaf(zr, w1i, zi * w1r);
            zr = tr;

            far = fmaf(z2.x, zr, fmaf(-z2.y, zi, far));
            fai = fmaf(z2.x, zi, fmaf( z2.y, zr, fai));
            fbr = fmaf(z2.z, zr, fmaf(-z2.w, zi, fbr));
            fbi = fmaf(z2.z, zi, fmaf( z2.w, zr, fbi));
            tr = fmaf(zr, w1r, -zi * w1i);
            zi = fmaf(zr, w1i, zi * w1r);
            zr = tr;

            far = fmaf(z3.x, zr, fmaf(-z3.y, zi, far));
            fai = fmaf(z3.x, zi, fmaf( z3.y, zr, fai));
            fbr = fmaf(z3.z, zr, fmaf(-z3.w, zi, fbr));
            fbi = fmaf(z3.z, zi, fmaf( z3.w, zr, fbi));
            tr = fmaf(zr, w1r, -zi * w1i);
            zi = fmaf(zr, w1i, zi * w1r);
            zr = tr;
        }
        for (; k < run; k++) {
            float4 z0 = __ldg(p);
            p += seg_stride4;
            far = fmaf(z0.x, zr, fmaf(-z0.y, zi, far));
            fai = fmaf(z0.x, zi, fmaf( z0.y, zr, fai));
            fbr = fmaf(z0.z, zr, fmaf(-z0.w, zi, fbr));
            fbi = fmaf(z0.z, zi, fmaf( z0.w, zr, fbi));
            float tr = fmaf(zr, w1r, -zi * w1i);
            zi = fmaf(zr, w1i, zi * w1r);
            zr = tr;
        }
        j += run;
    }
}

__global__ __launch_bounds__(128, 8)
void k_segcomb_fd0_1d(const float4 *__restrict__ col_base, size_t seg_stride4,
                      int64_t row_len, int64_t pad_minus_k0, double inv_df,
                      int32_t s_start, int32_t N, int32_t G, double t_start, double h_glob,
                      float cp_x, float cp_y, int has_col,
                      const float4 *__restrict__ babc, const double *__restrict__ lam_f,
                      const int32_t *__restrict__ perm_in, int64_t n_tpl, float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    const int64_t dst_q = perm_in ? (int64_t)perm_in[q] : q;

    const double f = lam_f[q];
    const int64_t b = (int64_t)floor(f * inv_df + 0.5) + pad_minus_k0;
    if ((uint64_t)b >= (uint64_t)row_len) {
        stat_out[dst_q] = 0.0f;
        return;
    }

    const float u32_to_neg2 = -4.6566128730773926e-10f;
    uint64_t ph_u64 = dev_frac_to_u64(f * t_start);
    uint64_t d1_u64 = dev_frac_to_u64(f * h_glob);
    float w1r, w1i, zr = 1.0f, zi = 0.0f;
    sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);

    const float4 *p = col_base + (size_t)s_start * seg_stride4 + (size_t)b;
    float stat_sum = 0.0f;
    int32_t j_base = 0;
    for (int32_t g = 0; g < N; g++) {
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        dev_fd0_accum_run(p, seg_stride4, j_base, G, ph_u64, d1_u64, w1r, w1i, cp_x, cp_y, has_col,
                          zr, zi, far, fai, fbr, fbi);
        p += (size_t)G * seg_stride4;
        j_base += G;
        float4 coef = __ldg(babc + g);
        float pA = fmaf(far, far, fai * fai);
        float pB = fmaf(fbr, fbr, fbi * fbi);
        float pC = fmaf(far, fbr, fai * fbi);
        stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
    }
    stat_out[dst_q] = stat_sum;
}

__global__ __launch_bounds__(128, 8)
void k_segcomb_fd0_2d_n(const float4 *__restrict__ col_base, size_t seg_stride4,
                        int64_t row_len, int64_t pad_minus_k0, double inv_df,
                        int32_t s_start, int32_t N, int32_t G, int32_t n_chunks,
                        double t_start, double h_glob, float cp_x, float cp_y, int has_col,
                        const float4 *__restrict__ babc, const double *__restrict__ lam_f,
                        const int32_t *__restrict__ perm_in, int64_t n_tpl, float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const int32_t ch = (int32_t)blockIdx.y;
    if (q >= n_tpl || ch >= n_chunks) return;

    const int32_t g_beg = (ch * N) / n_chunks;
    const int32_t g_end = ((ch + 1) * N) / n_chunks;
    if (g_beg >= g_end) return;

    const int64_t dst_q = perm_in ? (int64_t)perm_in[q] : q;
    const double f = lam_f[q];
    const int64_t b = (int64_t)floor(f * inv_df + 0.5) + pad_minus_k0;
    if ((uint64_t)b >= (uint64_t)row_len) {
        if (n_chunks == 1) stat_out[dst_q] = 0.0f;
        return;
    }

    const int32_t seg_off = g_beg * G;
    const double t_a = t_start + (double)seg_off * h_glob;
    const float u32_to_neg2 = -4.6566128730773926e-10f;
    uint64_t ph_u64 = dev_frac_to_u64(f * t_a);
    uint64_t d1_u64 = dev_frac_to_u64(f * h_glob);
    float w1r, w1i, zr = 1.0f, zi = 0.0f;
    sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);

    const float4 *p = col_base + (size_t)(s_start + seg_off) * seg_stride4 + (size_t)b;
    float stat_sum = 0.0f;
    int32_t j_base = 0;
    for (int32_t g = g_beg; g < g_end; g++) {
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        dev_fd0_accum_run(p, seg_stride4, j_base, G, ph_u64, d1_u64, w1r, w1i, cp_x, cp_y, has_col,
                          zr, zi, far, fai, fbr, fbi);
        p += (size_t)G * seg_stride4;
        j_base += G;
        float4 coef = __ldg(babc + g);
        float pA = fmaf(far, far, fai * fai);
        float pB = fmaf(fbr, fbr, fbi * fbi);
        float pC = fmaf(far, fbr, fai * fbi);
        stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
    }
    if (n_chunks == 1) stat_out[dst_q] = stat_sum;
    else atomicAdd(&stat_out[dst_q], stat_sum);
}

__global__ __launch_bounds__(128, 8)
void k_segcomb_fd0_2d_g(const float4 *__restrict__ col_base, size_t seg_stride4,
                        int64_t row_len, int64_t pad_minus_k0, double inv_df,
                        int32_t s_start, int32_t N, int32_t G, int32_t n_chunks,
                        double t_start, double h_glob, float cp_x, float cp_y, int has_col,
                        const float4 *__restrict__ babc, const double *__restrict__ lam_f,
                        const int32_t *__restrict__ perm_in, int64_t n_tpl,
                        float4 *__restrict__ part4_out, int *__restrict__ d_done,
                        float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const int32_t by = (int32_t)blockIdx.y;
    const int32_t g = by / n_chunks;
    const int32_t ch = by % n_chunks;

    if (q < n_tpl && g < N) {
        const int32_t loc_beg = (ch * G) / n_chunks;
        const int32_t loc_end = ((ch + 1) * G) / n_chunks;
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        if (loc_beg < loc_end) {
            const double f = lam_f[q];
            const int64_t b = (int64_t)floor(f * inv_df + 0.5) + pad_minus_k0;
            if ((uint64_t)b < (uint64_t)row_len) {
                const int32_t seg_off = g * G + loc_beg;
                const double t_a = t_start + (double)seg_off * h_glob;
                const float u32_to_neg2 = -4.6566128730773926e-10f;
                uint64_t ph_u64 = dev_frac_to_u64(f * t_a);
                uint64_t d1_u64 = dev_frac_to_u64(f * h_glob);
                float w1r, w1i, zr = 1.0f, zi = 0.0f;
                sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);

                const float4 *p = col_base + (size_t)(s_start + seg_off) * seg_stride4 + (size_t)b;
                dev_fd0_accum_run(p, seg_stride4, 0, loc_end - loc_beg, ph_u64, d1_u64, w1r, w1i,
                                  cp_x, cp_y, has_col, zr, zi, far, fai, fbr, fbi);
            }
        }
        part4_out[(size_t)by * (size_t)n_tpl + (size_t)q] = make_float4(far, fai, fbr, fbi);
    }

    /* Optional fused last-chunk-per-bx reduction: eliminates k_segcomb_reduce4_babc launch & stays L2-hot! */
    if (d_done) {
        __shared__ int is_last;
        __syncthreads();
        if (threadIdx.x == 0) {
            __threadfence();
            int done = atomicAdd(&d_done[blockIdx.x], 1);
            is_last = (done == (int)gridDim.y - 1) ? 1 : 0;
            if (is_last) d_done[blockIdx.x] = 0;
        }
        __syncthreads();
        if (!is_last) return;

        if (q < n_tpl) {
            float stat_sum = 0.0f;
            for (int32_t gg = 0; gg < N; gg++) {
                float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
                const size_t base = (size_t)gg * (size_t)n_chunks * (size_t)n_tpl + (size_t)q;
                for (int32_t c = 0; c < n_chunks; c++) {
                    float4 v = __ldg(part4_out + base + (size_t)c * (size_t)n_tpl);
                    far += v.x; fai += v.y; fbr += v.z; fbi += v.w;
                }
                float4 coef = __ldg(babc + gg);
                float pA = fmaf(far, far, fai * fai);
                float pB = fmaf(fbr, fbr, fbi * fbi);
                float pC = fmaf(far, fbr, fai * fbi);
                stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
            }
            const int64_t dst_q = perm_in ? (int64_t)perm_in[q] : q;
            stat_out[dst_q] = stat_sum;
        }
    }
}

__global__ void k_segcomb_reduce4_babc(const float4 *__restrict__ part4, const float4 *__restrict__ babc,
                                       int32_t N, int32_t n_chunks, const int32_t *__restrict__ perm_in,
                                       int64_t n_tpl, float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    float stat_sum = 0.0f;
    for (int32_t g = 0; g < N; g++) {
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        const size_t base = (size_t)g * (size_t)n_chunks * (size_t)n_tpl + (size_t)q;
        for (int32_t ch = 0; ch < n_chunks; ch++) {
            float4 v = __ldg(part4 + base + (size_t)ch * (size_t)n_tpl);
            far += v.x; fai += v.y; fbr += v.z; fbi += v.w;
        }
        float4 coef = __ldg(babc + g);
        float pA = fmaf(far, far, fai * fai);
        float pB = fmaf(fbr, fbr, fbi * fbi);
        float pC = fmaf(far, fbr, fai * fbi);
        stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
    }
    const int64_t dst_q = perm_in ? (int64_t)perm_in[q] : q;
    stat_out[dst_q] = stat_sum;
}

/* ---- kernel D-nchunk: contiguous uniform chunked over N (for G < 32, large N like N=312,G=8 / N=151,G=15!):
 * Re-anchors every 64 segs across each N-chunk; ZERO part7 buffer, few atomicAdds, high L1 locality! --------------- */
__global__ __launch_bounds__(128, 8)
void k_segcomb_2d_n_chunked(const float4 *__restrict__ sp_data4, size_t seg_stride4, size_t col_stride4,
                            int64_t row_len, int32_t pad_bins, double inv_df, double m2,
                            int32_t s_start, int32_t N, int32_t G, int32_t n_chunks, double h_glob,
                            const vn_gpu_seg_meta_t *__restrict__ smeta, vn_gpu_col_lk_t lk,
                            const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                            double fd_const, const int32_t *__restrict__ perm_in, int64_t n_tpl,
                            float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const int32_t ch = (int32_t)blockIdx.y;
    if (q >= n_tpl || ch >= n_chunks) return;

    const int32_t g_beg = (ch * N) / n_chunks;
    const int32_t g_end = ((ch + 1) * N) / n_chunks;
    if (g_beg >= g_end) return;

    const double f = lam_f[q];
    const double fd = lam_fd ? lam_fd[q] : fd_const;
    const int has_fd = (fd != 0.0);

    int32_t ci_fixed = 0;
    float cp_x = 1.0f, cp_y = 0.0f;
    const int has_col = (lk.n_col > 1);
    if (has_col) {
        ci_fixed = dev_col_find(&lk, fd, 0.0);
        float2 cp = __ldg(lk.col_phasor + ci_fixed);
        cp_x = cp.x; cp_y = cp.y;
    }
    const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;

    const int32_t s_beg = s_start + g_beg * G;
    const int32_t m_len = (g_end - g_beg) * G;
    const float u32_to_neg2 = -4.6566128730773926e-10f; /* -2.0 / 2^32 */

    /* ONE fp64 setup before the loop -> ZERO fp64 ops inside the entire segment loop! */
    double t_a = smeta[s_beg].t_mid;
    double ph0 = f * t_a + 0.5 * fd * t_a * t_a + 0.5 * fd * m2;
    double d1  = f * h_glob + fd * (t_a + 0.5 * h_glob) * h_glob;
    uint64_t ph_u64 = dev_frac_to_u64(ph0);
    uint64_t d1_u64 = dev_frac_to_u64(d1);
    uint64_t d2_u64 = has_fd ? dev_frac_to_u64(fd * h_glob * h_glob) : 0ULL;

    float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f;
    sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
    if (has_fd) sincospif((float)(uint32_t)(d2_u64 >> 32) * u32_to_neg2, &w2i, &w2r);

    const int64_t k0_anc = smeta[s_beg].k0;
    double x0_rel = fma(t_a, fd, f) * inv_df - (double)k0_anc;
    double dx1 = fd * h_glob * inv_df;
    const int use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7) ? 1 : 0;
    int64_t x_fp = use_fp_bin ? (int64_t)llround(x0_rel * 4294967296.0) : 0;
    const int64_t dx1_fp = use_fp_bin ? (int64_t)llround(dx1 * 4294967296.0) : 0;

    float stat_sum = 0.0f;
    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;
    int32_t in_g = 0;

    for (int32_t j = 0; j < m_len; j++) {
        const int32_t s = s_beg + j;
        const vn_gpu_seg_meta_t M = smeta[s];
        if ((j & 63) == 0) {
            sincospif((float)(uint32_t)(ph_u64 >> 32) * u32_to_neg2, &zi, &zr);
            if (has_col) {
                float tr = fmaf(zr, cp_x, -zi * cp_y);
                zi = fmaf(zr, cp_y, zi * cp_x);
                zr = tr;
            }
            if (has_fd && j > 0) {
                sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
            }
            ph_u64 += 64ULL * d1_u64 + 2016ULL * d2_u64;
            d1_u64 += 64ULL * d2_u64;
        }
        if (M.active) {
            int64_t b;
            if (use_fp_bin) {
                int64_t v = x_fp + M.half_minus_u_fp;
                if (((uint32_t)(v + 256LL)) < 512u) {
                    double nu = fma(M.t_mid, fd, f);
                    b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                } else {
                    b = (v >> 32) + (k0_anc - M.k0) + (int64_t)pad_bins;
                }
            } else {
                double nu = fma(M.t_mid, fd, f);
                b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
            }
            if ((uint64_t)b < (uint64_t)row_len) {
                float4 z = __ldg(col_base + (size_t)s * seg_stride4 + (size_t)b);
                far = fmaf(z.x, zr, fmaf(-z.y, zi, far));
                fai = fmaf(z.x, zi, fmaf( z.y, zr, fai));
                fbr = fmaf(z.z, zr, fmaf(-z.w, zi, fbr));
                fbi = fmaf(z.z, zi, fmaf( z.w, zr, fbi));
                A += M.A; B += M.B; C += M.C;
            }
        }
        if (use_fp_bin) x_fp += dx1_fp;
        float tr = fmaf(zr, w1r, -zi * w1i);
        zi = fmaf(zr, w1i, zi * w1r);
        zr = tr;
        if (has_fd) {
            tr = fmaf(w1r, w2r, -w1i * w2i);
            w1i = fmaf(w1r, w2i, w1i * w2r);
            w1r = tr;
        }
        in_g++;
        if (in_g == G) {
            stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
            far = fai = fbr = fbi = A = B = C = 0.0f;
            in_g = 0;
        }
    }
    int64_t dst_q = perm_in ? (int64_t)perm_in[q] : q;
    if (n_chunks == 1) stat_out[dst_q] = stat_sum;
    else atomicAdd(&stat_out[dst_q], stat_sum);
}

/* ---- Unified uniform-grid general COH_SEGCOMB kernel (n_det_out == 1, global_uniform == 1, any G >= 2) --------- *
 * Eliminates per-segment sincospif + fp64 bin/phase math + fp32 division across ALL G=2,3,4,7,12,16,36,144!        *
 *  - Global phase invariance: starts ph_u64 = 0 at s_beg (zero f*t_a cancellation, zero initial zr sincospif);     *
 *  - Exact 64-bit fixed-point cubic phase accumulators re-anchored every 32 segments (prec.h R6, zero fp64 loop);  *
 *  - Exact 32.32 fixed-point quadratic bin stepping (re-anchored every 128 segs if fdd!=0, fp64 fallback at +-4e-6);*
 *  - Monotonic constant-column hoisting (skips dev_col_find + col_phasor multiply whenever ci_beg == ci_end);      *
 *  - Precomputed d_babc[g] zero-division 2F assembly whenever all G segments hit; __shared__ sh_M[64] tiling.      */
template <int STAT_MODE>
__global__ __launch_bounds__(128, 6)
void k_segcomb_2d_n_chunked_unif_gen(const float4 *__restrict__ sp_data4, size_t seg_stride4, size_t col_stride4,
                                     int64_t row_len, int32_t pad_bins, double inv_df, double m2,
                                     int32_t s_start, int32_t N, int32_t G, int32_t n_chunks, double h_glob,
                                     int32_t all_active, const vn_gpu_seg_meta_t *__restrict__ smeta,
                                     const float4 *__restrict__ babc, vn_gpu_col_lk_t lk,
                                     const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                     const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm_in,
                                     int64_t n_tpl, float *__restrict__ stat_out, float4 *__restrict__ w4_out) {
    __shared__ vn_gpu_seg_meta_t sh_M[64];
    const int tid = (int)threadIdx.x;
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)tid;
    const int32_t ch = (int32_t)blockIdx.y;
    if (ch >= n_chunks) return;

    const int32_t g_beg = (ch * N) / n_chunks;
    const int32_t g_end = ((ch + 1) * N) / n_chunks;
    if (g_beg >= g_end) return;

    const int32_t s_beg = s_start + g_beg * G;
    const int32_t m_len = (g_end - g_beg) * G;
    const int valid_q = (q < n_tpl) ? 1 : 0;
    const int64_t orig_q = valid_q ? (perm_in ? (int64_t)perm_in[q] : q) : 0;
    const double f   = valid_q ? lam_f[orig_q] : 0.0;
    const double fd  = valid_q ? lam_fd[orig_q] : 0.0;
    const double fdd = valid_q ? lam_fdd[orig_q] : 0.0;
    const int has_fdd = (fdd != 0.0);
    const int has_fd  = (fd != 0.0) || has_fdd;

    const double t_a = smeta[s_beg].t_mid;
    const double t_end = smeta[s_beg + m_len - 1].t_mid;
    int32_t ci_fixed = 0;
    int ci_const = lk.has_col_shift ? 0 : 1;
    if (valid_q && lk.n_col > 1 && !lk.has_col_shift) {
        if (!has_fdd) {
            ci_fixed = dev_col_find(&lk, fd, 0.0);
        } else if (lk.uniform_1d) {
            int32_t c0 = dev_col_find(&lk, fd + fdd * t_a, fdd);
            int32_t c1 = dev_col_find(&lk, fd + fdd * t_end, fdd);
            if (c0 == c1) { ci_fixed = c0; }
            else { ci_const = 0; }
        } else {
            ci_const = 0;
        }
    }

    const float u32_to_neg2 = -4.6566128730773926e-10f;
    uint64_t ph_u64 = 0ULL, d1_u64 = 0ULL, d2_u64 = 0ULL, d3_u64 = 0ULL;
    float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f, w3r = 1.0f, w3i = 0.0f;
    int64_t k0_anc = smeta[s_beg].k0;
    int64_t x_fp = 0, dx1_fp = 0, dx2_fp = 0;
    int use_fp_bin = 0;
    int use_fp_col = 0;
    float c0_f = 0.0f, dc_f = 0.0f;

    if (valid_q) {
        if (!ci_const && lk.n_col > 1 && lk.uniform_1d) {
            double c0_d = (fd + fdd * t_a - lk.fd0) * lk.inv_dfd;
            double dc_d = (fdd * h_glob) * lk.inv_dfd;
            if (fabs(c0_d) < 512.0 && fabs(dc_d * (double)m_len) < 512.0) {
                use_fp_col = 1;
                c0_f = (float)c0_d;
                dc_f = (float)dc_d;
            }
        }
        /* Relative phase starting at 0 at s_beg: d1, d2, d3 all scale with h_glob (zero f*t_a precision loss!). */
        double d1 = h_glob * (f + fd * (t_a + 0.5 * h_glob) +
                              fdd * (3.0 * t_a * t_a + 3.0 * t_a * h_glob + h_glob * h_glob) * (1.0 / 6.0) +
                              0.5 * fdd * m2);
        double d2 = (fd + fdd * (t_a + h_glob)) * (h_glob * h_glob);
        double d3 = fdd * (h_glob * h_glob * h_glob);
        d1_u64 = dev_frac_to_u64(d1);
        d2_u64 = has_fd  ? dev_frac_to_u64(d2) : 0ULL;
        d3_u64 = has_fdd ? dev_frac_to_u64(d3) : 0ULL;
        sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
        if (has_fd)  sincospif((float)(uint32_t)(d2_u64 >> 32) * u32_to_neg2, &w2i, &w2r);
        if (has_fdd) sincospif((float)(uint32_t)(d3_u64 >> 32) * u32_to_neg2, &w3i, &w3r);

        double x0_rel = fma(0.5 * t_a * t_a, fdd, fma(t_a, fd, f)) * inv_df - (double)k0_anc;
        double dx1 = ((fd + fdd * t_a) * h_glob + 0.5 * fdd * h_glob * h_glob) * inv_df;
        double dx2 = fdd * h_glob * h_glob * inv_df;
        use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7 && fabs(dx2) < 1.0e5) ? 1 : 0;
        if (use_fp_bin) {
            x_fp = (int64_t)llround(x0_rel * 4294967296.0);
            dx1_fp = (int64_t)llround(dx1 * 4294967296.0);
            dx2_fp = has_fdd ? (int64_t)llround(dx2 * 4294967296.0) : 0;
        }
    }

    const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;
    float stat_sum = 0.0f;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;
    int32_t in_g = 0, hit_g = 0, g_cur = g_beg;

    for (int32_t j0 = 0; j0 < m_len; j0 += 64) {
        const int32_t n_cur = (m_len - j0 < 64) ? (m_len - j0) : 64;
        if (tid < n_cur) sh_M[tid] = smeta[s_beg + j0 + tid];
        __syncthreads();

        if (valid_q) {
            for (int32_t jj = 0; jj < n_cur; jj++) {
                const int32_t j = j0 + jj;
                const int32_t s = s_beg + j;
                const vn_gpu_seg_meta_t M = sh_M[jj];

                if ((j & 7) == 0) {
                    if (j > 0) {
                        sincospif((float)(uint32_t)(ph_u64 >> 32) * u32_to_neg2, &zi, &zr);
                        if (has_fd)  sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
                        if (has_fdd) sincospif((float)(uint32_t)(d2_u64 >> 32) * u32_to_neg2, &w2i, &w2r);
                        if (has_fdd && use_fp_bin && ((j & 127) == 0)) {
                            double t_r = M.t_mid;
                            double f_r = lam_f[orig_q], fd_r = lam_fd[orig_q], fdd_r = lam_fdd[orig_q];
                            k0_anc = M.k0;
                            double xr = fma(0.5 * t_r * t_r, fdd_r, fma(t_r, fd_r, f_r)) * inv_df - (double)k0_anc;
                            double dx1r = ((fd_r + fdd_r * t_r) * h_glob + 0.5 * fdd_r * h_glob * h_glob) * inv_df;
                            x_fp = (int64_t)llround(xr * 4294967296.0);
                            dx1_fp = (int64_t)llround(dx1r * 4294967296.0);
                        }
                    }
                    ph_u64 += 8ULL * d1_u64 + 28ULL * d2_u64 + 56ULL * d3_u64;
                    d1_u64 += 8ULL * d2_u64 + 28ULL * d3_u64;
                    d2_u64 += 8ULL * d3_u64;
                }

                if (M.active) {
                    int64_t b;
                    if (use_fp_bin) {
                        int64_t v = x_fp + M.half_minus_u_fp;
                        if (((uint32_t)(v + 16384LL)) < 32768u) {
                            double t = M.t_mid;
                            double nu = fma(0.5 * t * t, lam_fdd[orig_q], fma(t, lam_fd[orig_q], lam_f[orig_q]));
                            b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                        } else {
                            b = (v >> 32) + (k0_anc - M.k0) + (int64_t)pad_bins;
                        }
                    } else {
                        double t = M.t_mid;
                        double nu = fma(0.5 * t * t, lam_fdd[orig_q], fma(t, lam_fd[orig_q], lam_f[orig_q]));
                        b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                    }
                    if ((uint64_t)b < (uint64_t)row_len) {
                        float cr = zr, sr = zi;
                        float4 z;
                        if (ci_const) {
                            z = __ldg(col_base + (size_t)s * seg_stride4 + (size_t)b);
                        } else {
                            int32_t ci;
                            if (use_fp_col) {
                                float vc = fmaf((float)j, dc_f, c0_f) - M.col_fd_u_f + 0.5f;
                                float fl_l = floorf(vc - 5.0e-4f), fl_h = floorf(vc + 5.0e-4f);
                                if (fl_l == fl_h) {
                                    ci = (int32_t)fl_l;
                                    if (ci < 0) ci = 0;
                                    if (ci >= lk.n_col) ci = lk.n_col - 1;
                                } else {
                                    double fd_r = lam_fd[orig_q], fdd_r = lam_fdd[orig_q];
                                    ci = dev_col_find_seg(&lk, M.col_fd_u, fd_r + fdd_r * M.t_mid, fdd_r);
                                }
                            } else {
                                double fd_r = lam_fd[orig_q], fdd_r = lam_fdd[orig_q];
                                ci = dev_col_find_seg(&lk, M.col_fd_u, fd_r + fdd_r * M.t_mid, fdd_r);
                            }
                            float2 cp = dev_col_phasor_seg(&lk, ci, M.col_u_ph);
                            cr = fmaf(zr, cp.x, -zi * cp.y);
                            sr = fmaf(zr, cp.y,  zi * cp.x);
                            z = __ldg(sp_data4 + (size_t)s * seg_stride4 + (size_t)ci * col_stride4 + (size_t)b);
                        }
                        far = fmaf(z.x, cr, fmaf(-z.y, sr, far));
                        fai = fmaf(z.x, sr, fmaf( z.y, cr, fai));
                        fbr = fmaf(z.z, cr, fmaf(-z.w, sr, fbr));
                        fbi = fmaf(z.z, sr, fmaf( z.w, cr, fbi));
                        if (!all_active) { A += M.A; B += M.B; C += M.C; }
                        hit_g++;
                    }
                }
                if (use_fp_bin) {
                    x_fp += dx1_fp;
                    if (has_fdd) dx1_fp += dx2_fp;
                }
                float tr = fmaf(zr, w1r, -zi * w1i);
                zi = fmaf(zr, w1i, zi * w1r);
                zr = tr;
                if (has_fd) {
                    tr = fmaf(w1r, w2r, -w1i * w2i);
                    w1i = fmaf(w1r, w2i, w1i * w2r);
                    w1r = tr;
                    if (has_fdd) {
                        tr = fmaf(w2r, w3r, -w2i * w3i);
                        w2i = fmaf(w2r, w3i, w2i * w3r);
                        w2r = tr;
                    }
                }
                in_g++;
                if (in_g == G) {
                    if (all_active && hit_g == G) {
                        float4 coef = __ldg(babc + g_cur);
                        if constexpr (STAT_MODE == 0) {
                            float pA = fmaf(far, far, fai * fai);
                            float pB = fmaf(fbr, fbr, fbi * fbi);
                            float pC = fmaf(far, fbr, fai * fbi);
                            stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
                        } else {
                            dev_lmax_acc_pqr(W11, W22, Wre, Wim, far, fai, fbr, fbi, coef.x, coef.y, coef.z);
                        }
                    } else if (hit_g > 0) {
                        if (all_active) {
                            /* Rare partial-boundary block when all_active=1: recover exact A/B/C for hit segments. */
                            float Ag = 0.0f, Bg = 0.0f, Cg = 0.0f;
                            int32_t sb_g = s_start + g_cur * G;
                            double f_r = lam_f[orig_q], fd_r = lam_fd[orig_q], fdd_r = lam_fdd[orig_q];
                            for (int32_t kg = 0; kg < G; kg++) {
                                const vn_gpu_seg_meta_t Mg = smeta[sb_g + kg];
                                double tg = Mg.t_mid;
                                double nug = fma(0.5 * tg * tg, fdd_r, fma(tg, fd_r, f_r));
                                int64_t bg = (int64_t)floor(nug * inv_df - Mg.u_s + 0.5) - Mg.k0 + (int64_t)pad_bins;
                                if ((uint64_t)bg < (uint64_t)row_len) { Ag += Mg.A; Bg += Mg.B; Cg += Mg.C; }
                            }
                            if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, Ag, Bg, Cg);
                            else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, Ag, Bg, Cg);
                        } else {
                            if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
                            else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
                        }
                    }
                    far = fai = fbr = fbi = 0.0f;
                    A = B = C = 0.0f;
                    in_g = 0;
                    hit_g = 0;
                    g_cur++;
                }
            }
        }
        if (j0 + 64 < m_len) __syncthreads();
    }
    if (valid_q) {
        if constexpr (STAT_MODE == 0) {
            if (n_chunks == 1) stat_out[orig_q] = stat_sum;
            else atomicAdd(&stat_out[orig_q], stat_sum);
        } else {
            dev_lmax_emit(n_chunks, orig_q, W11, W22, Wre, Wim, stat_out, w4_out);
        }
    }
}

/* ---- kernel D-nchunk-unif-g2: 8-blocks/SM (50% occ) uniform-time phasor-recurrence for G=2!
 * Eliminates per-group sincospif (re-anchors every 32 groups) and double FMAs for bin indices (u += du; du += ddu). */
template <int STAT_MODE>
__global__ __launch_bounds__(128, 8)
void k_segcomb_2d_n_chunked_unif_g2(const float4 *__restrict__ sp_data4, size_t seg_stride4, size_t col_stride4,
                                    int64_t row_len, int32_t pad_bins, double inv_df, double m2,
                                    int32_t s_start, int32_t N, int32_t n_chunks, double h_glob,
                                    int32_t all_active, const vn_gpu_seg_meta_t *__restrict__ smeta,
                                    const float4 *__restrict__ babc,
                                    vn_gpu_col_lk_t lk, const double *__restrict__ lam_f,
                                    const double *__restrict__ lam_fd, const double *__restrict__ lam_fdd,
                                    const int32_t *__restrict__ perm_in, int64_t n_tpl, float *__restrict__ stat_out,
                                    float4 *__restrict__ w4_out) {
    constexpr int32_t G = 2;
    constexpr int32_t MAX_GT = 32;
    __shared__ int64_t sh_hmu_fp[MAX_GT * G];
    __shared__ float sh_cfu_f[MAX_GT * G];
    __shared__ float2 sh_cuph[MAX_GT * G];
    __shared__ int64_t sh_k0[MAX_GT * G];
    __shared__ uint8_t sh_act[MAX_GT * G];
    __shared__ float4 sh_babc[MAX_GT];
    const int tid = (int)threadIdx.x;
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)tid;
    const int32_t ch = (int32_t)blockIdx.y;
    if (ch >= n_chunks) return;

    const int32_t g_beg = (ch * N) / n_chunks;
    const int32_t g_end = ((ch + 1) * N) / n_chunks;
    if (g_beg >= g_end) return;

    const int valid_q = (q < n_tpl) ? 1 : 0;
    const int64_t orig_q = valid_q ? (perm_in ? (int64_t)perm_in[q] : q) : 0;
    const double f = valid_q ? lam_f[orig_q] : 0.0;
    const double fd = valid_q ? lam_fd[orig_q] : 0.0;
    const double fdd = valid_q ? lam_fdd[orig_q] : 0.0;
    const double f_inv = f * inv_df;
    const double fd_inv = fd * inv_df;
    const double fdd_inv = fdd * inv_df;
    const double hfdd_inv = 0.5 * fdd_inv;
    const double ddu = (h_glob * h_glob) * fdd_inv;
    const int single_col = (lk.n_col <= 1);
    const int has_fdd = (fdd != 0.0);
    int32_t ci_fixed = 0;
    int ci_const = lk.has_col_shift ? 0 : 1;
    if (valid_q && !single_col && !lk.has_col_shift) {
        if (!has_fdd) {
            ci_fixed = dev_col_find(&lk, fd, 0.0);
        } else if (lk.uniform_1d) {
            double t_b = smeta[s_start + g_beg * G].t_mid;
            double t_e = smeta[s_start + g_end * G - 1].t_mid;
            int32_t c0 = dev_col_find(&lk, fd + fdd * t_b, fdd);
            int32_t c1 = dev_col_find(&lk, fd + fdd * t_e, fdd);
            if (c0 == c1) ci_fixed = c0;
            else ci_const = 0;
        } else {
            ci_const = 0;
        }
    }
    const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;

    float w2r = 1.0f, w2i = 0.0f;
    if (valid_q && has_fdd) {
        double d2 = (4.0 * h_glob * h_glob * h_glob) * fdd;
        d2 -= floor(d2 + 0.5);
        sincospif(-2.0f * (float)d2, &w2i, &w2r);
    }

    float stat_sum = 0.0f;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    for (int32_t gt = g_beg; gt < g_end; gt += MAX_GT) {
        const int32_t n_gt = ((g_end - gt) < MAX_GT) ? (g_end - gt) : MAX_GT;
        const int32_t n_seg_t = n_gt * G;
        if (tid < n_seg_t) {
            int32_t sb_t = s_start + gt * G + tid;
            const vn_gpu_seg_meta_t M = smeta[sb_t];
            sh_hmu_fp[tid] = M.half_minus_u_fp;
            sh_cfu_f[tid] = M.col_fd_u_f;
            sh_cuph[tid] = M.col_u_ph;
            sh_k0[tid] = M.k0;
            sh_act[tid] = (uint8_t)M.active;
        }
        if (tid < n_gt) {
            sh_babc[tid] = babc[gt + tid];
        }
        __syncthreads();
        if (valid_q) {
            const double t_a = smeta[s_start + gt * G].t_mid;
            const int64_t k0_anc = sh_k0[0];
            double x0_rel = fma(t_a, fma(t_a, hfdd_inv, fd_inv), f_inv) - (double)k0_anc;
            double dx1 = h_glob * fma(t_a + 0.5 * h_glob, fdd_inv, fd_inv);
            const int use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7 && fabs(ddu) < 1.0e5) ? 1 : 0;
            int64_t x_fp = use_fp_bin ? (int64_t)llround(x0_rel * 4294967296.0) : 0;
            int64_t dx1_fp = use_fp_bin ? (int64_t)llround(dx1 * 4294967296.0) : 0;
            const int64_t dx2_fp = (use_fp_bin && has_fdd) ? (int64_t)llround(ddu * 4294967296.0) : 0;
            double u = use_fp_bin ? 0.0 : (x0_rel + (double)k0_anc);
            double du = use_fp_bin ? 0.0 : dx1;

            int use_fp_col = 0;
            float c0_f = 0.0f, dc_f = 0.0f;
            if (!ci_const && lk.n_col > 1 && lk.uniform_1d) {
                double c0_d = (fd + fdd * t_a - lk.fd0) * lk.inv_dfd;
                double dc_d = (fdd * h_glob) * lk.inv_dfd;
                if (fabs(c0_d) < 512.0 && fabs(dc_d * (double)n_seg_t) < 512.0) {
                    use_fp_col = 1;
                    c0_f = (float)c0_d;
                    dc_f = (float)dc_d;
                }
            }

            double dph0 = h_glob * (f + fd * (t_a + 0.5 * h_glob) +
                          fdd * ((3.0 * t_a * t_a + 3.0 * t_a * h_glob + h_glob * h_glob) * (1.0 / 6.0) + 0.5 * m2));
            dph0 -= floor(dph0 + 0.5);
            float wr, wi;
            sincospif(-2.0f * (float)dph0, &wi, &wr);

            double d1 = (2.0 * h_glob * h_glob) * (fd + fdd * (t_a + 1.5 * h_glob));
            d1 -= floor(d1 + 0.5);
            float w1r, w1i;
            sincospif(-2.0f * (float)d1, &w1i, &w1r);

            for (int32_t gl = 0; gl < n_gt; gl++) {
                const int32_t base_sh = gl * 2;
                const int32_t sb = s_start + (gt + gl) * 2;
                int64_t b0, b1;
                if (use_fp_bin) {
                    int64_t v0 = x_fp + sh_hmu_fp[base_sh];
                    if (((uint32_t)(v0 + 16384LL)) < 32768u) {
                        const vn_gpu_seg_meta_t M0 = smeta[sb];
                        double t0 = M0.t_mid;
                        b0 = (int64_t)floor(fma(t0, fma(t0, hfdd_inv, fd_inv), f_inv) - M0.u_s + 0.5) - M0.k0 + (int64_t)pad_bins;
                    } else {
                        b0 = (v0 >> 32) + (k0_anc - sh_k0[base_sh]) + (int64_t)pad_bins;
                    }
                    x_fp += dx1_fp; if (has_fdd) dx1_fp += dx2_fp;
                    int64_t v1 = x_fp + sh_hmu_fp[base_sh + 1];
                    if (((uint32_t)(v1 + 16384LL)) < 32768u) {
                        const vn_gpu_seg_meta_t M1 = smeta[sb + 1];
                        double t1 = M1.t_mid;
                        b1 = (int64_t)floor(fma(t1, fma(t1, hfdd_inv, fd_inv), f_inv) - M1.u_s + 0.5) - M1.k0 + (int64_t)pad_bins;
                    } else {
                        b1 = (v1 >> 32) + (k0_anc - sh_k0[base_sh + 1]) + (int64_t)pad_bins;
                    }
                    x_fp += dx1_fp; if (has_fdd) dx1_fp += dx2_fp;
                } else {
                    b0 = (int64_t)floor(u - smeta[sb].u_s + 0.5) - sh_k0[base_sh] + (int64_t)pad_bins;
                    u += du; du += ddu;
                    b1 = (int64_t)floor(u - smeta[sb + 1].u_s + 0.5) - sh_k0[base_sh + 1] + (int64_t)pad_bins;
                    u += du; du += ddu;
                }

                const int ok0 = sh_act[base_sh] && ((uint64_t)b0 < (uint64_t)row_len);
                const int ok1 = sh_act[base_sh + 1] && ((uint64_t)b1 < (uint64_t)row_len);
                if (ok0 && ok1) {
                    float4 z0, z1;
                    float cr = wr, sr = wi;
                    if (ci_const) {
                        z0 = __ldg(col_base + (size_t)sb * seg_stride4 + (size_t)b0);
                        z1 = __ldg(col_base + (size_t)(sb + 1) * seg_stride4 + (size_t)b1);
                    } else {
                        int32_t ci0 = dev_col_find_fast_lin(&lk, use_fp_col, c0_f, dc_f, base_sh, sh_cfu_f[base_sh],
                                                            smeta[sb].col_fd_u, fd, fdd, t_a + (double)base_sh * h_glob);
                        int32_t ci1 = dev_col_find_fast_lin(&lk, use_fp_col, c0_f, dc_f, base_sh + 1, sh_cfu_f[base_sh + 1],
                                                            smeta[sb + 1].col_fd_u, fd, fdd, t_a + (double)(base_sh + 1) * h_glob);
                        z0 = __ldg(sp_data4 + (size_t)sb * seg_stride4 + (size_t)ci0 * col_stride4 + (size_t)b0);
                        z1 = __ldg(sp_data4 + (size_t)(sb + 1) * seg_stride4 + (size_t)ci1 * col_stride4 + (size_t)b1);
                        if (ci1 != ci0 || lk.has_col_shift) {
                            float2 cp0 = dev_col_phasor_seg(&lk, ci0, sh_cuph[base_sh]);
                            float2 cp1 = dev_col_phasor_seg(&lk, ci1, sh_cuph[base_sh + 1]);
                            float rx = cp1.x * cp0.x + cp1.y * cp0.y;
                            float ry = cp1.y * cp0.x - cp1.x * cp0.y;
                            float tr = cr * rx - sr * ry;
                            sr = cr * ry + sr * rx;
                            cr = tr;
                        }
                    }
                    float far = fmaf(z1.x, cr, fmaf(-z1.y, sr, z0.x));
                    float fai = fmaf(z1.x, sr, fmaf( z1.y, cr, z0.y));
                    float fbr = fmaf(z1.z, cr, fmaf(-z1.w, sr, z0.z));
                    float fbi = fmaf(z1.z, sr, fmaf( z1.w, cr, z0.w));
                    if (all_active) {
                        float4 coef = sh_babc[gl];
                        if constexpr (STAT_MODE == 0) {
                            float pA = fmaf(far, far, fai * fai);
                            float pB = fmaf(fbr, fbr, fbi * fbi);
                            float pC = fmaf(far, fbr, fai * fbi);
                            stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
                        } else {
                            dev_lmax_acc_pqr(W11, W22, Wre, Wim, far, fai, fbr, fbi, coef.x, coef.y, coef.z);
                        }
                    } else {
                        const vn_gpu_seg_meta_t M0 = smeta[sb], M1 = smeta[sb + 1];
                        if constexpr (STAT_MODE == 0)
                            stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, M0.A + M1.A, M0.B + M1.B, M0.C + M1.C);
                        else
                            dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, M0.A + M1.A, M0.B + M1.B, M0.C + M1.C);
                    }
                } else if (ok0) {
                    int32_t ci0 = ci_const ? ci_fixed : dev_col_find_fast_lin(&lk, use_fp_col, c0_f, dc_f, base_sh,
                                                                              sh_cfu_f[base_sh], smeta[sb].col_fd_u,
                                                                              fd, fdd, t_a + (double)base_sh * h_glob);
                    float4 z0 = __ldg(sp_data4 + (size_t)sb * seg_stride4 + (size_t)ci0 * col_stride4 + (size_t)b0);
                    const vn_gpu_seg_meta_t M0 = smeta[sb];
                    if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(z0.x, z0.y, z0.z, z0.w, M0.A, M0.B, M0.C);
                    else dev_lmax_acc_abc(W11, W22, Wre, Wim, z0.x, z0.y, z0.z, z0.w, M0.A, M0.B, M0.C);
                } else if (ok1) {
                    int32_t ci1 = ci_const ? ci_fixed : dev_col_find_fast_lin(&lk, use_fp_col, c0_f, dc_f, base_sh + 1,
                                                                              sh_cfu_f[base_sh + 1], smeta[sb + 1].col_fd_u,
                                                                              fd, fdd, t_a + (double)(base_sh + 1) * h_glob);
                    float4 z1 = __ldg(sp_data4 + (size_t)(sb + 1) * seg_stride4 + (size_t)ci1 * col_stride4 + (size_t)b1);
                    const vn_gpu_seg_meta_t M1 = smeta[sb + 1];
                    if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(z1.x, z1.y, z1.z, z1.w, M1.A, M1.B, M1.C);
                    else dev_lmax_acc_abc(W11, W22, Wre, Wim, z1.x, z1.y, z1.z, z1.w, M1.A, M1.B, M1.C);
                }
                float tr = fmaf(wr, w1r, -wi * w1i);
                wi = fmaf(wr, w1i, wi * w1r);
                wr = tr;
                if (has_fdd) {
                    float tw = fmaf(w1r, w2r, -w1i * w2i);
                    w1i = fmaf(w1r, w2i, w1i * w2r);
                    w1r = tw;
                }
            }
        }
        __syncthreads();
    }
    if (valid_q) {
        if constexpr (STAT_MODE == 0) {
            if (n_chunks == 1) stat_out[orig_q] = stat_sum;
            else atomicAdd(&stat_out[orig_q], stat_sum);
        } else {
            dev_lmax_emit(n_chunks, orig_q, W11, W22, Wre, Wim, stat_out, w4_out);
        }
    }
}

/* ---- kernel D-nchunk-gen-g234: templated by compile-time G_VAL (2, 3, 4), 0-spill 8-blocks/SM (50% occ)!
 * Uses __shared__ smeta + (dt, t_sum, t_quad) + sh_babc; 1-segment-at-a-time for G=3,4 keeps <=64 regs, 0 spills! */
template <int G_VAL, int STAT_MODE>
__global__ __launch_bounds__(128, 8)
void k_segcomb_2d_n_chunked_gen_g234(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                                     size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                                     double inv_df, double m2, int32_t s_start, int32_t N, int32_t n_chunks,
                                     int32_t all_active, const vn_gpu_seg_meta_t *__restrict__ smeta,
                                     const float4 *__restrict__ babc,
                                     vn_gpu_col_lk_t lk, const double *__restrict__ lam_f,
                                     const double *__restrict__ lam_fd, const double *__restrict__ lam_fdd,
                                     const int32_t *__restrict__ perm_in, int64_t n_tpl, float *__restrict__ stat_out,
                                     float4 *__restrict__ w4_out) {
    constexpr int32_t G = G_VAL;
    __shared__ vn_gpu_seg_meta_t sh_M[128];
    __shared__ double sh_dt[128];
    __shared__ double sh_tsum[128];
    __shared__ double sh_tquad[128];
    __shared__ float4 sh_babc[64];
    const int tid = (int)threadIdx.x;
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)tid;
    const int32_t ch = (int32_t)blockIdx.y;
    if (ch >= n_chunks) return;

    const int32_t g_beg = (ch * N) / n_chunks;
    const int32_t g_end = ((ch + 1) * N) / n_chunks;
    if (g_beg >= g_end) return;

    const int valid_q = (q < n_tpl) ? 1 : 0;
    const int64_t orig_q = valid_q ? (perm_in ? (int64_t)perm_in[q] : q) : 0;
    const double f = valid_q ? lam_f[orig_q] : 0.0;
    const double fd = valid_q ? lam_fd[orig_q] : 0.0;
    const double fdd = valid_q ? lam_fdd[orig_q] : 0.0;
    const double f_inv = f * inv_df;
    const double fd_inv = fd * inv_df;
    const double hfdd_inv = 0.5 * fdd * inv_df;
    const int single_col = (lk.n_col <= 1);
    const int has_fdd = (fdd != 0.0);
    int32_t ci_fixed = 0;
    int ci_const = lk.has_col_shift ? 0 : 1;
    if (valid_q && !single_col && !lk.has_col_shift) {
        if (!has_fdd) {
            ci_fixed = dev_col_find(&lk, fd, 0.0);
        } else if (lk.uniform_1d) {
            double t_b = smeta[s_start + g_beg * G].t_mid;
            double t_e = smeta[s_start + g_end * G - 1].t_mid;
            int32_t c0 = dev_col_find(&lk, fd + fdd * t_b, fdd);
            int32_t c1 = dev_col_find(&lk, fd + fdd * t_e, fdd);
            if (c0 == c1) ci_fixed = c0;
            else ci_const = 0;
        } else {
            ci_const = 0;
        }
    }
    const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;

    constexpr int32_t max_g_tile = 128 / G;
    float stat_sum = 0.0f;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    for (int32_t gt = g_beg; gt < g_end; gt += max_g_tile) {
        const int32_t n_gt = ((g_end - gt) < max_g_tile) ? (g_end - gt) : max_g_tile;
        const int32_t n_seg_t = n_gt * G;
        if (tid < n_seg_t) {
            int32_t g_loc = tid / G;
            int32_t j_loc = tid - g_loc * G;
            int32_t sb = s_start + (gt + g_loc) * G;
            vn_gpu_seg_meta_t M = smeta[sb + j_loc];
            sh_M[tid] = M;
            if (j_loc == 0) {
                sh_babc[g_loc] = babc[gt + g_loc];
            } else {
                double t0 = smeta[sb].t_mid;
                double t = M.t_mid;
                sh_dt[tid] = t - t0;
                sh_tsum[tid] = 0.5 * (t + t0);
                sh_tquad[tid] = (t * t + t * t0 + t0 * t0) / 6.0 + 0.5 * m2;
            }
        }
        __syncthreads();
        if (valid_q) {
            if constexpr (G_VAL == 2) {
                for (int32_t gl = 0; gl < n_gt; gl++) {
                    const int32_t base_sh = gl * 2;
                    const int32_t sb = s_start + (gt + gl) * 2;
                    const vn_gpu_seg_meta_t M0 = sh_M[base_sh];
                    const vn_gpu_seg_meta_t M1 = sh_M[base_sh + 1];
                    int ok0 = 0, ok1 = 0;
                    int32_t ci0 = ci_fixed, ci1 = ci_fixed;
                    float4 z0 = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    float4 z1 = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    if (M0.active) {
                        const double t0 = M0.t_mid;
                        double b_f0 = fma(t0, fma(t0, hfdd_inv, fd_inv), f_inv);
                        int64_t b0 = (int64_t)floor(b_f0 - M0.u_s + 0.5) - M0.k0 + (int64_t)pad_bins;
                        if ((uint64_t)b0 < (uint64_t)row_len) {
                            if (ci_const && n_det_out == 1) {
                                z0 = __ldg(col_base + (size_t)sb * seg_stride4 + (size_t)b0);
                            } else {
                                if (!ci_const) ci0 = dev_col_find_seg(&lk, M0.col_fd_u, fd + fdd * t0, fdd);
                                z0 = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, sb, ci0, b0);
                            }
                            ok0 = 1;
                        }
                    }
                    if (M1.active) {
                        const double t1 = M1.t_mid;
                        double b_f1 = fma(t1, fma(t1, hfdd_inv, fd_inv), f_inv);
                        int64_t b1 = (int64_t)floor(b_f1 - M1.u_s + 0.5) - M1.k0 + (int64_t)pad_bins;
                        if ((uint64_t)b1 < (uint64_t)row_len) {
                            if (ci_const && n_det_out == 1) {
                                z1 = __ldg(col_base + (size_t)(sb + 1) * seg_stride4 + (size_t)b1);
                            } else {
                                if (!ci_const) ci1 = dev_col_find_seg(&lk, M1.col_fd_u, fd + fdd * t1, fdd);
                                z1 = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, sb + 1, ci1, b1);
                            }
                            ok1 = 1;
                        }
                    }
                    if (ok0 && ok1) {
                        double dph = sh_dt[base_sh + 1] * (f + fd * sh_tsum[base_sh + 1] + fdd * sh_tquad[base_sh + 1]);
                        dph -= floor(dph + 0.5);
                        float sr, cr;
                        sincospif(-2.0f * (float)dph, &sr, &cr);
                        if (!ci_const && (ci1 != ci0 || lk.has_col_shift)) {
                            float2 cp0 = dev_col_phasor_seg(&lk, ci0, M0.col_u_ph);
                            float2 cp1 = dev_col_phasor_seg(&lk, ci1, M1.col_u_ph);
                            float rx = cp1.x * cp0.x + cp1.y * cp0.y;
                            float ry = cp1.y * cp0.x - cp1.x * cp0.y;
                            float tr = cr * rx - sr * ry;
                            sr = cr * ry + sr * rx;
                            cr = tr;
                        }
                        float far = fmaf(z1.x, cr, fmaf(-z1.y, sr, z0.x));
                        float fai = fmaf(z1.x, sr, fmaf( z1.y, cr, z0.y));
                        float fbr = fmaf(z1.z, cr, fmaf(-z1.w, sr, z0.z));
                        float fbi = fmaf(z1.z, sr, fmaf( z1.w, cr, z0.w));
                        if (all_active) {
                            float4 coef = sh_babc[gl];
                            if constexpr (STAT_MODE == 0) {
                                float pA = fmaf(far, far, fai * fai);
                                float pB = fmaf(fbr, fbr, fbi * fbi);
                                float pC = fmaf(far, fbr, fai * fbi);
                                stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
                            } else {
                                dev_lmax_acc_pqr(W11, W22, Wre, Wim, far, fai, fbr, fbi, coef.x, coef.y, coef.z);
                            }
                        } else {
                            if constexpr (STAT_MODE == 0)
                                stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, M0.A + M1.A, M0.B + M1.B, M0.C + M1.C);
                            else
                                dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, M0.A + M1.A, M0.B + M1.B, M0.C + M1.C);
                        }
                    } else if (ok0) {
                        if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(z0.x, z0.y, z0.z, z0.w, M0.A, M0.B, M0.C);
                        else dev_lmax_acc_abc(W11, W22, Wre, Wim, z0.x, z0.y, z0.z, z0.w, M0.A, M0.B, M0.C);
                    } else if (ok1) {
                        if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(z1.x, z1.y, z1.z, z1.w, M1.A, M1.B, M1.C);
                        else dev_lmax_acc_abc(W11, W22, Wre, Wim, z1.x, z1.y, z1.z, z1.w, M1.A, M1.B, M1.C);
                    }
                }
            } else {
                for (int32_t gl = 0; gl < n_gt; gl++) {
                    const int32_t base_sh = gl * G;
                    const int32_t sb = s_start + (gt + gl) * G;
                    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
                    float A = 0.0f, B = 0.0f, C = 0.0f;
                    int32_t hits = 0;

                    const vn_gpu_seg_meta_t M0 = sh_M[base_sh];
                    if (M0.active) {
                        const double t0 = M0.t_mid;
                        int64_t b0 = (int64_t)floor(fma(t0, fma(t0, hfdd_inv, fd_inv), f_inv) - M0.u_s + 0.5) - M0.k0 + (int64_t)pad_bins;
                        if ((uint64_t)b0 < (uint64_t)row_len) {
                            float4 z;
                            if (ci_const && n_det_out == 1) {
                                z = __ldg(col_base + (size_t)sb * seg_stride4 + (size_t)b0);
                                far = z.x; fai = z.y; fbr = z.z; fbi = z.w;
                            } else {
                                int32_t ci = ci_const ? ci_fixed : dev_col_find_seg(&lk, M0.col_fd_u, fd + fdd * t0, fdd);
                                z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, sb, ci, b0);
                                if (!ci_const) {
                                    float2 cp = dev_col_phasor_seg(&lk, ci, M0.col_u_ph);
                                    far = fmaf(z.x, cp.x, -z.y * cp.y);
                                    fai = fmaf(z.x, cp.y,  z.y * cp.x);
                                    fbr = fmaf(z.z, cp.x, -z.w * cp.y);
                                    fbi = fmaf(z.z, cp.y,  z.w * cp.x);
                                } else {
                                    far = z.x; fai = z.y; fbr = z.z; fbi = z.w;
                                }
                            }
                            if (!all_active) { A = M0.A; B = M0.B; C = M0.C; }
                            hits++;
                        }
                    }

                    #pragma unroll
                    for (int32_t j = 1; j < G; j++) {
                        const vn_gpu_seg_meta_t M = sh_M[base_sh + j];
                        if (!M.active) continue;
                        const double t = M.t_mid;
                        int64_t b = (int64_t)floor(fma(t, fma(t, hfdd_inv, fd_inv), f_inv) - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                        if ((uint64_t)b >= (uint64_t)row_len) continue;
                        float4 z;
                        int32_t ci = ci_fixed;
                        if (ci_const && n_det_out == 1) {
                            z = __ldg(col_base + (size_t)(sb + j) * seg_stride4 + (size_t)b);
                        } else {
                            if (!ci_const) ci = dev_col_find_seg(&lk, M.col_fd_u, fd + fdd * t, fdd);
                            z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, sb + j, ci, b);
                        }
                        double dph = sh_dt[base_sh + j] * (f + fd * sh_tsum[base_sh + j] + fdd * sh_tquad[base_sh + j]);
                        dph -= floor(dph + 0.5);
                        float sr, cr;
                        sincospif(-2.0f * (float)dph, &sr, &cr);
                        if (!ci_const) {
                            float2 cp = dev_col_phasor_seg(&lk, ci, M.col_u_ph);
                            float tr = cr * cp.x - sr * cp.y;
                            sr = cr * cp.y + sr * cp.x;
                            cr = tr;
                        }
                        far = fmaf(z.x, cr, fmaf(-z.y, sr, far));
                        fai = fmaf(z.x, sr, fmaf( z.y, cr, fai));
                        fbr = fmaf(z.z, cr, fmaf(-z.w, sr, fbr));
                        fbi = fmaf(z.z, sr, fmaf( z.w, cr, fbi));
                        if (!all_active) { A += M.A; B += M.B; C += M.C; }
                        hits++;
                    }
                    if (all_active && hits == G) {
                        float4 coef = sh_babc[gl];
                        if constexpr (STAT_MODE == 0) {
                            float pA = fmaf(far, far, fai * fai);
                            float pB = fmaf(fbr, fbr, fbi * fbi);
                            float pC = fmaf(far, fbr, fai * fbi);
                            stat_sum += fmaf(coef.x, pA, fmaf(coef.y, pB, coef.z * pC));
                        } else {
                            dev_lmax_acc_pqr(W11, W22, Wre, Wim, far, fai, fbr, fbi, coef.x, coef.y, coef.z);
                        }
                    } else if (hits > 0) {
                        if (all_active) {
                            for (int32_t j = 0; j < G; j++) {
                                const vn_gpu_seg_meta_t M = sh_M[base_sh + j];
                                double t = M.t_mid;
                                int64_t b = (int64_t)floor(fma(t, fma(t, hfdd_inv, fd_inv), f_inv) - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                                if ((uint64_t)b < (uint64_t)row_len) { A += M.A; B += M.B; C += M.C; }
                            }
                        }
                        if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
                        else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
                    }
                }
            }
        }
        __syncthreads();
    }
    if (valid_q) {
        if constexpr (STAT_MODE == 0) {
            if (n_chunks == 1) stat_out[orig_q] = stat_sum;
            else atomicAdd(&stat_out[orig_q], stat_sum);
        } else {
            dev_lmax_emit(n_chunks, orig_q, W11, W22, Wre, Wim, stat_out, w4_out);
        }
    }
}

/* ---- kernel D-nchunk-gen: general (gapped or fdd != 0 or multi-det) N-chunked kernel, ZERO d_part buffer!
 * Uses __shared__ tiled smeta + precomputed (dt, t_sum, t_quad) for all G <= 64 (covers smb-b2400 N=1,G=36 and
 * N=9,G=6/8 as well as smb-b2000 stage 2!) with zero global smeta reloads and hoisted single-col lookup. --------- */
template <int STAT_MODE>
__global__ __launch_bounds__(128, 6)
void k_segcomb_2d_n_chunked_gen(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                                size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                                double inv_df, double m2, int32_t s_start, int32_t N, int32_t G, int32_t n_chunks,
                                const vn_gpu_seg_meta_t *__restrict__ smeta, const vn_gpu_blk_info_t *__restrict__ binfo,
                                vn_gpu_col_lk_t lk, const double *__restrict__ lam_f,
                                const double *__restrict__ lam_fd, const double *__restrict__ lam_fdd,
                                const int32_t *__restrict__ perm_in, int64_t n_tpl, float *__restrict__ stat_out,
                                float4 *__restrict__ w4_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const int32_t ch = (int32_t)blockIdx.y;
    if (ch >= n_chunks) return;

    const int32_t g_beg = (ch * N) / n_chunks;
    const int32_t g_end = ((ch + 1) * N) / n_chunks;
    if (g_beg >= g_end) return;

    const int valid_q = (q < n_tpl) ? 1 : 0;
    const int64_t orig_q = valid_q ? (perm_in ? (int64_t)perm_in[q] : q) : 0;
    const double f   = valid_q ? lam_f[orig_q] : 0.0;
    const double fd  = valid_q ? lam_fd[orig_q] : 0.0;
    const double fdd = valid_q ? lam_fdd[orig_q] : 0.0;

    if (G <= 64) {
        __shared__ vn_gpu_seg_meta_t sh_M[64];
        __shared__ double sh_dt[64];
        __shared__ double sh_tsum[64];
        __shared__ double sh_tquad[64];

        const int tid = (int)threadIdx.x;
        const int has_fdd = (fdd != 0.0);
        const int single_col = (lk.n_col <= 1);
        const double f_inv = f * inv_df;
        const double fd_inv = fd * inv_df;
        const double hfdd_inv = 0.5 * fdd * inv_df;
        const int ci_const = (single_col || (!has_fdd && !lk.has_col_shift)) ? 1 : 0;
        int32_t ci_fixed = 0;
        if (valid_q && !single_col && ci_const) {
            ci_fixed = dev_col_find(&lk, fd, 0.0);
        }
        const int32_t blks_per_tile = (64 / G);
        float stat_sum = 0.0f;
        float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
        for (int32_t gb = g_beg; gb < g_end; gb += blks_per_tile) {
            int32_t nb_cur = (g_end - gb < blks_per_tile) ? (g_end - gb) : blks_per_tile;
            int32_t n_seg_cur = nb_cur * G;
            if (tid < n_seg_cur) {
                int32_t bi = tid / G;
                int32_t sj = tid - bi * G;
                int32_t sb = s_start + (gb + bi) * G;
                vn_gpu_seg_meta_t M = smeta[sb + sj];
                sh_M[tid] = M;
                if (sj == 0) {
                    sh_dt[tid] = 0.0; sh_tsum[tid] = 0.0; sh_tquad[tid] = 0.0;
                } else {
                    double t0 = smeta[sb].t_mid;
                    double t1 = M.t_mid;
                    double dt = t1 - t0;
                    sh_dt[tid] = dt;
                    sh_tsum[tid] = 0.5 * (t1 + t0);
                    sh_tquad[tid] = (t1 * t1 + t1 * t0 + t0 * t0) * (1.0 / 6.0) + 0.5 * m2;
                }
            }
            __syncthreads();
            if (valid_q) {
                for (int32_t bi = 0; bi < nb_cur; bi++) {
                    int32_t base_sh = bi * G;
                    int32_t sb = s_start + (gb + bi) * G;
                    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
                    float A = 0.0f, B = 0.0f, C = 0.0f;
                    for (int32_t j = 0; j < G; j++) {
                        const vn_gpu_seg_meta_t M = sh_M[base_sh + j];
                        if (!M.active) continue;
                        const double t = M.t_mid;
                        double b_f = fma(t, fma(t, hfdd_inv, fd_inv), f_inv);
                        int64_t b = (int64_t)floor(b_f - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                        if ((uint64_t)b >= (uint64_t)row_len) continue;
                        int32_t ci = ci_const ? ci_fixed : dev_col_find_seg(&lk, M.col_fd_u, fd + fdd * t, fdd);
                        float4 z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, sb + j, ci, b);
                        float cr = 1.0f, sr = 0.0f;
                        if (j > 0) {
                            double dph = sh_dt[base_sh + j] * (f + fd * sh_tsum[base_sh + j] + fdd * sh_tquad[base_sh + j]);
                            dph -= floor(dph + 0.5);
                            sincospif(-2.0f * (float)dph, &sr, &cr);
                        }
                        if (!ci_const) {
                            float2 cp = dev_col_phasor_seg(&lk, ci, M.col_u_ph);
                            float tr = cr * cp.x - sr * cp.y;
                            sr = cr * cp.y + sr * cp.x;
                            cr = tr;
                        }
                        far = fmaf(z.x, cr, fmaf(-z.y, sr, far));
                        fai = fmaf(z.x, sr, fmaf( z.y, cr, fai));
                        fbr = fmaf(z.z, cr, fmaf(-z.w, sr, fbr));
                        fbi = fmaf(z.z, sr, fmaf( z.w, cr, fbi));
                        A += M.A; B += M.B; C += M.C;
                    }
                    if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
                    else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
                }
            }
            __syncthreads();
        }
        if (valid_q) {
            if constexpr (STAT_MODE == 0) {
                if (n_chunks == 1) stat_out[orig_q] = stat_sum;
                else atomicAdd(&stat_out[orig_q], stat_sum);
            } else {
                dev_lmax_emit(n_chunks, orig_q, W11, W22, Wre, Wim, stat_out, w4_out);
            }
        }
        return;
    }

    if (!valid_q) return;
    float stat_sum = 0.0f;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    for (int32_t g = g_beg; g < g_end; g++) {
        int32_t sb = s_start + g * G;
        int32_t se = sb + G;
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        float A = 0.0f, B = 0.0f, C = 0.0f;
        dev_eval_seg_range_nearest(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out,
                                   row_len, pad_bins, inv_df, m2, smeta, &lk,
                                   sb, se, binfo[g].uniform, binfo[g].h,
                                   f, fd, fdd, far, fai, fbr, fbi, A, B, C);
        if constexpr (STAT_MODE == 0) stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
        else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
    }
    if constexpr (STAT_MODE == 0) {
        if (n_chunks == 1) stat_out[orig_q] = stat_sum;
        else atomicAdd(&stat_out[orig_q], stat_sum);
    } else {
        dev_lmax_emit(n_chunks, orig_q, W11, W22, Wre, Wim, stat_out, w4_out);
    }
}

/* ---- kernel D-1d-cont: 1 thread per template across ALL N*G contiguous uniform segments!
 * ZERO atomicAdd, ZERO part7 buffer, ZERO reduce launch, re-anchors only every 64 segs across all N blocks! ------ */
__global__ __launch_bounds__(128, 8)
void k_segcomb_1d_nofdd(const float4 *__restrict__ sp_data4, size_t seg_stride4, size_t col_stride4,
                        int64_t row_len, int32_t pad_bins, double inv_df, double m2,
                        int32_t s_start, int32_t N, int32_t G, double h_glob,
                        const vn_gpu_seg_meta_t *__restrict__ smeta, vn_gpu_col_lk_t lk,
                        const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                        double fd_const, int64_t n_tpl, float *__restrict__ stat_out) {
    const int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;

    const double f = lam_f[q];
    const double fd = lam_fd ? lam_fd[q] : fd_const;
    const int has_fd = (fd != 0.0);

    int32_t ci_fixed = 0;
    float cp_x = 1.0f, cp_y = 0.0f;
    const int has_col = (lk.n_col > 1);
    if (has_col) {
        ci_fixed = dev_col_find(&lk, fd, 0.0);
        float2 cp = __ldg(lk.col_phasor + ci_fixed);
        cp_x = cp.x; cp_y = cp.y;
    }
    const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;

    const float u32_to_neg2 = -4.6566128730773926e-10f;
    double t_a = smeta[s_start].t_mid;
    double ph0 = f * t_a + 0.5 * fd * t_a * t_a + 0.5 * fd * m2;
    double d1  = f * h_glob + fd * (t_a + 0.5 * h_glob) * h_glob;
    uint64_t ph_u64 = dev_frac_to_u64(ph0);
    uint64_t d1_u64 = dev_frac_to_u64(d1);
    uint64_t d2_u64 = has_fd ? dev_frac_to_u64(fd * h_glob * h_glob) : 0ULL;

    float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f;
    sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
    if (has_fd) sincospif((float)(uint32_t)(d2_u64 >> 32) * u32_to_neg2, &w2i, &w2r);

    const int64_t k0_anc = smeta[s_start].k0;
    double x0_rel = fma(t_a, fd, f) * inv_df - (double)k0_anc;
    double dx1 = fd * h_glob * inv_df;
    const int use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7) ? 1 : 0;
    int64_t x_fp = use_fp_bin ? (int64_t)llround(x0_rel * 4294967296.0) : 0;
    const int64_t dx1_fp = use_fp_bin ? (int64_t)llround(dx1 * 4294967296.0) : 0;

    float stat_sum = 0.0f;
    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;
    const int32_t M_tot = N * G;
    int32_t in_g = 0;

    for (int32_t j = 0; j < M_tot; j++) {
        const int32_t s = s_start + j;
        const vn_gpu_seg_meta_t M = smeta[s];
        if ((j & 63) == 0) {
            sincospif((float)(uint32_t)(ph_u64 >> 32) * u32_to_neg2, &zi, &zr);
            if (has_col) {
                float tr = fmaf(zr, cp_x, -zi * cp_y);
                zi = fmaf(zr, cp_y, zi * cp_x);
                zr = tr;
            }
            if (has_fd && j > 0) {
                sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
            }
            ph_u64 += 64ULL * d1_u64 + 2016ULL * d2_u64;
            d1_u64 += 64ULL * d2_u64;
        }
        if (M.active) {
            int64_t b;
            if (use_fp_bin) {
                int64_t v = x_fp + M.half_minus_u_fp;
                if (((uint32_t)(v + 256LL)) < 512u) {
                    double nu = fma(M.t_mid, fd, f);
                    b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                } else {
                    b = (v >> 32) + (k0_anc - M.k0) + (int64_t)pad_bins;
                }
            } else {
                double nu = fma(M.t_mid, fd, f);
                b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
            }
            if ((uint64_t)b < (uint64_t)row_len) {
                float4 z = __ldg(col_base + (size_t)s * seg_stride4 + (size_t)b);
                far = fmaf(z.x, zr, fmaf(-z.y, zi, far));
                fai = fmaf(z.x, zi, fmaf( z.y, zr, fai));
                fbr = fmaf(z.z, zr, fmaf(-z.w, zi, fbr));
                fbi = fmaf(z.z, zi, fmaf( z.w, zr, fbi));
                A += M.A; B += M.B; C += M.C;
            }
        }
        if (use_fp_bin) x_fp += dx1_fp;
        float tr = fmaf(zr, w1r, -zi * w1i);
        zi = fmaf(zr, w1i, zi * w1r);
        zr = tr;
        if (has_fd) {
            tr = fmaf(w1r, w2r, -w1i * w2i);
            w1i = fmaf(w1r, w2i, w1i * w2r);
            w1r = tr;
        }
        in_g++;
        if (in_g == G) {
            stat_sum += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
            far = fai = fbr = fbi = A = B = C = 0.0f;
            in_g = 0;
        }
    }
    stat_out[q] = stat_sum;
}

/* ---- kernel D-direct: lockstep 2D over (tpl, N) with n_chunks==1 (G < 32, N >= 4, n_det==1, fdd==0):
 * ZERO part7 buffer, ZERO reduce kernel, ~52 regs = 2x occupancy, 100% lockstep segment L1 locality! -------------- */
__global__ __launch_bounds__(128, 8)
void k_segcomb_2d_n_direct(const float4 *__restrict__ sp_data4, size_t seg_stride4, size_t col_stride4,
                           int64_t row_len, int32_t pad_bins, double inv_df, double m2,
                           int32_t s_start, int32_t N, int32_t G,
                           const vn_gpu_seg_meta_t *__restrict__ smeta,
                           const vn_gpu_blk_info_t *__restrict__ binfo, vn_gpu_col_lk_t lk,
                           const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                           double fd_const, int64_t n_tpl, float *__restrict__ stat_out) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int32_t g = (int32_t)blockIdx.y;
    if (q >= n_tpl || g >= N) return;

    const double f = lam_f[q];
    const double fd = lam_fd ? lam_fd[q] : fd_const;
    const double h = binfo[g].h;
    const int32_t s_beg = s_start + g * G;
    const int32_t s_end = s_beg + G;
    const int has_fd = (fd != 0.0);

    int32_t ci_fixed = 0;
    float cp_x = 1.0f, cp_y = 0.0f;
    const int has_col = (lk.n_col > 1);
    if (has_col) {
        ci_fixed = dev_col_find(&lk, fd, 0.0);
        float2 cp = __ldg(lk.col_phasor + ci_fixed);
        cp_x = cp.x; cp_y = cp.y;
    }
    const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;

    float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f;
    {
        double t_a = smeta[s_beg].t_mid;
        double ph0 = f * t_a + 0.5 * fd * t_a * t_a + 0.5 * fd * m2;
        double d1 = f * h + fd * (t_a + 0.5 * h) * h;
        ph0 -= floor(ph0 + 0.5);
        d1 -= floor(d1 + 0.5);
        sincospif(-2.0f * (float)ph0, &zi, &zr);
        sincospif(-2.0f * (float)d1, &w1i, &w1r);
        if (has_col) {
            float tr = zr * cp_x - zi * cp_y;
            zi = zr * cp_y + zi * cp_x;
            zr = tr;
        }
        if (has_fd) {
            double d2 = fd * h * h;
            d2 -= floor(d2 + 0.5);
            sincospif(-2.0f * (float)d2, &w2i, &w2r);
        }
    }

    int64_t k0_anc = smeta[s_beg].k0;
    double x0_rel = fma(smeta[s_beg].t_mid, fd, f) * inv_df - (double)k0_anc;
    double dx1 = fd * h * inv_df;
    int use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7) ? 1 : 0;
    int64_t x_fp = use_fp_bin ? (int64_t)llround(x0_rel * 4294967296.0) : 0;
    int64_t dx1_fp = use_fp_bin ? (int64_t)llround(dx1 * 4294967296.0) : 0;

    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;
    for (int32_t s = s_beg; s < s_end; s++) {
        const vn_gpu_seg_meta_t M = smeta[s];
        if (M.active) {
            int64_t b;
            if (use_fp_bin) {
                int64_t v = x_fp + M.half_minus_u_fp;
                if (((uint32_t)(v + 256LL)) < 512u) {
                    double nu = fma(M.t_mid, fd, f);
                    b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                } else {
                    b = (v >> 32) + (k0_anc - M.k0) + (int64_t)pad_bins;
                }
            } else {
                double nu = fma(M.t_mid, fd, f);
                b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
            }
            if ((uint64_t)b < (uint64_t)row_len) {
                float4 z = __ldg(col_base + (size_t)s * seg_stride4 + (size_t)b);
                far = fmaf(z.x, zr, fmaf(-z.y, zi, far));
                fai = fmaf(z.x, zi, fmaf( z.y, zr, fai));
                fbr = fmaf(z.z, zr, fmaf(-z.w, zi, fbr));
                fbi = fmaf(z.z, zi, fmaf( z.w, zr, fbi));
                A += M.A; B += M.B; C += M.C;
            }
        }
        if (use_fp_bin) x_fp += dx1_fp;
        float tr = fmaf(zr, w1r, -zi * w1i);
        zi = fmaf(zr, w1i, zi * w1r);
        zr = tr;
        if (has_fd) {
            tr = fmaf(w1r, w2r, -w1i * w2i);
            w1i = fmaf(w1r, w2i, w1i * w2r);
            w1r = tr;
        }
    }
    float twoF = dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
    if (N == 1) stat_out[q] = twoF;
    else atomicAdd(&stat_out[q], twoF);
}

/* ---- kernel D-fast: ultra-slim low-reg (<=56 regs!) 2D lockstep kernel for n_det_out==1, fdd==0, uniform -------- */
__global__ __launch_bounds__(128, 8)
void k_segcomb_2d_nofdd(const float4 *__restrict__ sp_data4, size_t seg_stride4, size_t col_stride4,
                        int64_t row_len, int32_t pad_bins, double inv_df, double m2,
                        int32_t s_start, int32_t N, int32_t G, int32_t n_chunks,
                        const vn_gpu_seg_meta_t *__restrict__ smeta,
                        const vn_gpu_blk_info_t *__restrict__ binfo, vn_gpu_col_lk_t lk,
                        const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                        double fd_const, int64_t n_tpl, float *__restrict__ part7_out) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    int32_t by = (int32_t)blockIdx.y;
    int32_t g = by / n_chunks;
    int32_t ch = by % n_chunks;
    if (g >= N) return;

    int32_t loc_beg = (ch * G) / n_chunks;
    int32_t loc_end = ((ch + 1) * G) / n_chunks;

    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;
    if (loc_beg < loc_end) {
        const double f = lam_f[q];
        const double fd = lam_fd ? lam_fd[q] : fd_const;
        const double h = binfo[g].h;
        const int32_t s_beg = s_start + g * G + loc_beg;
        const int32_t s_end = s_start + g * G + loc_end;
        const int has_fd = (fd != 0.0);

        int32_t ci_fixed = 0;
        float cp_x = 1.0f, cp_y = 0.0f;
        const int has_col = (lk.n_col > 1);
        if (has_col) {
            ci_fixed = dev_col_find(&lk, fd, 0.0);
            float2 cp = __ldg(lk.col_phasor + ci_fixed);
            cp_x = cp.x; cp_y = cp.y;
        }
        const float4 *col_base = sp_data4 + (size_t)ci_fixed * col_stride4;

        const float u32_to_neg2 = -4.6566128730773926e-10f;
        double t_a = smeta[s_beg].t_mid;
        double ph0 = f * t_a + 0.5 * fd * t_a * t_a + 0.5 * fd * m2;
        double d1  = f * h + fd * (t_a + 0.5 * h) * h;
        uint64_t ph_u64 = dev_frac_to_u64(ph0);
        uint64_t d1_u64 = dev_frac_to_u64(d1);
        uint64_t d2_u64 = has_fd ? dev_frac_to_u64(fd * h * h) : 0ULL;

        float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f;
        sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
        if (has_fd) sincospif((float)(uint32_t)(d2_u64 >> 32) * u32_to_neg2, &w2i, &w2r);

        const int64_t k0_anc = smeta[s_beg].k0;
        double x0_rel = fma(t_a, fd, f) * inv_df - (double)k0_anc;
        double dx1 = fd * h * inv_df;
        const int use_fp_bin = (fabs(x0_rel) < 1.0e8 && fabs(dx1) < 1.0e7) ? 1 : 0;
        int64_t x_fp = use_fp_bin ? (int64_t)llround(x0_rel * 4294967296.0) : 0;
        const int64_t dx1_fp = use_fp_bin ? (int64_t)llround(dx1 * 4294967296.0) : 0;

        for (int32_t s = s_beg; s < s_end; s++) {
            const int32_t j = s - s_beg;
            if ((j & 63) == 0) {
                sincospif((float)(uint32_t)(ph_u64 >> 32) * u32_to_neg2, &zi, &zr);
                if (has_col) {
                    float tr = fmaf(zr, cp_x, -zi * cp_y);
                    zi = fmaf(zr, cp_y, zi * cp_x);
                    zr = tr;
                }
                if (has_fd && j > 0) {
                    sincospif((float)(uint32_t)(d1_u64 >> 32) * u32_to_neg2, &w1i, &w1r);
                }
                ph_u64 += 64ULL * d1_u64 + 2016ULL * d2_u64;
                d1_u64 += 64ULL * d2_u64;
            }
            const vn_gpu_seg_meta_t M = smeta[s];
            if (M.active) {
                int64_t b;
                if (use_fp_bin) {
                    int64_t v = x_fp + M.half_minus_u_fp;
                    if (((uint32_t)(v + 256LL)) < 512u) {
                        double nu = fma(M.t_mid, fd, f);
                        b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                    } else {
                        b = (v >> 32) + (k0_anc - M.k0) + (int64_t)pad_bins;
                    }
                } else {
                    double nu = fma(M.t_mid, fd, f);
                    b = (int64_t)floor(nu * inv_df - M.u_s + 0.5) - M.k0 + (int64_t)pad_bins;
                }
                if ((uint64_t)b < (uint64_t)row_len) {
                    float4 z = __ldg(col_base + (size_t)s * seg_stride4 + (size_t)b);
                    far = fmaf(z.x, zr, fmaf(-z.y, zi, far));
                    fai = fmaf(z.x, zi, fmaf( z.y, zr, fai));
                    fbr = fmaf(z.z, zr, fmaf(-z.w, zi, fbr));
                    fbi = fmaf(z.z, zi, fmaf( z.w, zr, fbi));
                    A += M.A; B += M.B; C += M.C;
                }
            }
            if (use_fp_bin) x_fp += dx1_fp;
            float tr = fmaf(zr, w1r, -zi * w1i);
            zi = fmaf(zr, w1i, zi * w1r);
            zr = tr;
            if (has_fd) {
                tr = fmaf(w1r, w2r, -w1i * w2i);
                w1i = fmaf(w1r, w2i, w1i * w2r);
                w1r = tr;
            }
        }
    }
    size_t plane = (size_t)N * (size_t)n_chunks * (size_t)n_tpl;
    size_t idx = (size_t)by * (size_t)n_tpl + (size_t)q;
    part7_out[0 * plane + idx] = far;
    part7_out[1 * plane + idx] = fai;
    part7_out[2 * plane + idx] = fbr;
    part7_out[3 * plane + idx] = fbi;
    part7_out[4 * plane + idx] = A;
    part7_out[5 * plane + idx] = B;
    part7_out[6 * plane + idx] = C;
}

/* ---- 32-bit locality key builder for large COH_SEGCOMB child lists (14-bit fd_bucket | 18-bit f_bin) ------------ *
 * Cuts CUB DeviceRadixSort bandwidth & radix passes in HALF (32-bit vs 64-bit) with identical L1/L2 locality!      */
__global__ void k_segcomb_locality_keys32(const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                          int64_t n_tpl, double inv_df, double fd_scale, int64_t k0_ref,
                                          int32_t pad_bins, int32_t bin_shift, uint32_t *__restrict__ keys_out,
                                          int32_t *__restrict__ idx_out) {
    int64_t i = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (i >= n_tpl) return;
    int64_t fdb = lam_fd ? ((int64_t)floor(lam_fd[i] * fd_scale + 0.5) + 8192LL) : 8192LL;
    uint32_t hi = (fdb < 0LL) ? 0u : ((fdb > 16383LL) ? 16383u : (uint32_t)fdb);
    int64_t b = ((int64_t)floor(lam_f[i] * inv_df + 0.5) - k0_ref + (int64_t)pad_bins) >> bin_shift;
    uint32_t lo = (b < 0LL) ? 0u : ((b > 262143LL) ? 262143u : (uint32_t)b);
    keys_out[i] = (hi << 18) | lo;
    idx_out[i] = (int32_t)i;
}

/* ---- locality key builder for large COH_SEGCOMB child lists (fd bucket << 32 | f_bin) --------------------------- */
__global__ void k_segcomb_locality_keys(const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                        int64_t n_tpl, double inv_df, double fd_scale, int64_t k0_ref,
                                        int32_t pad_bins, uint64_t *__restrict__ keys_out,
                                        int32_t *__restrict__ idx_out) {
    int64_t i = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (i >= n_tpl) return;
    int64_t fdb = lam_fd ? (int64_t)floor(lam_fd[i] * fd_scale + 0.5) : 0LL;
    uint32_t hi = (uint32_t)((int32_t)fdb) ^ 0x80000000u;
    int64_t b = (int64_t)floor(lam_f[i] * inv_df + 0.5) - k0_ref + (int64_t)pad_bins;
    uint32_t lo = (b < 0) ? 0u : ((b > 0x7FFFFFFFLL) ? 0x7FFFFFFFu : (uint32_t)b);
    keys_out[i] = ((uint64_t)hi << 32) | (uint64_t)lo;
    idx_out[i] = (int32_t)i;
}

/* ---- kernel D: 2D lockstep-segment cooperative over (N, G-chunks): ALL 32 warp lanes share the SAME segment s! - */
__global__ void k_segcomb_2d_g(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                               size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                               double inv_df, double m2, int32_t s_start, int32_t N, int32_t G, int32_t n_chunks,
                               const vn_gpu_seg_meta_t *__restrict__ smeta,
                               const vn_gpu_blk_info_t *__restrict__ binfo, vn_gpu_col_lk_t lk,
                               const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                               const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                               int64_t n_tpl, float *__restrict__ part7_out) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    int32_t by = (int32_t)blockIdx.y;
    int32_t g = by / n_chunks;
    int32_t ch = by % n_chunks;
    if (g >= N) return;

    int32_t chunk_sz = (G + n_chunks - 1) / n_chunks;
    int32_t loc_beg = ch * chunk_sz;
    int32_t loc_end = loc_beg + chunk_sz;
    if (loc_beg > G) loc_beg = G;
    if (loc_end > G) loc_end = G;

    float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
    float A = 0.0f, B = 0.0f, C = 0.0f;
    if (loc_beg < loc_end) {
        int64_t orig = perm ? (int64_t)perm[q] : q;
        double f = lam_f[orig], fd = lam_fd[orig], fdd = lam_fdd[orig];
        int32_t s0 = s_start + g * G;
        int use_rec = binfo[g].uniform && ((loc_end - loc_beg) >= 4);
        dev_eval_seg_range_nearest(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, row_len, pad_bins,
                                   inv_df, m2, smeta, &lk, s0 + loc_beg, s0 + loc_end, use_rec, binfo[g].h,
                                   f, fd, fdd, far, fai, fbr, fbi, A, B, C);
    }
    /* SoA coalesced store: 7 planes of [N * n_chunks][n_tpl] */
    size_t plane = (size_t)N * (size_t)n_chunks * (size_t)n_tpl;
    size_t idx = (size_t)by * (size_t)n_tpl + (size_t)q;
    part7_out[0 * plane + idx] = far;
    part7_out[1 * plane + idx] = fai;
    part7_out[2 * plane + idx] = fbr;
    part7_out[3 * plane + idx] = fbi;
    part7_out[4 * plane + idx] = A;
    part7_out[5 * plane + idx] = B;
    part7_out[6 * plane + idx] = C;
}

__global__ void k_segcomb_reduce_chunks(const float *__restrict__ part7, int32_t N, int32_t n_chunks,
                                        const int32_t *__restrict__ perm_in, int64_t n_tpl, int stat_mode,
                                        float *__restrict__ stat) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    size_t plane = (size_t)N * (size_t)n_chunks * (size_t)n_tpl;
    float S = 0.0f;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    for (int32_t g = 0; g < N; g++) {
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f, A = 0.0f, B = 0.0f, C = 0.0f;
        for (int32_t ch = 0; ch < n_chunks; ch++) {
            size_t idx = ((size_t)g * (size_t)n_chunks + (size_t)ch) * (size_t)n_tpl + (size_t)q;
            far += part7[0 * plane + idx];
            fai += part7[1 * plane + idx];
            fbr += part7[2 * plane + idx];
            fbi += part7[3 * plane + idx];
            A   += part7[4 * plane + idx];
            B   += part7[5 * plane + idx];
            C   += part7[6 * plane + idx];
        }
        if (stat_mode == 0) S += dev_assemble_2f_f32(far, fai, fbr, fbi, A, B, C);
        else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
    }
    int64_t dst_q = perm_in ? (int64_t)perm_in[q] : q;
    stat[dst_q] = (stat_mode == 0) ? S : dev_lmax_final_f32(W11, W22, Wre, Wim);
}

/* ---- kernel A: 1 thread per template (large template lists, n_tpl >= 4096) -------------------------------------- */
__global__ void k_segcomb_1t(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                             size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                             double inv_df, double m2, int32_t s_start, int32_t N, int32_t G,
                             const vn_gpu_seg_meta_t *__restrict__ smeta, const vn_gpu_blk_info_t *__restrict__ binfo,
                             vn_gpu_col_lk_t lk,
                             const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                             const double *__restrict__ lam_fdd, const int32_t *__restrict__ perm,
                             int64_t n_tpl, int stat_mode, float *__restrict__ stat) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    int64_t orig = perm ? (int64_t)perm[q] : q;
    double f = lam_f[orig], fd = lam_fd[orig], fdd = lam_fdd[orig];
    double S = 0.0;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        float A = 0.0f, B = 0.0f, C = 0.0f;
        int use_rec = binfo[g].uniform && (G >= 4);
        dev_eval_seg_range_nearest(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, row_len, pad_bins,
                                   inv_df, m2, smeta, &lk, s0, s0 + G, use_rec, binfo[g].h,
                                   f, fd, fdd, far, fai, fbr, fbi, A, B, C);
        if (stat_mode == 0) S += dev_assemble_2f_f32in(far, fai, fbr, fbi, A, B, C);
        else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
    }
    stat[orig] = (stat_mode == 0) ? (float)S : dev_lmax_final_f32(W11, W22, Wre, Wim);
}

/* ---- kernel B: sub-warp cooperative over G (GRP = 8 or 16 threads/template for large G, e.g. b1e16/b1e18) ------- */
template <int GRP>
__global__ void k_segcomb_coop_g(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                                 size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                                 double inv_df, double m2, int32_t s_start, int32_t N, int32_t G,
                                 const vn_gpu_seg_meta_t *__restrict__ smeta,
                                 const vn_gpu_blk_info_t *__restrict__ binfo, vn_gpu_col_lk_t lk,
                                 const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                 const double *__restrict__ lam_fdd, int64_t n_tpl, int stat_mode,
                                 float *__restrict__ stat) {
    int64_t tid = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int64_t q = tid / GRP;
    int lane = (int)(tid & (GRP - 1));
    if (q >= n_tpl) return;

    double f = lam_f[q], fd = lam_fd[q], fdd = lam_fdd[q];
    double S = 0.0;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    int32_t chunk = (G + GRP - 1) / GRP;
    int32_t loc_beg = lane * chunk;
    int32_t loc_end = loc_beg + chunk;
    if (loc_beg > G) loc_beg = G;
    if (loc_end > G) loc_end = G;

    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        float A = 0.0f, B = 0.0f, C = 0.0f;
        int use_rec = binfo[g].uniform && ((loc_end - loc_beg) >= 4);
        if (loc_beg < loc_end) {
            dev_eval_seg_range_nearest(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, row_len, pad_bins,
                                       inv_df, m2, smeta, &lk, s0 + loc_beg, s0 + loc_end, use_rec, binfo[g].h,
                                       f, fd, fdd, far, fai, fbr, fbi, A, B, C);
        }
        /* Sub-warp butterfly reduction across GRP lanes */
        #pragma unroll
        for (int off = GRP >> 1; off > 0; off >>= 1) {
            far += __shfl_down_sync(0xffffffffu, far, off, GRP);
            fai += __shfl_down_sync(0xffffffffu, fai, off, GRP);
            fbr += __shfl_down_sync(0xffffffffu, fbr, off, GRP);
            fbi += __shfl_down_sync(0xffffffffu, fbi, off, GRP);
            A   += __shfl_down_sync(0xffffffffu, A,   off, GRP);
            B   += __shfl_down_sync(0xffffffffu, B,   off, GRP);
            C   += __shfl_down_sync(0xffffffffu, C,   off, GRP);
        }
        if (lane == 0) {
            if (stat_mode == 0) S += dev_assemble_2f_f32in(far, fai, fbr, fbi, A, B, C);
            else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
        }
    }
    if (lane == 0) stat[q] = (stat_mode == 0) ? (float)S : dev_lmax_final_f32(W11, W22, Wre, Wim);
}

/* ---- kernel C: sub-warp cooperative over N (GRP = 8 threads/template for large N, small G) ---------------------- */
template <int GRP>
__global__ void k_segcomb_coop_n(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                                 size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                                 double inv_df, double m2, int32_t s_start, int32_t N, int32_t G,
                                 const vn_gpu_seg_meta_t *__restrict__ smeta,
                                 const vn_gpu_blk_info_t *__restrict__ binfo, vn_gpu_col_lk_t lk,
                                 const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                                 const double *__restrict__ lam_fdd, int64_t n_tpl, int stat_mode,
                                 float *__restrict__ stat) {
    int64_t tid = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int64_t q = tid / GRP;
    int lane = (int)(tid & (GRP - 1));
    if (q >= n_tpl) return;

    double f = lam_f[q], fd = lam_fd[q], fdd = lam_fdd[q];
    float S_loc = 0.0f;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;
    for (int32_t g = lane; g < N; g += GRP) {
        int32_t s0 = s_start + g * G;
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        float A = 0.0f, B = 0.0f, C = 0.0f;
        int use_rec = binfo[g].uniform && (G >= 4);
        dev_eval_seg_range_nearest(sp_data4, det_stride4, seg_stride4, col_stride4, n_det_out, row_len, pad_bins,
                                   inv_df, m2, smeta, &lk, s0, s0 + G, use_rec, binfo[g].h,
                                   f, fd, fdd, far, fai, fbr, fbi, A, B, C);
        if (stat_mode == 0) S_loc += (float)dev_assemble_2f_f32in(far, fai, fbr, fbi, A, B, C);
        else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
    }
    if (stat_mode == 0) {
        #pragma unroll
        for (int off = GRP >> 1; off > 0; off >>= 1) {
            S_loc += __shfl_down_sync(0xffffffffu, S_loc, off, GRP);
        }
        if (lane == 0) stat[q] = S_loc;
    } else {
        #pragma unroll
        for (int off = GRP >> 1; off > 0; off >>= 1) {
            W11 += __shfl_down_sync(0xffffffffu, W11, off, GRP);
            W22 += __shfl_down_sync(0xffffffffu, W22, off, GRP);
            Wre += __shfl_down_sync(0xffffffffu, Wre, off, GRP);
            Wim += __shfl_down_sync(0xffffffffu, Wim, off, GRP);
        }
        if (lane == 0) stat[q] = dev_lmax_final_f32(W11, W22, Wre, Wim);
    }
}

/* ---- kernel D: VN_VAR_SEG_D4 (4-tap matched Dirichlet filter, P == 1) ------------------------------------------- */
__global__ void k_segcomb_d4(const float4 *__restrict__ sp_data4, size_t det_stride4, size_t seg_stride4,
                             size_t col_stride4, int32_t n_det_out, int64_t row_len, int32_t pad_bins,
                             double inv_df, double m2, int32_t s_start, int32_t N, int32_t G,
                             const vn_gpu_seg_meta_t *__restrict__ smeta, const vn_gpu_blk_info_t *__restrict__ binfo,
                             vn_gpu_col_lk_t lk,
                             const double *__restrict__ lam_f, const double *__restrict__ lam_fd,
                             const double *__restrict__ lam_fdd, int64_t n_tpl, int stat_mode,
                             float *__restrict__ stat) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= n_tpl) return;
    double f = lam_f[q], fd = lam_fd[q], fdd = lam_fdd[q];
    const int single_col = (lk.n_col <= 1);
    double S = 0.0;
    float W11 = 0.0f, W22 = 0.0f, Wre = 0.0f, Wim = 0.0f;

    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        int32_t s1 = s0 + G;
        float far = 0.0f, fai = 0.0f, fbr = 0.0f, fbi = 0.0f;
        float A = 0.0f, B = 0.0f, C = 0.0f;
        int use_rec = binfo[g].uniform && (G >= 4);
        double h = binfo[g].h;
        float zr = 1.0f, zi = 0.0f, w1r = 1.0f, w1i = 0.0f, w2r = 1.0f, w2i = 0.0f, w3r = 1.0f, w3i = 0.0f;

        for (int32_t s = s0; s < s1; s++) {
            const vn_gpu_seg_meta_t M = smeta[s];
            double t = M.t_mid;
            double fds = fd + fdd * t;
            int32_t ci = single_col ? 0 : dev_col_find_seg(&lk, M.col_fd_u, fds, fdd);

            float cr, sr;
            if (use_rec) {
                if (((s - s0) & 31) == 0) {
                    dev_reanchor(f, fd, fdd, m2, t, h, zr, zi, w1r, w1i, w2r, w2i, w3r, w3i);
                }
                if (!single_col || lk.has_col_shift) {
                    float2 cp = dev_col_phasor_seg(&lk, ci, M.col_u_ph);
                    cr = zr * cp.x - zi * cp.y;
                    sr = zr * cp.y + zi * cp.x;
                } else {
                    cr = zr; sr = zi;
                }
            } else {
                double col_fd = ((!single_col && lk.col_fd) ? lk.col_fd[ci] : 0.0) +
                                (lk.has_col_shift ? M.col_fd_u * lk.col_dfd : 0.0);
                double cyc = f * t + 0.5 * fd * t * t + (fdd / 6.0) * t * t * t + 0.5 * (fds - col_fd) * m2;
                cyc -= floor(cyc + 0.5);
                sincospif(-2.0f * (float)cyc, &sr, &cr);
            }

            if (M.active) {
                double nu = fma(0.5 * t * t, fdd, fma(t, fd, f));
                double x = nu * inv_df - M.u_s - (double)M.k0 + (double)pad_bins;
                int64_t kf = (int64_t)floor(x);
                float del = (float)(x - (double)kf);
                float sar = 0.0f, sai = 0.0f, sbr = 0.0f, sbi = 0.0f;
                int valid = 0;
                if (kf - 1 >= 0 && kf + 2 < row_len) {
                    float wm0 = dev_sinc_f(del + 1.0f);
                    float wm1 = dev_sinc_f(del);
                    float wm2 = dev_sinc_f(del - 1.0f);
                    float wm3 = dev_sinc_f(del - 2.0f);
                    float inorm = rsqrtf(wm0 * wm0 + wm1 * wm1 + wm2 * wm2 + wm3 * wm3);
                    float w[4] = {wm0 * inorm, wm1 * inorm, wm2 * inorm, wm3 * inorm};
                    #pragma unroll
                    for (int m = 0; m < 4; m++) {
                        float4 z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4,
                                                n_det_out, s, ci, kf + m - 1);
                        sar += w[m] * z.x; sai += w[m] * z.y; sbr += w[m] * z.z; sbi += w[m] * z.w;
                    }
                    valid = 1;
                } else {
                    int64_t b = (int64_t)floor(x + 0.5);
                    if (b >= 0 && b < row_len) {
                        float4 z = dev_load_fab(sp_data4, det_stride4, seg_stride4, col_stride4,
                                                n_det_out, s, ci, b);
                        sar = z.x; sai = z.y; sbr = z.z; sbi = z.w;
                        valid = 1;
                    }
                }
                if (valid) {
                    far = fmaf(sar, cr, fmaf(-sai, sr, far));
                    fai = fmaf(sar, sr, fmaf( sai, cr, fai));
                    fbr = fmaf(sbr, cr, fmaf(-sbi, sr, fbr));
                    fbi = fmaf(sbr, sr, fmaf( sbi, cr, fbi));
                    A += M.A; B += M.B; C += M.C;
                }
            }
            if (use_rec) {
                float tr = zr * w1r - zi * w1i; zi = zr * w1i + zi * w1r; zr = tr;
                tr = w1r * w2r - w1i * w2i; w1i = w1r * w2i + w1i * w2r; w1r = tr;
                tr = w2r * w3r - w2i * w3i; w2i = w2r * w3i + w2i * w3r; w2r = tr;
            }
        }
        if (stat_mode == 0) S += dev_assemble_2f_f32in(far, fai, fbr, fbi, A, B, C);
        else dev_lmax_acc_abc(W11, W22, Wre, Wim, far, fai, fbr, fbi, A, B, C);
    }
    stat[q] = (stat_mode == 0) ? (float)S : dev_lmax_final_f32(W11, W22, Wre, Wim);
}

/* ---- host helper: check uniform t_mid inside [s0, s1) ----------------------------------------------------------- */
static int host_block_is_uniform(const double *t_mid, int32_t s0, int32_t s1, double *h_out) {
    if (s1 - s0 <= 1) { *h_out = 0.0; return 1; }
    double h = t_mid[s0 + 1] - t_mid[s0];
    if (h == 0.0) return 0;
    double tol = fabs(h) * 1.0e-8 + 1.0e-12;
    for (int32_t s = s0 + 2; s < s1; s++) {
        if (fabs(t_mid[s] - (t_mid[s0] + (double)(s - s0) * h)) > tol) return 0;
    }
    *h_out = h;
    return 1;
}

/* ---- small metadata cache for (sp, N, G) to avoid repacking & H2D on repeated calls ----------------------------- */
static const void *g_sc_meta_key_sp = NULL;
static int32_t g_sc_meta_nseg = 0, g_sc_meta_ncol = 0, g_sc_meta_N = 0, g_sc_meta_G = 0, g_sc_meta_Mact = 0;
static int32_t g_sc_all_uniform = 0;
static int32_t g_sc_global_uniform = 0;
static int32_t g_sc_all_active = 0;
static int32_t g_sc_all_k0_eq = 0;
static int32_t g_sc_all_u_zero = 0;
static int64_t g_sc_k0_0 = 0;
static double g_sc_t0 = 0.0;
static double g_sc_global_h = 0.0;
static int32_t g_sc_ci_fd0 = 0;
static float2 g_sc_cp_fd0 = {1.0f, 0.0f};
static void *g_sc_meta_dev = NULL;
static size_t g_sc_meta_cap = 0;
static vn_gpu_seg_meta_t *g_sc_d_smeta = NULL;
static vn_gpu_blk_info_t *g_sc_d_binfo = NULL;
static float4 *g_sc_d_babc = NULL;
static float4 *g_sc_d_blmax = NULL;
static vn_gpu_col_lk_t g_sc_lk_cached = {0};

/* ---- 3-stream async pipeline state (H2D on stream_xfer, compute on stream_compute, D2H on g_sc_stream_d2h) ----- */
static int g_sc_pipe_ready = 0;
static cudaStream_t g_sc_stream_d2h = NULL;
static cudaEvent_t g_sc_ev_h2d[4] = {NULL, NULL, NULL, NULL};
static cudaEvent_t g_sc_ev_cmp[4] = {NULL, NULL, NULL, NULL};
static cudaEvent_t g_sc_ev_d2h[4] = {NULL, NULL, NULL, NULL};
static int *g_sc_done_dev = NULL;
static const size_t SC_DONE_CAP = 512;

static int sc_ensure_pipe(void) {
    if (g_sc_pipe_ready) return 1;
    if (cudaStreamCreateWithFlags(&g_sc_stream_d2h, cudaStreamNonBlocking) != cudaSuccess) return 0;
    for (int i = 0; i < 4; i++) {
        if (cudaEventCreateWithFlags(&g_sc_ev_h2d[i], cudaEventDisableTiming) != cudaSuccess ||
            cudaEventCreateWithFlags(&g_sc_ev_cmp[i], cudaEventDisableTiming) != cudaSuccess ||
            cudaEventCreateWithFlags(&g_sc_ev_d2h[i], cudaEventDisableTiming) != cudaSuccess) {
            return 0;
        }
    }
    g_sc_pipe_ready = 1;
    return 1;
}

static inline uint64_t sc_fnv_mix(uint64_t h, const void *p, size_t n) {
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
        /* O(1) strided 64-bit word sample (32 words covering head, tail, and interior) -> ~20 ns! */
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

static uint64_t sc_meta_sig(const vn_segspectra *sp, int32_t N, int32_t G) {
    uint64_t h = 14695981039346656037ULL;
    h = sc_fnv_mix(h, &sp->n_seg, sizeof(sp->n_seg));
    h = sc_fnv_mix(h, &sp->n_col, sizeof(sp->n_col));
    h = sc_fnv_mix(h, &N, sizeof(N));
    h = sc_fnv_mix(h, &G, sizeof(G));
    h = sc_fnv_mix(h, &sp->T_seg, sizeof(sp->T_seg));
    h = sc_fnv_mix(h, &sp->P, sizeof(sp->P));
    if (sp->t_mid) h = sc_fnv_mix(h, sp->t_mid, (size_t)sp->n_seg * sizeof(double));
    if (sp->subbin_u) h = sc_fnv_mix(h, sp->subbin_u, (size_t)sp->n_seg * sizeof(double));
    if (sp->k0) h = sc_fnv_mix(h, sp->k0, (size_t)sp->n_seg * sizeof(int64_t));
    if (sp->seg_active) h = sc_fnv_mix(h, sp->seg_active, (size_t)sp->n_seg * sizeof(uint8_t));
    if (sp->abc) h = sc_fnv_mix(h, sp->abc, (size_t)sp->n_seg * 3 * sizeof(double));
    if (sp->col_fd) h = sc_fnv_mix(h, sp->col_fd, (size_t)sp->n_col * sizeof(double));
    if (sp->col_fdd) h = sc_fnv_mix(h, sp->col_fdd, (size_t)sp->n_col * sizeof(double));
    h = sc_fnv_mix(h, &sp->col_dfd, sizeof(sp->col_dfd));
    if (sp->col_fd_u) h = sc_fnv_mix(h, sp->col_fd_u, (size_t)sp->n_seg * sizeof(double));
    else h = sc_fnv_mix(h, NULL, 0);
    return h;
}

static uint64_t g_sc_meta_hash = 0;

extern "C" void vn_gpu_coh_segcomb_invalidate_cache(void) {
    g_sc_meta_key_sp = NULL;
    g_sc_meta_hash = 0;
    if (g_sc_meta_dev) {
        vn_gpu_free(g_sc_meta_dev, g_sc_meta_cap);
        g_sc_meta_dev = NULL;
        g_sc_meta_cap = 0;
    }
    if (g_sc_done_dev) {
        vn_gpu_free(g_sc_done_dev, SC_DONE_CAP * sizeof(int));
        g_sc_done_dev = NULL;
    }
}

/* ---- shared metadata cache & device-resident COH_SEGCOMB launch (slots 5, 6 only; leaves slots 8, 9 free) ------- */
static vn_status sc_ensure_meta(const vn_segspectra *sp, int32_t N, int32_t G, cudaStream_t stream,
                                int32_t *M_act_out, vn_gpu_seg_meta_t **d_smeta_out,
                                vn_gpu_blk_info_t **d_binfo_out, float4 **d_babc_out, float4 **d_blmax_out,
                                vn_gpu_col_lk_t *lk_out) {
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    const int32_t s_start = (sp->n_seg - (int32_t)M_tot) / 2;
    const double m2 = sp->T_seg * sp->T_seg / 12.0;

    uint64_t meta_sig = sc_meta_sig(sp, N, G);
    int meta_hit = (g_sc_meta_dev != NULL && g_sc_meta_key_sp == sp->data &&
                    g_sc_meta_nseg == sp->n_seg && g_sc_meta_ncol == sp->n_col &&
                    g_sc_meta_N == N && g_sc_meta_G == G &&
                    g_sc_meta_hash == meta_sig);
    if (meta_hit) {
        *M_act_out = g_sc_meta_Mact;
        *d_smeta_out = g_sc_d_smeta;
        *d_binfo_out = g_sc_d_binfo;
        *d_babc_out = g_sc_d_babc;
        *d_blmax_out = g_sc_d_blmax;
        *lk_out = g_sc_lk_cached;
        return VN_OK;
    }

    int32_t M_act = 0;
    vn_gpu_seg_meta_t *h_smeta = (vn_gpu_seg_meta_t *)malloc((size_t)sp->n_seg * sizeof(vn_gpu_seg_meta_t));
    vn_gpu_blk_info_t *h_binfo = (vn_gpu_blk_info_t *)malloc((size_t)N * sizeof(vn_gpu_blk_info_t));
    float4 *h_babc = (float4 *)malloc((size_t)N * sizeof(float4));
    float4 *h_blmax = (float4 *)malloc((size_t)N * sizeof(float4));
    float2 *h_col_ph = (float2 *)malloc((size_t)sp->n_col * sizeof(float2));
    if (!h_smeta || !h_binfo || !h_babc || !h_blmax || !h_col_ph) {
        free(h_smeta); free(h_binfo); free(h_babc); free(h_blmax); free(h_col_ph);
        return VN_ENOMEM;
    }

    for (int32_t s = 0; s < sp->n_seg; s++) {
        double us = sp->subbin_u ? sp->subbin_u[s] : 0.0;
        double cfu = sp->col_fd_u ? sp->col_fd_u[s] : 0.0;
        h_smeta[s].t_mid = sp->t_mid[s];
        h_smeta[s].u_s = us;
        h_smeta[s].col_fd_u = cfu;
        h_smeta[s].col_fd_u_f = (float)cfu;
        h_smeta[s].k0 = sp->k0 ? sp->k0[s] : 0;
        h_smeta[s].half_minus_u_fp = (int64_t)llround((0.5 - us) * 4294967296.0);
        if (sp->col_fd_u) {
            double phu = 0.5 * cfu * sp->col_dfd * m2;
            phu -= floor(phu + 0.5);
            h_smeta[s].col_u_ph = make_float2((float)cos(2.0 * M_PI * phu), (float)sin(2.0 * M_PI * phu));
        } else {
            h_smeta[s].col_u_ph = make_float2(1.0f, 0.0f);
        }
        h_smeta[s].A = (float)sp->abc[(size_t)s * 3 + 0];
        h_smeta[s].B = (float)sp->abc[(size_t)s * 3 + 1];
        h_smeta[s].C = (float)sp->abc[(size_t)s * 3 + 2];
        h_smeta[s].active = (!sp->seg_active || sp->seg_active[s]) ? 1 : 0;
    }
    int all_uniform = 1, all_k0_eq = 1, all_u_zero = 1;
    int64_t k0_0 = h_smeta[s_start].k0;
    for (int32_t g = 0; g < N; g++) {
        int32_t s0 = s_start + g * G;
        h_binfo[g].uniform = host_block_is_uniform(sp->t_mid, s0, s0 + G, &h_binfo[g].h);
        if (!h_binfo[g].uniform) all_uniform = 0;
        double Ag = 0.0, Bg = 0.0, Cg = 0.0;
        for (int32_t j = 0; j < G; j++) {
            int32_t s = s0 + j;
            if (h_smeta[s].k0 != k0_0) all_k0_eq = 0;
            if (h_smeta[s].u_s != 0.0) all_u_zero = 0;
            if (h_smeta[s].active) {
                M_act++;
                Ag += sp->abc[(size_t)s * 3 + 0];
                Bg += sp->abc[(size_t)s * 3 + 1];
                Cg += sp->abc[(size_t)s * 3 + 2];
            }
        }
        double Dg = Ag * Bg - Cg * Cg;
        if (Dg > 1.0e-12 * (Ag * Bg + 1.0e-300)) {
            h_babc[g] = make_float4((float)(2.0 * Bg / Dg), (float)(2.0 * Ag / Dg),
                                    (float)(-4.0 * Cg / Dg), 0.0f);
            double sd = sqrt(Dg);
            double tt = sqrt(Ag + Bg + 2.0 * sd);
            double kk = 1.4142135623730950488 / (tt * sd);
            h_blmax[g] = make_float4((float)((Bg + sd) * kk), (float)((Ag + sd) * kk), (float)(-Cg * kk), 1.0f);
        } else {
            h_babc[g] = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
            h_blmax[g] = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
        }
    }

    vn_gpu_col_lk_t lk;
    memset(&lk, 0, sizeof lk);
    lk.n_col = sp->n_col;
    lk.has_col_shift = (sp->col_fd_u != NULL) ? 1 : 0;
    lk.col_dfd = sp->col_dfd;
    for (int32_t c = 0; c < sp->n_col; c++) {
        double cfd = sp->col_fd ? sp->col_fd[c] : 0.0;
        double ph = 0.5 * cfd * m2;
        ph -= floor(ph + 0.5);
        h_col_ph[c] = make_float2((float)cos(2.0 * M_PI * ph), (float)sin(2.0 * M_PI * ph));
    }
    if (sp->n_col <= 1 || !sp->col_fd) {
        lk.uniform_1d = 1;
    } else {
        int has_fdd = 0;
        if (sp->col_fdd) {
            for (int32_t c = 1; c < sp->n_col; c++)
                if (sp->col_fdd[c] != sp->col_fdd[0]) { has_fdd = 1; break; }
        }
        int is_unif = 0;
        if (!has_fdd) {
            double d0 = sp->col_fd[1] - sp->col_fd[0];
            if (d0 != 0.0) {
                is_unif = 1;
                double tol = fabs(d0) * 1.0e-6 + 1.0e-30;
                for (int32_t c = 2; c < sp->n_col; c++) {
                    if (fabs(sp->col_fd[c] - (sp->col_fd[0] + (double)c * d0)) > tol) { is_unif = 0; break; }
                }
                if (is_unif) {
                    lk.uniform_1d = 1;
                    lk.fd0 = sp->col_fd[0];
                    lk.inv_dfd = 1.0 / d0;
                }
            }
        }
        if (!is_unif) {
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
            lk.inv_scale_fd = (fd_hi > fd_lo) ? 1.0 / (fd_hi - fd_lo) : 1.0;
            lk.inv_scale_fdd = (fdd_hi > fdd_lo) ? 1.0 / (fdd_hi - fdd_lo) : 1.0;
        }
    }
    int32_t ci_fd0 = 0;
    if (sp->n_col > 1 && sp->col_fd) {
        if (lk.uniform_1d) {
            ci_fd0 = (int32_t)floor((0.0 - lk.fd0) * lk.inv_dfd + 0.5);
            if (ci_fd0 < 0) ci_fd0 = 0;
            if (ci_fd0 >= sp->n_col) ci_fd0 = sp->n_col - 1;
        } else {
            double best_d2 = DBL_MAX;
            for (int32_t c = 0; c < sp->n_col; c++) {
                double d1 = (0.0 - sp->col_fd[c]) * lk.inv_scale_fd;
                double d2 = sp->col_fdd ? ((0.0 - sp->col_fdd[c]) * lk.inv_scale_fdd) : 0.0;
                double dist2 = d1 * d1 + d2 * d2;
                if (dist2 < best_d2) { best_d2 = dist2; ci_fd0 = c; }
            }
        }
    }
    float2 cp_fd0 = h_col_ph[ci_fd0];
    double t0_val = h_smeta[s_start].t_mid;

    size_t smeta_bytes = (size_t)sp->n_seg * sizeof(vn_gpu_seg_meta_t);
    size_t binfo_bytes = (size_t)N * sizeof(vn_gpu_blk_info_t);
    size_t babc_bytes = (size_t)N * sizeof(float4);
    size_t col_ph_bytes = (size_t)sp->n_col * sizeof(float2);
    size_t col_fd_bytes = (sp->n_col > 1 && sp->col_fd) ? (size_t)sp->n_col * sizeof(double) : 0;
    size_t col_fdd_bytes = (sp->n_col > 1 && sp->col_fdd) ? (size_t)sp->n_col * sizeof(double) : 0;
    size_t meta_total = smeta_bytes + binfo_bytes + 2u * babc_bytes + col_ph_bytes + col_fd_bytes + col_fdd_bytes + 256;

    vn_status st = VN_OK;
    if (meta_total > g_sc_meta_cap || !g_sc_meta_dev) {
        if (g_sc_meta_dev) {
            cudaStreamSynchronize(stream);
            vn_gpu_free(g_sc_meta_dev, g_sc_meta_cap);
            g_sc_meta_dev = NULL;
            g_sc_meta_cap = 0;
        }
        if ((st = vn_gpu_alloc(meta_total, &g_sc_meta_dev)) != VN_OK) {
            free(h_smeta); free(h_binfo); free(h_babc); free(h_blmax); free(h_col_ph);
            return st;
        }
        g_sc_meta_cap = meta_total;
    }
    char *mp = (char *)g_sc_meta_dev;
    vn_gpu_seg_meta_t *d_smeta = (vn_gpu_seg_meta_t *)mp; mp += ((smeta_bytes + 15) & ~15u);
    vn_gpu_blk_info_t *d_binfo = (vn_gpu_blk_info_t *)mp; mp += ((binfo_bytes + 15) & ~15u);
    float4 *d_babc = (float4 *)mp; mp += ((babc_bytes + 15) & ~15u);
    float4 *d_blmax = (float4 *)mp; mp += ((babc_bytes + 15) & ~15u);
    float2 *d_col_ph = (float2 *)mp; mp += ((col_ph_bytes + 15) & ~15u);
    double *d_col_fd = NULL, *d_col_fdd = NULL;
    if (col_fd_bytes) { d_col_fd = (double *)mp; mp += ((col_fd_bytes + 15) & ~15u); }
    if (col_fdd_bytes) { d_col_fdd = (double *)mp; mp += ((col_fdd_bytes + 15) & ~15u); }

    cudaMemcpyAsync(d_smeta, h_smeta, smeta_bytes, cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_binfo, h_binfo, binfo_bytes, cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_babc, h_babc, babc_bytes, cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_blmax, h_blmax, babc_bytes, cudaMemcpyHostToDevice, stream);
    cudaMemcpyAsync(d_col_ph, h_col_ph, col_ph_bytes, cudaMemcpyHostToDevice, stream);
    if (d_col_fd) cudaMemcpyAsync(d_col_fd, sp->col_fd, col_fd_bytes, cudaMemcpyHostToDevice, stream);
    if (d_col_fdd) cudaMemcpyAsync(d_col_fdd, sp->col_fdd, col_fdd_bytes, cudaMemcpyHostToDevice, stream);
    lk.col_fd = d_col_fd;
    lk.col_fdd = d_col_fdd;
    lk.col_phasor = d_col_ph;

    cudaStreamSynchronize(stream);
    free(h_smeta); free(h_binfo); free(h_babc); free(h_blmax); free(h_col_ph);

    g_sc_meta_key_sp = sp->data;
    g_sc_meta_nseg = sp->n_seg;
    g_sc_meta_ncol = sp->n_col;
    g_sc_meta_N = N;
    g_sc_meta_G = G;
    g_sc_meta_Mact = M_act;
    g_sc_all_uniform = all_uniform;
    g_sc_all_active = (M_act == (int32_t)M_tot) ? 1 : 0;
    g_sc_all_k0_eq = all_k0_eq;
    g_sc_all_u_zero = all_u_zero;
    g_sc_k0_0 = k0_0;
    g_sc_t0 = t0_val;
    g_sc_ci_fd0 = ci_fd0;
    g_sc_cp_fd0 = cp_fd0;
    g_sc_global_h = 0.0;
    g_sc_global_uniform = host_block_is_uniform(sp->t_mid, s_start, s_start + (int32_t)M_tot, &g_sc_global_h);
    g_sc_meta_hash = meta_sig;
    g_sc_d_smeta = d_smeta;
    g_sc_d_binfo = d_binfo;
    g_sc_d_babc = d_babc;
    g_sc_d_blmax = d_blmax;
    g_sc_lk_cached = lk;

    *M_act_out = M_act;
    *d_smeta_out = d_smeta;
    *d_binfo_out = d_binfo;
    *d_babc_out = d_babc;
    *d_blmax_out = d_blmax;
    *lk_out = lk;
    return VN_OK;
}

/* Shared kernel dispatcher operating on already-resident d_f, d_fd, d_fdd -> d_stat (slots 5, 6 only). */
static vn_status sc_launch_dev(const vn_combine_spec *spec, const vn_segspectra *sp, const void *d_sp,
                               int32_t M_act, const vn_gpu_seg_meta_t *d_smeta, const vn_gpu_blk_info_t *d_binfo,
                               const float4 *d_babc, vn_gpu_col_lk_t lk,
                               const double *d_f, const double *d_fd, const double *d_fdd,
                               int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                               int already_sorted, float *d_stat, vn_counters *cnt, cudaStream_t stream) {
    const int32_t N = spec->N;
    const int32_t G = (spec->G > 0) ? spec->G : 1;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    const int32_t s_start = (sp->n_seg - (int32_t)M_tot) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const double inv_df = (double)sp->P * sp->T_seg;
    const double m2 = sp->T_seg * sp->T_seg / 12.0;
    const size_t col_stride4 = (size_t)sp->stride;
    const size_t seg_stride4 = (size_t)sp->n_col * col_stride4;
    const size_t det_stride4 = (size_t)sp->n_seg * seg_stride4;
    const size_t tpl_al = ((size_t)n_tpl * sizeof(double) + 63u) & ~63u;
    const size_t stat_bytes = (size_t)n_tpl * sizeof(float);

    const int stat_mode = (spec->stat != 0) ? 1 : 0;
    const int all_fd_zero = (all_fdd_zero && all_fd_eq && fd_const == 0.0) ? 1 : 0;
    vn_combiner_variant var = spec->variant;
    if (var == VN_VAR_AUTO) var = stat_mode ? VN_VAR_SEG_REC : ((sp->P == 1) ? VN_VAR_SEG_D4 : VN_VAR_SEG_REC);
    if (stat_mode && (spec->stat != 1 || var != VN_VAR_SEG_REC || spec->bt_P > 0)) return VN_ENOTIMPL;
    const int use_fd0_fast = (stat_mode == 0 && var != VN_VAR_SEG_D4 && sp->n_det_out == 1 && all_fd_zero &&
                              !lk.has_col_shift && g_sc_global_uniform && g_sc_all_active && g_sc_all_k0_eq &&
                              g_sc_all_u_zero) ? 1 : 0;
    const double *eff_fd = all_fd_eq ? NULL : d_fd;

    /* Helper lambda: optional 1-block frequency/bin sort (<= 8192 templates) in slot 6. */
    auto maybe_sort_templates = [&](const double *&use_f, const double *&use_fd, int32_t *&d_perm,
                                    int use_bin_sort, int64_t pad_minus_k0) {
        if (n_tpl >= 256 && n_tpl <= 8192 && M_tot >= 256) {
            void *d_sort = NULL;
            size_t perm_bytes = ((size_t)n_tpl * sizeof(int32_t) + 63u) & ~63u;
            size_t sort_need = (eff_fd ? 2u : 1u) * tpl_al + perm_bytes;
            if (vn_gpu_scratch_get(6, sort_need, &d_sort) == VN_OK) {
                double *d_fs = (double *)d_sort;
                double *d_fds = eff_fd ? (double *)((char *)d_sort + tpl_al) : NULL;
                d_perm = (int32_t *)((char *)d_sort + (eff_fd ? 2u : 1u) * tpl_al);
                if (use_bin_sort && !eff_fd && row_len > 0 && row_len < 65534) {
                    int32_t sbits = 8;
                    while (sbits < 16 && (int64_t)((1u << sbits) - 2u) < row_len) sbits++;
                    if (n_tpl <= 1024) {
                        k_segcomb_block_sort_bin<128, 8><<<1, 128, 0, stream>>>(
                            d_f, (int32_t)n_tpl, inv_df, pad_minus_k0, row_len, sbits, d_fs, d_perm);
                    } else if (n_tpl <= 2048) {
                        k_segcomb_block_sort_bin<128, 16><<<1, 128, 0, stream>>>(
                            d_f, (int32_t)n_tpl, inv_df, pad_minus_k0, row_len, sbits, d_fs, d_perm);
                    } else if (n_tpl <= 4096) {
                        k_segcomb_block_sort_bin<256, 16><<<1, 256, 0, stream>>>(
                            d_f, (int32_t)n_tpl, inv_df, pad_minus_k0, row_len, sbits, d_fs, d_perm);
                    } else {
                        k_segcomb_block_sort_bin<512, 16><<<1, 512, 0, stream>>>(
                            d_f, (int32_t)n_tpl, inv_df, pad_minus_k0, row_len, sbits, d_fs, d_perm);
                    }
                } else if (n_tpl <= 4096) {
                    k_segcomb_block_sort<256, 16><<<1, 256, 0, stream>>>(
                        d_f, eff_fd, (int32_t)n_tpl, d_fs, d_fds, d_perm);
                } else {
                    k_segcomb_block_sort<512, 16><<<1, 512, 0, stream>>>(
                        d_f, eff_fd, (int32_t)n_tpl, d_fs, d_fds, d_perm);
                }
                use_f = d_fs;
                use_fd = d_fds;
            }
        }
    };

    /* Helper lambda: large-list GPU locality permutation by 32-bit (fd_bucket, f_bin) in slot 6 for 3D a3star!
     * Skipped completely when already_sorted==1 (children already emitted in (c1, c2, c0) fd-outer/f-inner order!). */
    auto maybe_sort_large_perm = [&](int32_t *&d_perm_out) {
        if (already_sorted) return;
        if (n_tpl >= 256 && n_tpl <= (int64_t)INT32_MAX && M_tot >= 16) {
            size_t tb = 0;
            cub::DeviceRadixSort::SortPairs((void *)NULL, tb, (uint32_t *)NULL, (uint32_t *)NULL,
                                            (int32_t *)NULL, (int32_t *)NULL, (int)n_tpl, 0, 32, stream);
            size_t ok0 = 0;
            size_t ok1 = VN_ROUND_UP(ok0 + (size_t)n_tpl * sizeof(uint32_t), 64);
            size_t ov0 = VN_ROUND_UP(ok1 + (size_t)n_tpl * sizeof(uint32_t), 64);
            size_t ov1 = VN_ROUND_UP(ov0 + (size_t)n_tpl * sizeof(int32_t), 64);
            size_t otb = VN_ROUND_UP(ov1 + (size_t)n_tpl * sizeof(int32_t), 64);
            uint8_t *d_ws6 = NULL;
            if (vn_gpu_scratch_get(6, otb + tb + 64u, (void **)&d_ws6) == VN_OK) {
                uint32_t *d_k0 = (uint32_t *)(d_ws6 + ok0);
                uint32_t *d_k1 = (uint32_t *)(d_ws6 + ok1);
                int32_t  *d_v0 = (int32_t *)(d_ws6 + ov0);
                int32_t  *d_v1 = (int32_t *)(d_ws6 + ov1);
                double T_span = (M_tot > 1)
                    ? fabs(sp->t_mid[s_start + (int32_t)M_tot - 1] - sp->t_mid[s_start])
                    : sp->T_seg;
                double fd_scale = (lk.n_col > 1 && lk.uniform_1d && lk.inv_dfd != 0.0)
                    ? fabs(lk.inv_dfd)
                    : (0.25 * (T_span > 0.0 ? T_span : sp->T_seg) * inv_df);
                int32_t bin_shift = 0;
                while ((row_len >> bin_shift) > 262143LL && bin_shift < 16) bin_shift++;
                unsigned gk = (unsigned)((n_tpl + 255) / 256);
                k_segcomb_locality_keys32<<<gk, 256, 0, stream>>>(
                    d_f, eff_fd, n_tpl, inv_df, fd_scale, g_sc_k0_0, sp->pad_bins, bin_shift, d_k0, d_v0);
                cub::DeviceRadixSort::SortPairs(d_ws6 + otb, tb, d_k0, d_k1, d_v0, d_v1, (int)n_tpl, 0, 32, stream);
                d_perm_out = d_v1;
            }
        }
    };

    const int sm_cnt = vn_gpu_sm_count();
    const unsigned target_8 = (unsigned)((sm_cnt > 0 ? sm_cnt : 30) * 8);
    const unsigned target_12 = (unsigned)((sm_cnt > 0 ? sm_cnt : 30) * 12);
    const int64_t min_1d_tpl = (int64_t)((sm_cnt > 0 ? sm_cnt : 30) * 128);
    const size_t part_cap = (vn_gpu_vram_budget() >= (12ULL << 30)) ? (512ULL << 20) : (64ULL << 20);
    const int32_t max_ch_2d = (sm_cnt >= 64) ? 128 : 64;
    const unsigned blk = 256;
    if (var == VN_VAR_SEG_D4) {
        unsigned grd = (unsigned)((n_tpl + blk - 1) / blk);
        k_segcomb_d4<<<grd, blk, 0, stream>>>(
            (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, d_smeta, d_binfo, lk,
            d_f, d_fd, d_fdd, n_tpl, stat_mode, d_stat);
    } else if (use_fd0_fast && n_tpl >= 64) {
        const unsigned blk2 = 128;
        unsigned gx = (unsigned)((n_tpl + blk2 - 1) / blk2);
        const float4 *col_base0 = (const float4 *)d_sp + (size_t)g_sc_ci_fd0 * col_stride4;
        const int64_t pad_minus_k0 = (int64_t)sp->pad_bins - g_sc_k0_0;
        const int has_col0 = (sp->n_col > 1) ? 1 : 0;

        const double *use_f = d_f;
        const double *use_fd_unused = NULL;
        int32_t *d_perm = NULL;
        maybe_sort_templates(use_f, use_fd_unused, d_perm, 1, pad_minus_k0);

        if (n_tpl >= min_1d_tpl && M_tot <= 512) {
            k_segcomb_fd0_1d<<<gx, blk2, 0, stream>>>(
                col_base0, seg_stride4, row_len, pad_minus_k0, inv_df,
                s_start, N, G, g_sc_t0, g_sc_global_h, g_sc_cp_fd0.x, g_sc_cp_fd0.y, has_col0,
                d_babc, use_f, d_perm, n_tpl, d_stat);
        } else if (N >= 8) {
            int32_t target_y = (int32_t)((target_12 + gx - 1u) / gx);
            int32_t n_chunks = target_y;
            if (N <= max_ch_2d && N > target_y && N <= 2 * target_y) n_chunks = N;
            if (n_chunks > N) n_chunks = N;
            if (n_chunks > max_ch_2d) n_chunks = max_ch_2d;
            if (n_chunks < 1) n_chunks = 1;
            if (n_chunks > 1) cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
            dim3 grd2(gx, (unsigned)n_chunks, 1);
            k_segcomb_fd0_2d_n<<<grd2, blk2, 0, stream>>>(
                col_base0, seg_stride4, row_len, pad_minus_k0, inv_df,
                s_start, N, G, n_chunks, g_sc_t0, g_sc_global_h, g_sc_cp_fd0.x, g_sc_cp_fd0.y, has_col0,
                d_babc, use_f, d_perm, n_tpl, d_stat);
        } else if (G >= 32) {
            const unsigned blkg = (n_tpl <= 1536) ? 64u : 128u;
            const unsigned gxg = (unsigned)((n_tpl + blkg - 1) / blkg);
            int32_t max_ch_g = G / 16;
            if (max_ch_g < 1) max_ch_g = 1;
            int32_t target_y = (int32_t)((target_8 + gxg - 1u) / gxg);
            int32_t n_chunks = (target_y + N - 1) / N;
            if (n_chunks < 1) n_chunks = 1;
            if (n_chunks > max_ch_g) n_chunks = max_ch_g;
            int32_t max_ny = (sm_cnt >= 64) ? 128 : 48;
            if ((int64_t)N * (int64_t)n_chunks > max_ny) {
                n_chunks = (int32_t)(max_ny / (N > 0 ? N : 1));
                if (n_chunks < 1) n_chunks = 1;
            }
            size_t part4_bytes = (size_t)N * (size_t)n_chunks * (size_t)n_tpl * sizeof(float4);
            void *d_part4 = NULL;
            if (part4_bytes <= part_cap && vn_gpu_scratch_get(5, part4_bytes, &d_part4) == VN_OK) {
                int use_fused_red = 0;
                if (gxg <= SC_DONE_CAP) {
                    if (!g_sc_done_dev) {
                        void *dp = NULL;
                        if (vn_gpu_alloc(SC_DONE_CAP * sizeof(int), &dp) == VN_OK) {
                            cudaMemsetAsync(dp, 0, SC_DONE_CAP * sizeof(int), stream);
                            g_sc_done_dev = (int *)dp;
                        }
                    }
                    if (g_sc_done_dev) use_fused_red = 1;
                }
                dim3 grd2(gxg, (unsigned)(N * n_chunks), 1);
                k_segcomb_fd0_2d_g<<<grd2, blkg, 0, stream>>>(
                    col_base0, seg_stride4, row_len, pad_minus_k0, inv_df,
                    s_start, N, G, n_chunks, g_sc_t0, g_sc_global_h, g_sc_cp_fd0.x, g_sc_cp_fd0.y, has_col0,
                    d_babc, use_f, d_perm, n_tpl, (float4 *)d_part4,
                    use_fused_red ? g_sc_done_dev : NULL, d_stat);
                if (!use_fused_red) {
                    k_segcomb_reduce4_babc<<<(unsigned)((n_tpl + blk - 1) / blk), blk, 0, stream>>>(
                        (const float4 *)d_part4, d_babc, N, n_chunks, d_perm, n_tpl, d_stat);
                }
            } else {
                k_segcomb_fd0_1d<<<gx, blk2, 0, stream>>>(
                    col_base0, seg_stride4, row_len, pad_minus_k0, inv_df,
                    s_start, N, G, g_sc_t0, g_sc_global_h, g_sc_cp_fd0.x, g_sc_cp_fd0.y, has_col0,
                    d_babc, use_f, d_perm, n_tpl, d_stat);
            }
        } else {
            k_segcomb_fd0_1d<<<gx, blk2, 0, stream>>>(
                col_base0, seg_stride4, row_len, pad_minus_k0, inv_df,
                s_start, N, G, g_sc_t0, g_sc_global_h, g_sc_cp_fd0.x, g_sc_cp_fd0.y, has_col0,
                d_babc, use_f, d_perm, n_tpl, d_stat);
        }
    } else if (stat_mode == 0 && sp->n_det_out == 1 && all_fdd_zero && g_sc_global_uniform && !lk.has_col_shift &&
               n_tpl >= min_1d_tpl && M_tot <= 512) {
        const unsigned blk1 = 128;
        unsigned grd1 = (unsigned)((n_tpl + blk1 - 1) / blk1);
        k_segcomb_1d_nofdd<<<grd1, blk1, 0, stream>>>(
            (const float4 *)d_sp, seg_stride4, col_stride4,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, g_sc_global_h,
            d_smeta, lk, d_f, eff_fd, fd_const, n_tpl, d_stat);
    } else if (stat_mode == 0 && N >= 8 && n_tpl >= 64 && sp->n_det_out == 1 && all_fdd_zero && g_sc_global_uniform && !lk.has_col_shift) {
        const unsigned blk2 = 128;
        unsigned gx = (unsigned)((n_tpl + blk2 - 1) / blk2);
        int32_t target_y = (int32_t)((target_8 + gx - 1u) / gx);
        int32_t n_chunks = target_y;
        if (N <= max_ch_2d && N > target_y && N <= 2 * target_y) n_chunks = N;
        if (n_chunks > N) n_chunks = N;
        if (n_chunks > max_ch_2d) n_chunks = max_ch_2d;
        if (n_chunks < 1) n_chunks = 1;
        const double *use_f = d_f;
        const double *use_fd = eff_fd;
        int32_t *d_perm = NULL;
        maybe_sort_templates(use_f, use_fd, d_perm, 0, 0);
        if (n_chunks > 1) cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
        dim3 grd2(gx, (unsigned)n_chunks, 1);
        k_segcomb_2d_n_chunked<<<grd2, blk2, 0, stream>>>(
            (const float4 *)d_sp, seg_stride4, col_stride4,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks, g_sc_global_h,
            d_smeta, lk, use_f, use_fd, fd_const, d_perm, n_tpl, d_stat);
    } else if ((N >= 8 || (N >= 4 && G >= 2 && G <= 4)) && n_tpl >= 64) {
        const unsigned blk2 = 128;
        unsigned gx = (unsigned)((n_tpl + blk2 - 1) / blk2);
        int32_t target_y = (int32_t)((target_8 + gx - 1u) / gx);
        int32_t n_chunks = target_y;
        if (N <= max_ch_2d && N > target_y && N <= 2 * target_y) n_chunks = N;
        /* L2-tile N-chunks when total accessed spectra exceed A100 L2 (~24 MiB) and n_tpl is large,
         * capping chunks at 16 for huge n_tpl so we don't re-read lam_f/fd/fdd/perm + atomicAdd 50+ times! */
        size_t sp_used_bytes = (size_t)N * (size_t)G * seg_stride4 * sizeof(float4) * (size_t)sp->n_det_out;
        int32_t l2_cap = (n_tpl >= 262144) ? 16 : 64;
        if (sp_used_bytes > (24ULL << 20) && n_tpl >= 8192) {
            int32_t l2_ch = (int32_t)((sp_used_bytes + (32ULL << 20) - 1) / (32ULL << 20));
            if (l2_ch > l2_cap) l2_ch = l2_cap;
            if (l2_ch > n_chunks) n_chunks = l2_ch;
        }
        if (n_chunks > N) n_chunks = N;
        if (n_chunks > (sp_used_bytes > (24ULL << 20) ? l2_cap : max_ch_2d))
            n_chunks = (sp_used_bytes > (24ULL << 20) ? l2_cap : max_ch_2d);
        if (n_chunks < 1) n_chunks = 1;
        int32_t *d_perm = NULL;
        maybe_sort_large_perm(d_perm);
        float4 *d_w4 = NULL;
        if (stat_mode != 0 && n_chunks > 1) {
            size_t w4_bytes = (size_t)n_tpl * sizeof(float4);
            void *dw = NULL;
            if (w4_bytes <= part_cap && vn_gpu_scratch_get(5, w4_bytes, &dw) == VN_OK) {
                d_w4 = (float4 *)dw;
                cudaMemsetAsync(d_w4, 0, w4_bytes, stream);
            } else {
                n_chunks = 1;
            }
        } else if (stat_mode == 0 && n_chunks > 1) {
            cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
        }
        dim3 grd2(gx, (unsigned)n_chunks, 1);
        if (G == 2 && sp->n_det_out == 1 && g_sc_global_uniform) {
            if (stat_mode == 0) {
                k_segcomb_2d_n_chunked_unif_g2<0><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, seg_stride4, col_stride4,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks, g_sc_global_h,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
            } else {
                k_segcomb_2d_n_chunked_unif_g2<1><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, seg_stride4, col_stride4,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks, g_sc_global_h,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, d_w4);
            }
        } else if (sp->n_det_out == 1 && g_sc_global_uniform && G >= 3) {
            if (stat_mode == 0) {
                k_segcomb_2d_n_chunked_unif_gen<0><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, seg_stride4, col_stride4,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks, g_sc_global_h,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
            } else {
                k_segcomb_2d_n_chunked_unif_gen<1><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, seg_stride4, col_stride4,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks, g_sc_global_h,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, d_w4);
            }
        } else if (G == 2) {
            if (stat_mode == 0) {
                k_segcomb_2d_n_chunked_gen_g234<2, 0><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
            } else {
                k_segcomb_2d_n_chunked_gen_g234<2, 1><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, d_w4);
            }
        } else if (G == 3) {
            if (stat_mode == 0) {
                k_segcomb_2d_n_chunked_gen_g234<3, 0><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
            } else {
                k_segcomb_2d_n_chunked_gen_g234<3, 1><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, d_w4);
            }
        } else if (G == 4) {
            if (stat_mode == 0) {
                k_segcomb_2d_n_chunked_gen_g234<4, 0><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
            } else {
                k_segcomb_2d_n_chunked_gen_g234<4, 1><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, n_chunks,
                    g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, d_w4);
            }
        } else {
            if (stat_mode == 0) {
                k_segcomb_2d_n_chunked_gen<0><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks,
                    d_smeta, d_binfo, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
            } else {
                k_segcomb_2d_n_chunked_gen<1><<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks,
                    d_smeta, d_binfo, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, d_w4);
            }
        }
        if (stat_mode != 0 && n_chunks > 1) {
            k_segcomb_lmax_finalize<<<(unsigned)((n_tpl + blk - 1) / blk), blk, 0, stream>>>(d_w4, n_tpl, d_stat);
        }
    } else if (G >= 32 && n_tpl >= 64) {
        const unsigned blk2 = 128;
        unsigned gx = (unsigned)((n_tpl + blk2 - 1) / blk2);
        int32_t max_ch_g = G / 32;
        if (max_ch_g < 1) max_ch_g = 1;
        int32_t target_y = (int32_t)((target_8 + gx - 1u) / gx);
        int32_t n_chunks = (target_y + N - 1) / N;
        if (n_chunks < 1) n_chunks = 1;
        if (n_chunks > max_ch_g) n_chunks = max_ch_g;
        if ((int64_t)N * (int64_t)n_chunks > max_ch_2d) {
            n_chunks = (int32_t)(max_ch_2d / (N > 0 ? N : 1));
            if (n_chunks < 1) n_chunks = 1;
        }
        /* Zero-part7 direct path when n_chunks == 1 (e.g. smb-b2400 stage 2 N=1, G=36/144): avoids 112 MB part7 write + reduce! */
        if (n_chunks == 1 && !(stat_mode == 0 && sp->n_det_out == 1 && all_fdd_zero && g_sc_all_uniform && !lk.has_col_shift)) {
            int32_t *d_perm = NULL;
            maybe_sort_large_perm(d_perm);
            dim3 grd2(gx, 1u, 1u);
            if (sp->n_det_out == 1 && g_sc_global_uniform) {
                if (stat_mode == 0) {
                    k_segcomb_2d_n_chunked_unif_gen<0><<<grd2, blk2, 0, stream>>>(
                        (const float4 *)d_sp, seg_stride4, col_stride4,
                        row_len, sp->pad_bins, inv_df, m2, s_start, N, G, 1, g_sc_global_h,
                        g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
                } else {
                    k_segcomb_2d_n_chunked_unif_gen<1><<<grd2, blk2, 0, stream>>>(
                        (const float4 *)d_sp, seg_stride4, col_stride4,
                        row_len, sp->pad_bins, inv_df, m2, s_start, N, G, 1, g_sc_global_h,
                        g_sc_all_active, d_smeta, d_babc, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
                }
            } else {
                if (stat_mode == 0) {
                    k_segcomb_2d_n_chunked_gen<0><<<grd2, blk2, 0, stream>>>(
                        (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                        row_len, sp->pad_bins, inv_df, m2, s_start, N, G, 1,
                        d_smeta, d_binfo, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
                } else {
                    k_segcomb_2d_n_chunked_gen<1><<<grd2, blk2, 0, stream>>>(
                        (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                        row_len, sp->pad_bins, inv_df, m2, s_start, N, G, 1,
                        d_smeta, d_binfo, lk, d_f, d_fd, d_fdd, d_perm, n_tpl, d_stat, NULL);
                }
            }
        } else {
        size_t part_bytes = (size_t)N * (size_t)n_chunks * (size_t)n_tpl * 7u * sizeof(float);
        void *d_part = NULL;
        if (n_chunks * N <= max_ch_2d && part_bytes <= part_cap &&
            vn_gpu_scratch_get(5, part_bytes, &d_part) == VN_OK) {
            dim3 grd2(gx, (unsigned)(N * n_chunks), 1);
            int32_t *d_perm = NULL;
            if (stat_mode == 0 && sp->n_det_out == 1 && all_fdd_zero && g_sc_all_uniform && !lk.has_col_shift && (G / n_chunks) >= 4) {
                const double *use_f = d_f;
                const double *use_fd = eff_fd;
                maybe_sort_templates(use_f, use_fd, d_perm, 0, 0);
                k_segcomb_2d_nofdd<<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, seg_stride4, col_stride4,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks,
                    d_smeta, d_binfo, lk, use_f, use_fd, fd_const, n_tpl, (float *)d_part);
            } else {
                maybe_sort_large_perm(d_perm);
                k_segcomb_2d_g<<<grd2, blk2, 0, stream>>>(
                    (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, n_chunks, d_smeta, d_binfo, lk,
                    d_f, d_fd, d_fdd, d_perm, n_tpl, (float *)d_part);
            }
            k_segcomb_reduce_chunks<<<(unsigned)((n_tpl + blk - 1) / blk), blk, 0, stream>>>(
                (const float *)d_part, N, n_chunks, d_perm, n_tpl, stat_mode, d_stat);
        } else {
            unsigned grd = (unsigned)((n_tpl * 16 + blk - 1) / blk);
            k_segcomb_coop_g<16><<<grd, blk, 0, stream>>>(
                (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
                row_len, sp->pad_bins, inv_df, m2, s_start, N, G, d_smeta, d_binfo, lk,
                d_f, d_fd, d_fdd, n_tpl, stat_mode, d_stat);
        }
        }
    } else if (stat_mode == 0 && G >= 2 && G < 32 && N >= 4 && n_tpl >= 64 &&
               sp->n_det_out == 1 && all_fdd_zero && g_sc_all_uniform && !lk.has_col_shift) {
        const unsigned blk2 = 128;
        unsigned gx = (unsigned)((n_tpl + blk2 - 1) / blk2);
        cudaMemsetAsync(d_stat, 0, stat_bytes, stream);
        dim3 grd2(gx, (unsigned)N, 1);
        k_segcomb_2d_n_direct<<<grd2, blk2, 0, stream>>>(
            (const float4 *)d_sp, seg_stride4, col_stride4,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G,
            d_smeta, d_binfo, lk, d_f, eff_fd, fd_const, n_tpl, d_stat);
    } else if (n_tpl <= 2048 && G >= 256) {
        unsigned grd = (unsigned)((n_tpl * 32 + blk - 1) / blk);
        k_segcomb_coop_g<32><<<grd, blk, 0, stream>>>(
            (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, d_smeta, d_binfo, lk,
            d_f, d_fd, d_fdd, n_tpl, stat_mode, d_stat);
    } else if (n_tpl < 8192 && G >= 64) {
        unsigned grd = (unsigned)((n_tpl * 16 + blk - 1) / blk);
        k_segcomb_coop_g<16><<<grd, blk, 0, stream>>>(
            (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, d_smeta, d_binfo, lk,
            d_f, d_fd, d_fdd, n_tpl, stat_mode, d_stat);
    } else if (n_tpl < 8192 && N >= 8) {
        unsigned grd = (unsigned)((n_tpl * 16 + blk - 1) / blk);
        k_segcomb_coop_n<16><<<grd, blk, 0, stream>>>(
            (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, d_smeta, d_binfo, lk,
            d_f, d_fd, d_fdd, n_tpl, stat_mode, d_stat);
    } else {
        int32_t *d_perm = NULL;
        maybe_sort_large_perm(d_perm);
        unsigned grd = (unsigned)((n_tpl + blk - 1) / blk);
        k_segcomb_1t<<<grd, blk, 0, stream>>>(
            (const float4 *)d_sp, det_stride4, seg_stride4, col_stride4, sp->n_det_out,
            row_len, sp->pad_bins, inv_df, m2, s_start, N, G, d_smeta, d_binfo, lk,
            d_f, d_fd, d_fdd, d_perm, n_tpl, stat_mode, d_stat);
    }

    {
        cudaError_t ce = cudaGetLastError();
        if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_coh_segcomb/list_dev_kernel", (int)ce, VN_EINTERNAL);
    }
    vn_count(cnt, VN_U_TEMPLATE, (uint64_t)n_tpl);
    vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)n_tpl * (uint64_t)M_act);
    vn_count(cnt, VN_U_SEGCOMB_FLOP, (uint64_t)n_tpl * (52u * (uint64_t)M_act + 300u));
    return VN_OK;
}

extern "C" vn_status vn_gpu_coh_segcomb_list_dev_ex(const vn_combine_spec *spec, const vn_segspectra *sp,
                                                    const double *d_f, const double *d_fd, const double *d_fdd,
                                                    int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                                    int already_sorted, float *d_stat, vn_counters *cnt) {
    if (!spec || !sp || n_tpl < 0 || (n_tpl > 0 && (!d_f || !d_fd || !d_fdd || !d_stat))) return VN_EINVAL;
    const int32_t N = spec->N;
    const int32_t G = (spec->G > 0) ? spec->G : 1;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    if (M_tot < 1 || M_tot > (int64_t)sp->n_seg) return VN_EINVAL;
    if (sp->emit != VN_EMIT_COMPLEX || !sp->data || !sp->t_mid || !sp->abc || sp->n_det_out < 1) return VN_EINVAL;
    if (n_tpl == 0) return VN_OK;

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const size_t col_stride4 = (size_t)sp->stride;
    const size_t seg_stride4 = (size_t)sp->n_col * col_stride4;
    const size_t det_stride4 = (size_t)sp->n_seg * seg_stride4;
    const size_t sp_bytes = (size_t)sp->n_det_out * det_stride4 * sizeof(float4);
    void *d_sp = NULL;
    if ((st = vn_gpu_res_get_ro(sp->data, sp_bytes, &d_sp)) != VN_OK) return st;

    int32_t M_act = 0;
    vn_gpu_seg_meta_t *d_smeta = NULL;
    vn_gpu_blk_info_t *d_binfo = NULL;
    float4 *d_babc = NULL, *d_blmax = NULL;
    vn_gpu_col_lk_t lk;
    if ((st = sc_ensure_meta(sp, N, G, stream, &M_act, &d_smeta, &d_binfo, &d_babc, &d_blmax, &lk)) != VN_OK) return st;

    const float4 *d_bcoef = (spec->stat != 0) ? d_blmax : d_babc;
    return sc_launch_dev(spec, sp, d_sp, M_act, d_smeta, d_binfo, d_bcoef, lk,
                         d_f, d_fd, d_fdd, n_tpl, all_fdd_zero, all_fd_eq, fd_const,
                         already_sorted, d_stat, cnt, stream);
}

extern "C" vn_status vn_gpu_coh_segcomb_list_dev(const vn_combine_spec *spec, const vn_segspectra *sp,
                                                 const double *d_f, const double *d_fd, const double *d_fdd,
                                                 int64_t n_tpl, int all_fdd_zero, int all_fd_eq, double fd_const,
                                                 float *d_stat, vn_counters *cnt) {
    return vn_gpu_coh_segcomb_list_dev_ex(spec, sp, d_f, d_fd, d_fdd, n_tpl,
                                          all_fdd_zero, all_fd_eq, fd_const, 0, d_stat, cnt);
}

/* ---- host entry point: vn_gpu_coh_segcomb_list ------------------------------------------------------------------ */
extern "C" vn_status vn_gpu_coh_segcomb_list(const vn_combine_spec *spec, const vn_segspectra *sp,
                                             const vn_templates *tpl, float *stat, vn_counters *cnt) {
    if (!spec || !sp || !tpl || (!stat && tpl->n > 0)) return VN_EINVAL;
    if (spec->bt_P > 0) return VN_ENOTIMPL; /* shared block table: CPU only (host fallback) */
    const int32_t N = spec->N;
    const int32_t G = (spec->G > 0) ? spec->G : 1;
    const int64_t M_tot = (int64_t)N * (int64_t)G;
    if (M_tot < 1 || M_tot > (int64_t)sp->n_seg) return VN_EINVAL;
    if (sp->emit != VN_EMIT_COMPLEX || !sp->data || !sp->t_mid || !sp->abc || sp->n_det_out < 1) return VN_EINVAL;
    if (tpl->n == 0) return VN_OK;

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t s_start = (sp->n_seg - (int32_t)M_tot) / 2;
    const int64_t row_len = (int64_t)sp->n_bins + 2 * (int64_t)sp->pad_bins;
    const double inv_df = (double)sp->P * sp->T_seg;
    const double m2 = sp->T_seg * sp->T_seg / 12.0;

    const size_t col_stride4 = (size_t)sp->stride;
    const size_t seg_stride4 = (size_t)sp->n_col * col_stride4;
    const size_t det_stride4 = (size_t)sp->n_seg * seg_stride4;
    const size_t sp_bytes = (size_t)sp->n_det_out * det_stride4 * sizeof(float4);

    void *d_sp = NULL;
    if ((st = vn_gpu_res_get_ro(sp->data, sp_bytes, &d_sp)) != VN_OK) return st;

    int32_t M_act = 0;
    vn_gpu_seg_meta_t *d_smeta = NULL;
    vn_gpu_blk_info_t *d_binfo = NULL;
    float4 *d_babc = NULL, *d_blmax = NULL;
    vn_gpu_col_lk_t lk;
    if ((st = sc_ensure_meta(sp, N, G, stream, &M_act, &d_smeta, &d_binfo, &d_babc, &d_blmax, &lk)) != VN_OK) return st;

    /* 3. Inspect template fd/fdd uniformity & allocate scratch/pinned staging. */
    size_t tpl_d_bytes = (size_t)tpl->n * sizeof(double);
    size_t tpl_al = (tpl_d_bytes + 63u) & ~63u;
    size_t stat_bytes = (size_t)tpl->n * sizeof(float);
    size_t stat_al = (stat_bytes + 63u) & ~63u;

    int all_fdd_zero = 1;
    int all_fd_eq = 1;
    const double *h_fd = tpl->lam[1];
    const double *h_fdd = tpl->lam[2];
    const double fd_const = h_fd[0];
    for (int64_t i = 0; i < tpl->n; i++) {
        if (h_fdd[i] != 0.0) { all_fdd_zero = 0; break; }
    }
    if (all_fdd_zero) {
        for (int64_t i = 1; i < tpl->n; i++) {
            if (h_fd[i] != fd_const) { all_fd_eq = 0; break; }
        }
    } else {
        all_fd_eq = 0;
    }
    const int all_fd_zero = (all_fdd_zero && all_fd_eq && fd_const == 0.0) ? 1 : 0;

    const int stat_mode = (spec->stat != 0) ? 1 : 0;
    vn_combiner_variant var = spec->variant;
    if (var == VN_VAR_AUTO) var = stat_mode ? VN_VAR_SEG_REC : ((sp->P == 1) ? VN_VAR_SEG_D4 : VN_VAR_SEG_REC);
    if (stat_mode && (spec->stat != 1 || var != VN_VAR_SEG_REC || spec->bt_P > 0)) return VN_ENOTIMPL;
    const int use_fd0_fast = (stat_mode == 0 && var != VN_VAR_SEG_D4 && sp->n_det_out == 1 && all_fd_zero &&
                              !lk.has_col_shift && g_sc_global_uniform && g_sc_all_active && g_sc_all_k0_eq &&
                              g_sc_all_u_zero) ? 1 : 0;
    const int sm_cnt_h = vn_gpu_sm_count();
    const int64_t min_1d_tpl_h = (int64_t)((sm_cnt_h > 0 ? sm_cnt_h : 30) * 128);
    const int guaranteed_nofdd_kernel =
        (stat_mode == 0 &&
         ((use_fd0_fast && tpl->n >= 64) ||
          (var != VN_VAR_SEG_D4 && sp->n_det_out == 1 && all_fdd_zero && g_sc_global_uniform && !lk.has_col_shift &&
           ((tpl->n >= min_1d_tpl_h && M_tot <= 512) || (N >= 8 && tpl->n >= 64))))) ? 1 : 0;
    const int need_fd_h2d = (!guaranteed_nofdd_kernel || !all_fd_eq) ? 1 : 0;
    const int need_fdd_h2d = (!guaranteed_nofdd_kernel) ? 1 : 0;
    const size_t h2d_planes = 1u + (size_t)need_fd_h2d + (size_t)need_fdd_h2d;
    const size_t h2d_bytes = h2d_planes * tpl_al;

    void *d_tpl_pkg = NULL, *d_stat = NULL;
    if ((st = vn_gpu_scratch_get(1, h2d_bytes, &d_tpl_pkg)) != VN_OK ||
        (st = vn_gpu_scratch_get(4, stat_al, &d_stat)) != VN_OK) {
        return st;
    }
    double *d_f = (double *)d_tpl_pkg;
    double *d_fd = need_fd_h2d ? (double *)((char *)d_tpl_pkg + tpl_al) : NULL;
    double *d_fdd = need_fdd_h2d ? (double *)((char *)d_tpl_pkg + (need_fd_h2d ? 2u : 1u) * tpl_al) : NULL;

    size_t stage_need = h2d_bytes + stat_al;
    uint8_t *pin_buf = (stage_need <= (32ULL << 20)) ? (uint8_t *)vn_gpu_staging_get(stage_need) : NULL;
    uint8_t *pin_h2d = pin_buf;
    float *pin_stat = pin_buf ? (float *)(pin_buf + h2d_bytes) : NULL;

    /* Fast path A: 3-stream full-duplex async pipeline (per-chunk memcpy+H2D || Compute || D2H+memcpy)! */
    if (stat_mode == 0 && var != VN_VAR_SEG_D4 && sp->n_det_out == 1 && all_fdd_zero && g_sc_global_uniform && !lk.has_col_shift &&
        tpl->n >= 4096 && M_tot <= 512 && pin_buf && sc_ensure_pipe()) {
        const int n_pipe = (tpl->n >= 8192) ? 4 : 2;
        cudaStream_t stream_xfer = (cudaStream_t)vn_gpu_stream_xfer();
        const unsigned blk1 = 128;
        const float4 *col_base0 = (const float4 *)d_sp + (size_t)g_sc_ci_fd0 * col_stride4;
        const int64_t pad_minus_k0 = (int64_t)sp->pad_bins - g_sc_k0_0;
        const int has_col0 = (sp->n_col > 1) ? 1 : 0;

        int64_t q0s[4], qns[4];
        for (int c = 0; c < n_pipe; c++) {
            int64_t q0 = ((int64_t)c * tpl->n) / (int64_t)n_pipe;
            int64_t q1 = ((int64_t)(c + 1) * tpl->n) / (int64_t)n_pipe;
            int64_t qn = q1 - q0;
            q0s[c] = q0; qns[c] = qn;
            if (qn <= 0) continue;
            memcpy((double *)pin_h2d + q0, tpl->lam[0] + q0, (size_t)qn * sizeof(double));
            cudaMemcpyAsync(d_f + q0, (const double *)pin_h2d + q0, (size_t)qn * sizeof(double),
                            cudaMemcpyHostToDevice, stream_xfer);
            if (need_fd_h2d) {
                memcpy((double *)(pin_h2d + tpl_al) + q0, h_fd + q0, (size_t)qn * sizeof(double));
                cudaMemcpyAsync(d_fd + q0, (const double *)(pin_h2d + tpl_al) + q0, (size_t)qn * sizeof(double),
                                cudaMemcpyHostToDevice, stream_xfer);
            }
            cudaEventRecord(g_sc_ev_h2d[c], stream_xfer);

            cudaStreamWaitEvent(stream, g_sc_ev_h2d[c], 0);
            unsigned grd1 = (unsigned)((qn + blk1 - 1) / blk1);
            if (use_fd0_fast) {
                k_segcomb_fd0_1d<<<grd1, blk1, 0, stream>>>(
                    col_base0, seg_stride4, row_len, pad_minus_k0, inv_df,
                    s_start, N, G, g_sc_t0, g_sc_global_h, g_sc_cp_fd0.x, g_sc_cp_fd0.y, has_col0,
                    d_babc, d_f + q0, NULL, qn, (float *)d_stat + q0);
            } else {
                k_segcomb_1d_nofdd<<<grd1, blk1, 0, stream>>>(
                    (const float4 *)d_sp, seg_stride4, col_stride4,
                    row_len, sp->pad_bins, inv_df, m2, s_start, N, G, g_sc_global_h,
                    d_smeta, lk, d_f + q0, d_fd ? (d_fd + q0) : NULL, fd_const, qn, (float *)d_stat + q0);
            }
            cudaEventRecord(g_sc_ev_cmp[c], stream);

            cudaStreamWaitEvent(g_sc_stream_d2h, g_sc_ev_cmp[c], 0);
            cudaMemcpyAsync(pin_stat + q0, (const float *)d_stat + q0, (size_t)qn * sizeof(float),
                            cudaMemcpyDeviceToHost, g_sc_stream_d2h);
            cudaEventRecord(g_sc_ev_d2h[c], g_sc_stream_d2h);
        }
        {
            cudaError_t ce = cudaGetLastError();
            if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_coh_segcomb/pipe_kernel", (int)ce, VN_EINTERNAL);
        }
        for (int c = 0; c < n_pipe; c++) {
            if (qns[c] <= 0) continue;
            cudaError_t ce_ev = cudaEventSynchronize(g_sc_ev_d2h[c]);
            if (ce_ev != cudaSuccess) return vn_gpu_report_cuda_err("gpu_coh_segcomb/pipe_event_sync", (int)ce_ev, VN_EINTERNAL);
            memcpy(stat + q0s[c], pin_stat + q0s[c], (size_t)qns[c] * sizeof(float));
        }

        vn_count(cnt, VN_U_TEMPLATE, (uint64_t)tpl->n);
        vn_count(cnt, VN_U_CHILD_TERM, (uint64_t)tpl->n * (uint64_t)M_act);
        vn_count(cnt, VN_U_SEGCOMB_FLOP, (uint64_t)tpl->n * (52u * (uint64_t)M_act + 300u));
        return VN_OK;
    }

    /* Standard H2D upload (only uploading required planes!). */
    if (pin_h2d) {
        memcpy(pin_h2d, tpl->lam[0], tpl_d_bytes);
        if (need_fd_h2d) memcpy(pin_h2d + tpl_al, h_fd, tpl_d_bytes);
        if (need_fdd_h2d) memcpy(pin_h2d + (need_fd_h2d ? 2u : 1u) * tpl_al, h_fdd, tpl_d_bytes);
        cudaMemcpyAsync(d_tpl_pkg, pin_h2d, h2d_bytes, cudaMemcpyHostToDevice, stream);
    } else {
        cudaMemcpyAsync(d_f, tpl->lam[0], tpl_d_bytes, cudaMemcpyHostToDevice, stream);
        if (need_fd_h2d) cudaMemcpyAsync(d_fd, h_fd, tpl_d_bytes, cudaMemcpyHostToDevice, stream);
        if (need_fdd_h2d) cudaMemcpyAsync(d_fdd, h_fdd, tpl_d_bytes, cudaMemcpyHostToDevice, stream);
    }

    const float4 *d_bcoef = (stat_mode != 0) ? d_blmax : d_babc;
    st = sc_launch_dev(spec, sp, d_sp, M_act, d_smeta, d_binfo, d_bcoef, lk,
                       d_f, d_fd, d_fdd, tpl->n, all_fdd_zero, all_fd_eq, fd_const,
                       0, (float *)d_stat, cnt, stream);
    if (st != VN_OK) return st;

    if (pin_stat) {
        cudaMemcpyAsync(pin_stat, d_stat, stat_bytes, cudaMemcpyDeviceToHost, stream);
        cudaError_t ce = cudaStreamSynchronize(stream);
        if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_coh_segcomb/pin_d2h_sync", (int)ce, VN_EINTERNAL);
        memcpy(stat, pin_stat, stat_bytes);
    } else {
        cudaMemcpyAsync(stat, d_stat, stat_bytes, cudaMemcpyDeviceToHost, stream);
        cudaError_t ce = cudaStreamSynchronize(stream);
        if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_coh_segcomb/d2h_sync", (int)ce, VN_EINTERNAL);
    }
    return VN_OK;
}

/* ---- host entry point: vn_gpu_coh_segcomb_full (chunked bank streaming through GPU list kernel) ----------------- */
static inline vn_status gpu_segcomb_column(const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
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

typedef struct {
    int32_t c[VN_NDIM];
    double lam[VN_NPHYS];
    float stat;
} gpu_sc_surv;

static int cmp_gpu_sc_surv(const void *pa, const void *pb) {
    const gpu_sc_surv *a = (const gpu_sc_surv *)pa, *b = (const gpu_sc_surv *)pb;
    for (int d = 0; d < VN_NDIM; d++) {
        if (a->c[d] < b->c[d]) return -1;
        if (a->c[d] > b->c[d]) return 1;
    }
    return 0;
}

extern "C" vn_status vn_gpu_coh_segcomb_full(const vn_combine_spec *spec, const vn_segspectra *sp,
                                             const vn_bank_tile *bank, const vn_box *box, const vn_tile_geom *tile,
                                             const vn_select_spec *sel, vn_arena *arena, vn_survivors *out,
                                             vn_counters *cnt) {
    if (!spec || !sp || !bank || !sel || !arena || !out) return VN_EINVAL;
    int32_t lo[VN_NDIM], hi[VN_NDIM];
    int nd = bank->ndim < 1 ? 1 : (bank->ndim > VN_NDIM ? VN_NDIM : bank->ndim);
    int64_t total = 1;
    for (int d = 0; d < VN_NDIM; d++) {
        if (d < nd || bank->hi[d] > bank->lo[d]) {
            lo[d] = bank->lo[d]; hi[d] = bank->hi[d];
            if (hi[d] <= lo[d]) { total = 0; }
            else total *= (int64_t)(hi[d] - lo[d]);
        } else {
            lo[d] = bank->lo[d]; hi[d] = bank->lo[d] + 1;
        }
    }
    if (total == 0) {
        if (!out->stat || out->t.cap < 1) {
            vn_status ast = vn_survivors_alloc(arena, 1, out->stage, out);
            if (ast != VN_OK) return ast;
        }
        out->t.n = 0;
        return VN_OK;
    }

    const int64_t chunk_cap = (total < 65536) ? total : 65536;
    size_t mark = vn_arena_mark(arena);
    vn_templates chunk;
    vn_status st = vn_templates_alloc(arena, chunk_cap, &chunk);
    if (st != VN_OK) return st;
    float *cstat = (float *)vn_arena_alloc(arena, (size_t)chunk_cap * sizeof(float), VN_ALIGN);
    if (!cstat) { vn_arena_release(arena, mark); return VN_ENOMEM; }

    const float thr = sel->x * (1.0f - VN_THRESH_GUARD);
    gpu_sc_surv *survs = NULL;
    int64_t n_surv = 0, cap_surv = 0;

    int64_t filled = 0;
    auto flush_chunk = [&]() -> vn_status {
        if (filled == 0) return VN_OK;
        chunk.n = filled;
        vn_status fst = vn_gpu_coh_segcomb_list(spec, sp, &chunk, cstat, cnt);
        if (fst != VN_OK) return fst;
        for (int64_t i = 0; i < filled; i++) {
            if (cstat[i] >= thr) {
                if (n_surv == cap_surv) {
                    int64_t ncap = cap_surv ? cap_surv * 2 : 256;
                    gpu_sc_surv *ns = (gpu_sc_surv *)realloc(survs, (size_t)ncap * sizeof(*ns));
                    if (!ns) return VN_ENOMEM;
                    survs = ns; cap_surv = ncap;
                }
                for (int d = 0; d < VN_NDIM; d++) survs[n_surv].c[d] = chunk.c[d][i];
                for (int d = 0; d < VN_NPHYS; d++) survs[n_surv].lam[d] = chunk.lam[d][i];
                survs[n_surv].stat = cstat[i];
                n_surv++;
            }
        }
        filled = 0;
        return VN_OK;
    };

    for (int32_t c3 = lo[3]; c3 < hi[3] && st == VN_OK; c3++) {
        for (int32_t c2 = lo[2]; c2 < hi[2] && st == VN_OK; c2++) {
            for (int32_t c1 = lo[1]; c1 < hi[1] && st == VN_OK; c1++) {
                int32_t c_rest[3] = {c1, c2, c3};
                int32_t c0_lo = 1, c0_hi = 0, c0_step = 1;
                st = gpu_segcomb_column(bank, box, tile, c_rest, &c0_lo, &c0_hi, &c0_step);
                if (st != VN_OK || c0_lo > c0_hi) continue;
                double x0_lo = (double)c0_lo + bank->shift[0];
                double x1 = (double)c1 + bank->shift[1];
                double x2 = (double)c2 + bank->shift[2];
                double lam0[VN_NPHYS];
                for (int d = 0; d < VN_NPHYS; d++) {
                    lam0[d] = bank->origin[d] + bank->gen[d][0] * x0_lo +
                              bank->gen[d][1] * x1 + bank->gen[d][2] * x2;
                }
                double dl0 = bank->gen[0][0] * (double)c0_step;
                double dl1 = bank->gen[1][0] * (double)c0_step;
                double dl2 = bank->gen[2][0] * (double)c0_step;
                int64_t nk = (int64_t)(c0_hi - c0_lo) / (int64_t)c0_step + 1;
                for (int64_t k = 0; k < nk && st == VN_OK; k++) {
                    chunk.c[0][filled] = c0_lo + (int32_t)k * c0_step;
                    chunk.c[1][filled] = c1;
                    chunk.c[2][filled] = c2;
                    chunk.c[3][filled] = c3;
                    chunk.lam[0][filled] = lam0[0] + dl0 * (double)k;
                    chunk.lam[1][filled] = lam0[1] + dl1 * (double)k;
                    chunk.lam[2][filled] = lam0[2] + dl2 * (double)k;
                    filled++;
                    if (filled == chunk_cap) st = flush_chunk();
                }
            }
        }
    }
    if (st == VN_OK) st = flush_chunk();
    vn_arena_release(arena, mark);

    if (st == VN_OK) {
        if (n_surv > 1) qsort(survs, (size_t)n_surv, sizeof(*survs), cmp_gpu_sc_surv);
        if (!out->stat || out->t.cap < n_surv) {
            int64_t need = n_surv > 0 ? n_surv : (out->t.cap > 0 ? out->t.cap : 1);
            st = vn_survivors_alloc(arena, need, out->stage, out);
        }
        if (st == VN_OK) {
            out->t.n = n_surv;
            for (int64_t i = 0; i < n_surv; i++) {
                for (int d = 0; d < VN_NDIM; d++) out->t.c[d][i] = survs[i].c[d];
                for (int d = 0; d < VN_NPHYS; d++) out->t.lam[d][i] = survs[i].lam[d];
                out->t.parent[i] = -1;
                out->t.shift_id[i] = bank->shift_id;
                out->stat[i] = survs[i].stat;
                out->flags[i] = 0;
                out->cluster[i] = 0;
                if (out->aux) out->aux[i] = 0;
            }
        }
    }
    free(survs);
    return st;
}
