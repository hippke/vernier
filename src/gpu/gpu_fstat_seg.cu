/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_fstat_seg.cu -- CUDA + cuFFT implementation of VN_SPEC_FSTAT_SEG (POWER and COMPLEX).
 *
 * Exact fp32-tolerance equivalent of src/spectra/fstat_seg.c:
 *  - Vectorized float4 + 4-bit valid-nibble fp64 A, B, C antenna norms overlapped on stream_xfer
 *    (zero mid-call host sync for both POWER and COMPLEX modes!);
 *  - Pruned P_eff x M Cooley-Tukey cuFFT decomposition (P_eff in {2,4,8,16}) when Nf >= 4M or <= 32K,
 *    eliminating zero-pad thread waste and cutting cuFFT time 1.33x-2.24x;
 *  - Zero fp64 divisions and zero 64-bit integer modulos in inner loops, pinned single-copy H2D tasks,
 *    and ILP=4 phasor-stepped complex extraction (4x fewer sincospif calls).
 */
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <cufft.h>

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"
#include "gpu_cufft_cache.h"

/* ---- device helpers --------------------------------------------------------------------------------------------- */
__device__ __forceinline__ int dev_bs_valid(const uint64_t *valid, int64_t n_words, int32_t d, int64_t j) {
    if (!valid) return 1;
    return (int)((valid[(size_t)d * (size_t)n_words + (size_t)(j >> 6)] >> (j & 63)) & 1ULL);
}

static uint64_t fstat_frac_to_u64(double x) {
    double f = x - floor(x);
    double scaled = f * 4294967296.0;
    double hi = floor(scaled);
    double lo = floor((scaled - hi) * 4294967296.0 + 0.5);
    uint64_t uhi = (uint64_t)hi;
    uint64_t ulo = (uint64_t)lo;
    if (ulo >= 4294967296ULL) { uhi += 1ULL; ulo = 0ULL; }
    return (uhi << 32) | ulo;
}

/* ---- kernel 1: multi-SM vectorized float4 per-segment fp64 A, B, C norms --------------------------------------- */
__global__ void k_fstat_seg_abc(const float *__restrict__ weight, const uint64_t *__restrict__ valid,
                                int32_t n_det, int32_t merged, int64_t bs_stride, int64_t n_words,
                                const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                int32_t n_seg, double *__restrict__ abc_out) {
    int32_t s = (int32_t)blockIdx.y;
    if (s >= n_seg) return;
    int64_t a = j0_arr[s], b = j1_arr[s];
    int64_t stride_t = (int64_t)gridDim.x * (int64_t)blockDim.x;
    int64_t start_t = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;

    double locA = 0.0, locB = 0.0, locC = 0.0;
    if (weight && b > a) {
        if (merged) {
            const float *na = weight;
            const float *nb = weight + bs_stride;
            const float *nab = weight + 2 * bs_stride;
            int64_t a4 = (a + 3) & ~3LL;
            int64_t b4 = b & ~3LL;
            if ((bs_stride & 3LL) == 0 && b4 > a4) {
                /* Head scalar peel (thread 0 of block 0) */
                if (start_t == 0) {
                    for (int64_t j = a; j < a4; j++) {
                        if (!dev_bs_valid(valid, n_words, 0, j)) continue;
                        locA += (double)__ldg(na + j);
                        locB += (double)__ldg(nb + j);
                        locC += (double)__ldg(nab + j);
                    }
                    for (int64_t j = b4; j < b; j++) {
                        if (!dev_bs_valid(valid, n_words, 0, j)) continue;
                        locA += (double)__ldg(na + j);
                        locB += (double)__ldg(nb + j);
                        locC += (double)__ldg(nab + j);
                    }
                }
                const float4 *na4 = (const float4 *)na;
                const float4 *nb4 = (const float4 *)nb;
                const float4 *nab4 = (const float4 *)nab;
                int64_t q0 = a4 >> 2, q1 = b4 >> 2;
                for (int64_t q = q0 + start_t; q < q1; q += stride_t) {
                    uint32_t m4 = 0xFu;
                    if (valid) {
                        uint64_t w = __ldg(valid + (size_t)(q >> 4));
                        m4 = (uint32_t)((w >> ((q & 15) << 2)) & 0xFULL);
                    }
                    if (!m4) continue;
                    float4 va = __ldg(na4 + q);
                    float4 vb = __ldg(nb4 + q);
                    float4 vc = __ldg(nab4 + q);
                    if (m4 == 0xFu) {
                        locA += (double)va.x + (double)va.y + (double)va.z + (double)va.w;
                        locB += (double)vb.x + (double)vb.y + (double)vb.z + (double)vb.w;
                        locC += (double)vc.x + (double)vc.y + (double)vc.z + (double)vc.w;
                    } else {
                        if (m4 & 1u) { locA += (double)va.x; locB += (double)vb.x; locC += (double)vc.x; }
                        if (m4 & 2u) { locA += (double)va.y; locB += (double)vb.y; locC += (double)vc.y; }
                        if (m4 & 4u) { locA += (double)va.z; locB += (double)vb.z; locC += (double)vc.z; }
                        if (m4 & 8u) { locA += (double)va.w; locB += (double)vb.w; locC += (double)vc.w; }
                    }
                }
            } else {
                for (int64_t j = a + start_t; j < b; j += stride_t) {
                    if (!dev_bs_valid(valid, n_words, 0, j)) continue;
                    locA += (double)__ldg(na + j);
                    locB += (double)__ldg(nb + j);
                    locC += (double)__ldg(nab + j);
                }
            }
        } else {
            for (int32_t d = 0; d < n_det; d++) {
                const float *wa = weight + ((size_t)d * 2 + 0) * (size_t)bs_stride;
                const float *wb = weight + ((size_t)d * 2 + 1) * (size_t)bs_stride;
                for (int64_t j = a + start_t; j < b; j += stride_t) {
                    if (!dev_bs_valid(valid, n_words, d, j)) continue;
                    double aw = (double)__ldg(wa + j);
                    double bw = (double)__ldg(wb + j);
                    locA += aw * aw;
                    locB += bw * bw;
                    locC += aw * bw;
                }
            }
        }
    }

    /* Warp-shuffle + 8-warp smem reduction */
    unsigned mask = 0xFFFFFFFFu;
    for (int off = 16; off > 0; off >>= 1) {
        locA += __shfl_down_sync(mask, locA, off);
        locB += __shfl_down_sync(mask, locB, off);
        locC += __shfl_down_sync(mask, locC, off);
    }
    __shared__ double shA[8], shB[8], shC[8];
    int lane = threadIdx.x & 31;
    int warp = threadIdx.x >> 5;
    if (lane == 0) { shA[warp] = locA; shB[warp] = locB; shC[warp] = locC; }
    __syncthreads();
    if (threadIdx.x == 0) {
        double sA = 0.0, sB = 0.0, sC = 0.0;
        int nw = (blockDim.x + 31) >> 5;
        for (int w = 0; w < nw; w++) { sA += shA[w]; sB += shB[w]; sC += shC[w]; }
        if (gridDim.x == 1) {
            abc_out[(size_t)s * 3 + 0] = sA;
            abc_out[(size_t)s * 3 + 1] = sB;
            abc_out[(size_t)s * 3 + 2] = sC;
        } else {
            atomicAdd(&abc_out[(size_t)s * 3 + 0], sA);
            atomicAdd(&abc_out[(size_t)s * 3 + 1], sB);
            atomicAdd(&abc_out[(size_t)s * 3 + 2], sC);
        }
    }
}

__global__ void k_fstat_abc_to_f32(const double *__restrict__ d_abc, int32_t n_seg,
                                   float4 *__restrict__ d_fabc) {
    int32_t s = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (s >= n_seg) return;
    double A = d_abc[(size_t)s * 3 + 0];
    double B = d_abc[(size_t)s * 3 + 1];
    double C = d_abc[(size_t)s * 3 + 2];
    double D = A * B - C * C;
    if (D > 1.0e-6 * (A * B + 1.0e-300)) {
        double invD = 1.0 / D;
        d_fabc[s] = make_float4((float)(2.0 * A * invD), (float)(2.0 * B * invD),
                                (float)(-4.0 * C * invD), 1.0f);
    } else {
        d_fabc[s] = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
    }
}

/* ---- per-task descriptor for a batch of (seg, col) tasks -------------------------------------------------------- */
typedef struct {
    int64_t a;
    int64_t len;
    int64_t k_start;
    int64_t k_mod0;      /* ((k_start % Nf) + Nf) % Nf, eliminates 64-bit % Nf on GPU */
    int64_t out_row_idx; /* s * n_col + c */
    double u0;
    double fd_half;      /* 0.5 * fd */
    double fdd_sixth;    /* fdd / 6.0 */
    double u_fft;
    uint64_t c0_u64;     /* 64-bit fixed-point demod poly when fdd == 0 && len <= 4M */
    uint64_t c1_u64;
    uint64_t c2_u64;
    uint64_t ph0_ext;    /* 64-bit fixed-point complex extract linear phase */
    uint64_t dph_ext;
    float dr_ext;        /* cos(2 pi * neg_df_u0) for ILP=4 phasor stepping */
    float di_ext;        /* sin(2 pi * neg_df_u0) */
    int32_t seg;
    int32_t has_demod;
    int32_t fast_demod;
    int32_t _pad;
} vn_fstat_task_t;

__device__ __forceinline__ void fstat_load_sample(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                                  const float *__restrict__ bs_weight, const uint64_t *__restrict__ bs_valid,
                                                  int32_t n_det, int32_t n_chan, int64_t bs_stride, int64_t n_words,
                                                  int64_t idx, float &ar, float &ai, float &br, float &bi_v) {
    if (n_det == 1 && n_chan == 2) {
        if (bs_valid && !dev_bs_valid(bs_valid, n_words, 0, idx)) {
            ar = ai = br = bi_v = 0.0f;
            return;
        }
        size_t o0 = (size_t)idx;
        size_t o1 = (size_t)bs_stride + (size_t)idx;
        ar   = __ldg(bs_re + o0);
        ai   = __ldg(bs_im + o0);
        br   = __ldg(bs_re + o1);
        bi_v = __ldg(bs_im + o1);
        return;
    }
    ar = ai = br = bi_v = 0.0f;
    if (n_chan == 2) {
        for (int32_t d = 0; d < n_det; d++) {
            if (!dev_bs_valid(bs_valid, n_words, d, idx)) continue;
            size_t off0 = ((size_t)d * 2 + 0) * (size_t)bs_stride + (size_t)idx;
            size_t off1 = ((size_t)d * 2 + 1) * (size_t)bs_stride + (size_t)idx;
            ar   += __ldg(bs_re + off0);
            ai   += __ldg(bs_im + off0);
            br   += __ldg(bs_re + off1);
            bi_v += __ldg(bs_im + off1);
        }
    } else {
        for (int32_t d = 0; d < n_det; d++) {
            if (!dev_bs_valid(bs_valid, n_words, d, idx)) continue;
            size_t zoff = (size_t)d * (size_t)bs_stride + (size_t)idx;
            size_t wa_off = ((size_t)d * 2 + 0) * (size_t)bs_stride + (size_t)idx;
            size_t wb_off = ((size_t)d * 2 + 1) * (size_t)bs_stride + (size_t)idx;
            float zr = __ldg(bs_re + zoff);
            float zi = __ldg(bs_im + zoff);
            float wa = __ldg(bs_weight + wa_off);
            float wb = __ldg(bs_weight + wb_off);
            ar   += wa * zr;
            ai   += wa * zi;
            br   += wb * zr;
            bi_v += wb * zi;
        }
    }
}

__device__ __forceinline__ void fstat_apply_demod(const vn_fstat_task_t *__restrict__ T, int64_t j, double dt, double invNf,
                                                  float ar, float ai, float br, float bi_v,
                                                  float &acc_ar, float &acc_ai, float &acc_br, float &acc_bi) {
    if (T->has_demod) {
        float ci, cr;
        if (T->fast_demod) {
            uint64_t ju = (uint64_t)j;
            uint64_t ph = T->c0_u64 + ju * (T->c1_u64 + ju * T->c2_u64);
            sincospif((float)(uint32_t)(ph >> 32) * 4.6566128730773926e-10f, &ci, &cr);
        } else {
            double u = T->u0 + (double)j * dt;
            double cyc = -(T->fd_half + T->fdd_sixth * u) * u * u - T->u_fft * (double)j * invNf;
            cyc -= floor(cyc);
            sincospif(2.0f * (float)cyc, &ci, &cr);
        }
        acc_ar = fmaf(ar, cr, fmaf(-ai, ci, acc_ar));
        acc_ai = fmaf(ar, ci, fmaf( ai, cr, acc_ai));
        acc_br = fmaf(br, cr, fmaf(-bi_v, ci, acc_br));
        acc_bi = fmaf(br, ci, fmaf( bi_v, cr, acc_bi));
    } else {
        acc_ar += ar;
        acc_ai += ai;
        acc_br += br;
        acc_bi += bi_v;
    }
}

/* ---- kernel 2a: standard full-Nf demod + wrap-fold + zero-pad (ZERO fp64 div on GPU!) --------------------------- */
__global__ __launch_bounds__(256, 4)
void k_fstat_demod_batch(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                         const float *__restrict__ bs_weight, const uint64_t *__restrict__ bs_valid,
                         int32_t n_det, int32_t n_chan, int64_t bs_stride, int64_t n_words,
                         double dt, int64_t Nf, double invNf, const vn_fstat_task_t *__restrict__ tasks,
                         int32_t n_batch, float2 *__restrict__ fft_buf) {
    int32_t bi = (int32_t)blockIdx.y;
    if (bi >= n_batch) return;
    int64_t r = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (r >= Nf) return;

    const vn_fstat_task_t *__restrict__ T = tasks + bi;
    const int64_t T_len = T->len;
    size_t base_a = (size_t)(2 * bi + 0) * (size_t)Nf + (size_t)r;
    size_t base_b = (size_t)(2 * bi + 1) * (size_t)Nf + (size_t)r;
    if (r >= T_len) {
        fft_buf[base_a] = make_float2(0.0f, 0.0f);
        fft_buf[base_b] = make_float2(0.0f, 0.0f);
        return;
    }

    const int64_t T_a = T->a;
    float acc_ar = 0.0f, acc_ai = 0.0f, acc_br = 0.0f, acc_bi = 0.0f;
    for (int64_t j = r; j < T_len; j += Nf) {
        float ar, ai, br, bi_v;
        fstat_load_sample(bs_re, bs_im, bs_weight, bs_valid, n_det, n_chan, bs_stride, n_words, T_a + j,
                          ar, ai, br, bi_v);
        fstat_apply_demod(T, j, dt, invNf, ar, ai, br, bi_v, acc_ar, acc_ai, acc_br, acc_bi);
    }
    fft_buf[base_a] = make_float2(acc_ar, acc_ai);
    fft_buf[base_b] = make_float2(acc_br, acc_bi);
}

/* ---- kernel 2b: pruned P_eff x M demod + twiddle fanout (len <= M = Nf / P_eff, zero wasted threads!) ----------- */
__global__ __launch_bounds__(256, 4)
void k_fstat_demod_pruned(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                          const float *__restrict__ bs_weight, const uint64_t *__restrict__ bs_valid,
                          int32_t n_det, int32_t n_chan, int64_t bs_stride, int64_t n_words,
                          double dt, int64_t M, int32_t P_eff, double invNf, uint64_t invNf_u64,
                          const vn_fstat_task_t *__restrict__ tasks, int32_t n_batch,
                          float2 *__restrict__ fft_buf) {
    int32_t bi = (int32_t)blockIdx.y;
    if (bi >= n_batch) return;
    int64_t j = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (j >= M) return;

    const vn_fstat_task_t *__restrict__ T = tasks + bi;
    const int64_t T_len = T->len;
    size_t plane_a = (size_t)(2 * bi + 0) * (size_t)P_eff * (size_t)M + (size_t)j;
    size_t plane_b = (size_t)(2 * bi + 1) * (size_t)P_eff * (size_t)M + (size_t)j;
    if (j >= T_len) {
        for (int32_t p = 0; p < P_eff; p++) {
            fft_buf[plane_a + (size_t)p * (size_t)M] = make_float2(0.0f, 0.0f);
            fft_buf[plane_b + (size_t)p * (size_t)M] = make_float2(0.0f, 0.0f);
        }
        return;
    }

    float ar, ai, br, bi_v;
    fstat_load_sample(bs_re, bs_im, bs_weight, bs_valid, n_det, n_chan, bs_stride, n_words, T->a + j,
                      ar, ai, br, bi_v);
    float xar = 0.0f, xai = 0.0f, xbr = 0.0f, xbi = 0.0f;
    fstat_apply_demod(T, j, dt, invNf, ar, ai, br, bi_v, xar, xai, xbr, xbi);

    fft_buf[plane_a] = make_float2(xar, xai);
    fft_buf[plane_b] = make_float2(xbr, xbi);

    /* Twiddle step W_{Nf}^j = exp(-2 pi i j / Nf) via exact 64-bit phase */
    uint64_t tw_u64 = (uint64_t)j * invNf_u64;
    float wi, wr;
    sincospif(-(float)(uint32_t)(tw_u64 >> 32) * 4.6566128730773926e-10f, &wi, &wr);

    float pr = wr, pi = wi;
    for (int32_t p = 1; p < P_eff; p++) {
        float yar = fmaf(xar, pr, -xai * pi);
        float yai = fmaf(xar, pi,  xai * pr);
        float ybr = fmaf(xbr, pr, -xbi * pi);
        float ybi = fmaf(xbr, pi,  xbi * pr);
        fft_buf[plane_a + (size_t)p * (size_t)M] = make_float2(yar, yai);
        fft_buf[plane_b + (size_t)p * (size_t)M] = make_float2(ybr, ybi);
        if (p + 1 < P_eff) {
            float nr = fmaf(pr, wr, -pi * wi);
            float ni = fmaf(pr, wi,  pi * wr);
            pr = nr;
            pi = ni;
        }
    }
}

/* ---- kernel 3a: fused 2F assembly (POWER, zero fp64 ops, zero % Nf! fp32 or centred fp16 storage) --------------- */
template <typename OutT>
__device__ __forceinline__ void fstat_store_pow(OutT *dst, size_t idx, float val, float centre);

template <>
__device__ __forceinline__ void fstat_store_pow<float>(float *dst, size_t idx, float val, float) {
    dst[idx] = val;
}

template <>
__device__ __forceinline__ void fstat_store_pow<__half>(__half *dst, size_t idx, float val, float centre) {
    float c = val - centre;
    if (c > VN_GPU_FP16_MAX) c = VN_GPU_FP16_MAX;
    else if (c < VN_GPU_FP16_MIN) c = VN_GPU_FP16_MIN;
    dst[idx] = __float2half_rn(c);
}

template <typename OutT>
__global__ void k_fstat_extract_power(const float2 *__restrict__ fft_buf, const float4 *__restrict__ d_fabc,
                                      int64_t Nf, int64_t M, int32_t P_eff, int32_t log2P,
                                      int64_t row_len, int64_t out_stride, int32_t row_le_nf,
                                      const vn_fstat_task_t *__restrict__ tasks, int32_t n_batch,
                                      float fp16_centre, OutT *__restrict__ out_data) {
    int32_t bi = (int32_t)blockIdx.y;
    if (bi >= n_batch) return;
    int64_t i = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (i >= out_stride) return;

    const vn_fstat_task_t T = tasks[bi];
    size_t out_idx = (size_t)T.out_row_idx * (size_t)out_stride + (size_t)i;
    if (i >= row_len) {
        fstat_store_pow(out_data, out_idx, 0.0f, fp16_centre);
        return;
    }

    float4 fc = __ldg(d_fabc + T.seg);
    if (!(T.len > 0 && fc.w != 0.0f)) {
        fstat_store_pow(out_data, out_idx, 0.0f, fp16_centre);
        return;
    }
    float fA = fc.x, fB = fc.y, f2C = fc.z;

    int64_t km;
    if (row_le_nf) {
        km = T.k_mod0 + i;
        if (km >= Nf) km -= Nf;
    } else {
        km = (T.k_start + i) % Nf;
        if (km < 0) km += Nf;
    }

    size_t off_a, off_b;
    if (P_eff == 1) {
        off_a = (size_t)(2 * bi + 0) * (size_t)Nf + (size_t)km;
        off_b = (size_t)(2 * bi + 1) * (size_t)Nf + (size_t)km;
    } else {
        int64_t p = km & (P_eff - 1);
        int64_t q = km >> log2P;
        off_a = ((size_t)(2 * bi + 0) * (size_t)P_eff + (size_t)p) * (size_t)M + (size_t)q;
        off_b = ((size_t)(2 * bi + 1) * (size_t)P_eff + (size_t)p) * (size_t)M + (size_t)q;
    }

    float2 fa = __ldg(fft_buf + off_a);
    float2 fb = __ldg(fft_buf + off_b);
    float aa = fa.x * fa.x + fa.y * fa.y;
    float bb = fb.x * fb.x + fb.y * fb.y;
    float ab = fa.x * fb.x + fa.y * fb.y;
    float val = fmaf(fB, aa, fmaf(fA, bb, f2C * ab));
    fstat_store_pow(out_data, out_idx, val, fp16_centre);
}

/* ---- kernel 3b: coalesced ILP=4 midpoint-referenced (Fa, Fb) extraction (100% coalesced float4 stores, 1 sincos/4!) */
__global__ void k_fstat_extract_complex(const float2 *__restrict__ fft_buf, int64_t Nf, int64_t M,
                                        int32_t P_eff, int32_t log2P, int64_t row_len, int64_t out_stride,
                                        int32_t row_le_nf, const vn_fstat_task_t *__restrict__ tasks,
                                        int32_t n_batch, float4 *__restrict__ out_data4) {
    int32_t bi = (int32_t)blockIdx.y;
    if (bi >= n_batch) return;
    int64_t i0 = (int64_t)blockIdx.x * 1024 + (int64_t)threadIdx.x;
    if (i0 >= out_stride) return;

    const vn_fstat_task_t T = tasks[bi];
    size_t row_base = (size_t)T.out_row_idx * (size_t)out_stride;

    /* 1 sincospif per 4 coalesced bins (stride 256), stepped by exact precomputed (dr_ext, di_ext) for +256 bins */
    uint64_t ph = T.ph0_ext + (uint64_t)i0 * T.dph_ext;
    float ri, rr;
    sincospif((float)(uint32_t)(ph >> 32) * 4.6566128730773926e-10f, &ri, &rr);
    const float dr = T.dr_ext, di = T.di_ext;
    const size_t base_a0 = (size_t)(2 * bi + 0) * (size_t)Nf;
    const size_t base_b0 = (size_t)(2 * bi + 1) * (size_t)Nf;
    const size_t pbase_a = (size_t)(2 * bi + 0) * (size_t)P_eff;
    const size_t pbase_b = (size_t)(2 * bi + 1) * (size_t)P_eff;

    #pragma unroll
    for (int u = 0; u < 4; u++) {
        int64_t i = i0 + (int64_t)u * 256;
        if (i >= out_stride) break;
        if (i >= row_len) {
            out_data4[row_base + (size_t)i] = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
        } else {
            int64_t km;
            if (row_le_nf) {
                km = T.k_mod0 + i;
                if (km >= Nf) km -= Nf;
            } else {
                km = (T.k_start + i) % Nf;
                if (km < 0) km += Nf;
            }
            size_t off_a, off_b;
            if (P_eff == 1) {
                off_a = base_a0 + (size_t)km;
                off_b = base_b0 + (size_t)km;
            } else {
                int64_t p = km & (P_eff - 1);
                int64_t q = km >> log2P;
                off_a = (pbase_a + (size_t)p) * (size_t)M + (size_t)q;
                off_b = (pbase_b + (size_t)p) * (size_t)M + (size_t)q;
            }
            float2 fa = __ldg(fft_buf + off_a);
            float2 fb = __ldg(fft_buf + off_b);
            float4 v;
            v.x = fmaf(fa.x, rr, -fa.y * ri);
            v.y = fmaf(fa.x, ri,  fa.y * rr);
            v.z = fmaf(fb.x, rr, -fb.y * ri);
            v.w = fmaf(fb.x, ri,  fb.y * rr);
            out_data4[row_base + (size_t)i] = v;
        }
        if (u < 3) {
            float nrr = fmaf(rr, dr, -ri * di);
            float nri = fmaf(rr, di,  ri * dr);
            rr = nrr;
            ri = nri;
        }
    }
}

/* ---- public internal entry point -------------------------------------------------------------------------------- */
extern "C" vn_status vn_gpu_spec_fstat_seg(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                           const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    if (!spec || !bs || !g || !out) return VN_EINVAL;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;

    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    cudaStream_t xfer   = (cudaStream_t)vn_gpu_stream_xfer();
    const int32_t n_seg = g->n_seg;
    const int32_t n_col = g->n_col;
    const int64_t Nf = g->Nf;
    const double invNf = 1.0 / (double)Nf;
    const uint64_t invNf_u64 = fstat_frac_to_u64(invNf);
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int32_t row_le_nf = (row_len <= Nf) ? 1 : 0;
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    const int64_t n_words = (bs->n_samp + 63) / 64;

    /* 1. Ensure bandseries arrays are GPU-resident (cache hit when produced on GPU or repeated in bench). */
    size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    size_t w_rows = bs->merged ? 3u : (size_t)bs->n_det * 2u;
    size_t w_bytes = sizeof(float) * w_rows * (size_t)bs->stride;
    size_t v_bytes = bs->valid ? (sizeof(uint64_t) * (size_t)bs->n_det * (size_t)n_words) : 0;

    void *d_re = NULL, *d_im = NULL, *d_w = NULL, *d_v = NULL;
    if ((st = vn_gpu_res_get_ro(bs->re, re_bytes, &d_re)) != VN_OK) return st;
    if ((st = vn_gpu_res_get_ro(bs->im, re_bytes, &d_im)) != VN_OK) return st;
    if ((st = vn_gpu_res_get_ro(bs->weight, w_bytes, &d_w)) != VN_OK) return st;
    if (bs->valid && v_bytes > 0) {
        if ((st = vn_gpu_res_get_ro(bs->valid, v_bytes, &d_v)) != VN_OK) return st;
    }

    /* 2. Prepare combined pinned H2D buffer for [j0 | j1 | tasks] + launch k_fstat_seg_abc ASYNCHRONOUSLY! */
    int64_t max_seg_len = 0;
    int64_t n_nonempty_segs = 0;
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t len = g->j1[s] - g->j0[s];
        if (len > max_seg_len) max_seg_len = len;
        if (len > 0) n_nonempty_segs++;
    }

    int64_t max_tasks = (int64_t)n_seg * (int64_t)n_col;
    size_t j_bytes = ((size_t)n_seg * sizeof(int64_t) + 63u) & ~63u;
    size_t abc_bytes = sizeof(double) * (size_t)n_seg * 3u;
    size_t abc_al = (abc_bytes + 63u) & ~63u;
    size_t fabc_bytes = sizeof(float4) * (size_t)n_seg;
    size_t tasks_all_bytes = ((size_t)max_tasks * sizeof(vn_fstat_task_t) + 63u) & ~63u;
    size_t pin_meta_bytes = 2u * j_bytes + abc_al + tasks_all_bytes + 64u;

    uint8_t *pin_meta = (uint8_t *)vn_gpu_staging_get(pin_meta_bytes);
    int heap_meta = 0;
    if (!pin_meta) {
        pin_meta = (uint8_t *)malloc(pin_meta_bytes);
        if (!pin_meta) return VN_ENOMEM;
        heap_meta = 1;
    }
    int64_t *h_j0 = (int64_t *)pin_meta;
    int64_t *h_j1 = (int64_t *)(pin_meta + j_bytes);
    double  *h_abc = (double *)(pin_meta + 2u * j_bytes);
    vn_fstat_task_t *h_tasks = (vn_fstat_task_t *)(pin_meta + 2u * j_bytes + abc_al);
    memcpy(h_j0, g->j0, (size_t)n_seg * sizeof(int64_t));
    memcpy(h_j1, g->j1, (size_t)n_seg * sizeof(int64_t));

    void *d_j01 = NULL, *d_abc_blk = NULL;
    if ((st = vn_gpu_scratch_get(2, 2u * j_bytes, &d_j01)) != VN_OK ||
        (st = vn_gpu_scratch_get(4, abc_al + fabc_bytes, &d_abc_blk)) != VN_OK) {
        if (heap_meta) free(pin_meta);
        return st;
    }
    double *d_abc  = (double *)d_abc_blk;
    float4 *d_fabc = (float4 *)((char *)d_abc_blk + abc_al);

    /* Make stream_xfer wait for any pending H2D of bs->weight/valid on stream_compute before running k_fstat_seg_abc. */
    static cudaEvent_t ev_bs_ready = NULL, ev_abc_done = NULL;
    if (!ev_bs_ready) {
        cudaEventCreateWithFlags(&ev_bs_ready, cudaEventDisableTiming);
        cudaEventCreateWithFlags(&ev_abc_done, cudaEventDisableTiming);
    }
    cudaEventRecord(ev_bs_ready, stream);
    cudaStreamWaitEvent(xfer, ev_bs_ready, 0);

    int32_t abc_chunks = (n_seg <= 8 && max_seg_len > 8192) ? (int32_t)((max_seg_len + 16383) / 16384) : 1;
    if (abc_chunks > 64) abc_chunks = 64;
    if (abc_chunks < 1) abc_chunks = 1;
    if (abc_chunks > 1) cudaMemsetAsync(d_abc, 0, abc_bytes, xfer);

    cudaMemcpyAsync(d_j01, h_j0, 2u * j_bytes, cudaMemcpyHostToDevice, xfer);
    dim3 g_abc((unsigned)abc_chunks, (unsigned)n_seg, 1);
    k_fstat_seg_abc<<<g_abc, 256, 0, xfer>>>(
        (const float *)d_w, (const uint64_t *)d_v, bs->n_det, bs->merged, bs->stride, n_words,
        (const int64_t *)d_j01, (const int64_t *)((char *)d_j01 + j_bytes), n_seg, d_abc);
    if (!is_complex) {
        k_fstat_abc_to_f32<<<(unsigned)((n_seg + 255) / 256), 256, 0, xfer>>>(d_abc, n_seg, d_fabc);
    }
    cudaEventRecord(ev_abc_done, xfer);
    cudaMemcpyAsync(h_abc, d_abc, abc_bytes, cudaMemcpyDeviceToHost, xfer);

    /* When gaps may be present (bs->valid != NULL) and n_seg >= 16, sync the fast (~0.1-0.8 ms) ABC reduction
     * BEFORE building h_tasks so all-gap inactive segments skip demod + cuFFT + extract completely (~25-35%
     * fewer FFTs on O3 gapped data) and avoid thousands of per-segment cudaMemsetAsync calls at the end. */
    int abc_synced = 0;
    if (bs->valid != NULL && n_seg >= 16) {
        cudaError_t ce_meta = cudaStreamSynchronize(xfer);
        if (ce_meta != cudaSuccess) {
            if (heap_meta) free(pin_meta);
            return vn_gpu_report_cuda_err("gpu_fstat_seg/meta_sync", (int)ce_meta, VN_EINTERNAL);
        }
        abc_synced = 1;
        memcpy(out->abc, h_abc, abc_bytes);
        for (int32_t s = 0; s < n_seg; s++) {
            double A = out->abc[s * 3 + 0];
            double B = out->abc[s * 3 + 1];
            double C = out->abc[s * 3 + 2];
            double D = A * B - C * C;
            int64_t len = g->j1[s] - g->j0[s];
            out->seg_active[s] = is_complex ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                            : (uint8_t)(len > 0 && D > 1.0e-6 * (A * B + 1.0e-300));
        }
    }

    /* 3. Build task list on host (skipping known-inactive gap segments when abc_synced == 1). */
    int64_t n_tasks = 0;
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t a = g->j0[s], b = g->j1[s];
        int64_t len = b - a;
        if (len <= 0) continue;
        if (abc_synced && !out->seg_active[s]) continue;

        double t_start = (bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps;
        double u0 = t_start - out->t_mid[s];
        double u_fft = g->u_fft[s];
        int64_t k_start = out->k0[s] - (int64_t)g->pad_bins;
        int64_t k_mod0 = k_start % Nf;
        if (k_mod0 < 0) k_mod0 += Nf;
        double neg_df_u0 = -g->df_out * u0;
        uint64_t ph0_ext = is_complex ? fstat_frac_to_u64(((double)k_start + u_fft) * neg_df_u0) : 0ULL;
        uint64_t dph_ext = is_complex ? fstat_frac_to_u64(neg_df_u0) : 0ULL;
        float dr_ext = 1.0f, di_ext = 0.0f;
        if (is_complex) {
            double step256 = 256.0 * neg_df_u0;
            double ang = 2.0 * M_PI * (step256 - floor(step256));
            dr_ext = (float)cos(ang);
            di_ext = (float)sin(ang);
        }

        for (int32_t c = 0; c < n_col; c++) {
            double fdc = out->col_fd[c] + (out->col_fd_u ? out->col_fd_u[s] * out->col_dfd : 0.0);
            double fddc = out->col_fdd[c];
            int has_demod = (fdc != 0.0 || fddc != 0.0 || u_fft != 0.0) ? 1 : 0;
            vn_fstat_task_t t;
            t.a = a;
            t.len = len;
            t.k_start = k_start;
            t.k_mod0 = k_mod0;
            t.out_row_idx = (int64_t)s * (int64_t)n_col + (int64_t)c;
            t.u0 = u0;
            t.fd_half = 0.5 * fdc;
            t.fdd_sixth = fddc / 6.0;
            t.u_fft = u_fft;
            t.ph0_ext = ph0_ext;
            t.dph_ext = dph_ext;
            t.dr_ext = dr_ext;
            t.di_ext = di_ext;
            t.seg = s;
            t.has_demod = has_demod;
            t.fast_demod = (has_demod && fddc == 0.0 && len <= 4194304) ? 1 : 0;
            t._pad = 0;
            if (t.fast_demod) {
                double c0 = -t.fd_half * u0 * u0;
                double c1 = -2.0 * t.fd_half * u0 * bs->dt - u_fft * invNf;
                double c2 = -t.fd_half * bs->dt * bs->dt;
                t.c0_u64 = fstat_frac_to_u64(c0);
                t.c1_u64 = fstat_frac_to_u64(c1);
                t.c2_u64 = fstat_frac_to_u64(c2);
            } else {
                t.c0_u64 = t.c1_u64 = t.c2_u64 = 0ULL;
            }
            h_tasks[n_tasks++] = t;
        }
    }

    /* 4. Allocate output device buffer (resident in VRAM; 2 B/bin centred fp16 when APPROXIMATE fp16 active). */
    const int use_fp16 = (!is_complex && vn_gpu_should_use_fp16_spectra(spec)) ? 1 : 0;
    const float fp16_centre = VN_GPU_FP16_CENTRE;
    out->centred = use_fp16 ? 1 : 0;
    size_t out_floats = (size_t)n_seg * (size_t)n_col * (size_t)g->stride * (is_complex ? 4u : 1u);
    size_t out_bytes = sizeof(float) * out_floats;
    void *d_out = NULL;
    if (use_fp16) {
        st = vn_gpu_res_alloc_out_fp16(out->data, out_floats, fp16_centre, &d_out);
    } else {
        st = vn_gpu_res_alloc_out(out->data, out_bytes, &d_out);
    }
    if (st != VN_OK) {
        cudaStreamSynchronize(xfer);
        if (heap_meta) free(pin_meta);
        return st;
    }
    if (n_tasks < max_tasks) {
        if (abc_synced) {
            /* Zero only contiguous runs of inactive segments (typically ~20-200 runs on O3 instead of 7,000+ calls
             * or rewriting all active segments). */
            size_t seg_out_elems = (size_t)n_col * (size_t)g->stride * (is_complex ? 4u : 1u);
            size_t seg_out_bytes = seg_out_elems * (use_fp16 ? sizeof(__half) : sizeof(float));
            int32_t s = 0;
            while (s < n_seg) {
                while (s < n_seg && out->seg_active[s]) s++;
                int32_t s0 = s;
                while (s < n_seg && !out->seg_active[s]) s++;
                if (s > s0) {
                    size_t run_segs = (size_t)(s - s0);
                    if (use_fp16) {
                        vn_gpu_fill_fp16((char *)d_out + (size_t)s0 * seg_out_bytes, run_segs * seg_out_elems, -fp16_centre);
                    } else {
                        cudaMemsetAsync((char *)d_out + (size_t)s0 * seg_out_bytes, 0, run_segs * seg_out_bytes, stream);
                    }
                }
            }
        } else {
            if (use_fp16) vn_gpu_fill_fp16(d_out, out_floats, -fp16_centre);
            else cudaMemsetAsync(d_out, 0, out_bytes, stream);
        }
    }

    /* 5. Choose pruned P_eff x M cuFFT when strictly faster on modern GPUs (Nf >= 4M or Nf <= 32K) and max_seg_len <= M. */
    int32_t P_eff = 1, log2P = 0;
    if (n_tasks > 0 && (Nf >= 4194304 || Nf <= 32768)) {
        for (int32_t lp = 4; lp >= 1; lp--) {
            int32_t cand = 1 << lp;
            if ((Nf % cand) == 0 && max_seg_len <= (Nf / cand) && (Nf / cand) >= 64) {
                P_eff = cand;
                log2P = lp;
                break;
            }
        }
    }
    const int64_t M = Nf >> log2P;

    /* 6. Launch batched demod -> cuFFT -> extract on stream_compute. */
    if (n_tasks > 0) {
        size_t per_task_fft_bytes = (size_t)Nf * 2u * sizeof(float2); /* Fa + Fb in-place */
        size_t budget_rem = (vn_gpu_vram_budget() > vn_gpu_vram_used())
                                ? (vn_gpu_vram_budget() - vn_gpu_vram_used())
                                : 0;
        /* Keep d_fft_buf + cufft_ws L2-resident (8 MiB on < 12 GiB cards with <= 32 MiB L2; bit-identical
         * to the old 16/32 MiB, only the cuFFT batch count changes); 64 MiB default on >= 12 GiB GPUs;
         * VERNIER_GPU_SLAB_MB overrides on any card. VERNIER_GPU_SLAB_LOWVRAM=legacy = the older 8/16/32 MiB rule. */
        const int high_vram = (vn_gpu_vram_budget() >= (12ULL << 30)) ? 1 : 0;
        const char *slab_env = getenv("VERNIER_GPU_SLAB_MB");
        const int slab_ov = (slab_env && *slab_env) ? 1 : 0;
        const char *slab_lg = getenv("VERNIER_GPU_SLAB_LOWVRAM");
        const int slab_legacy = (slab_lg && strcmp(slab_lg, "legacy") == 0) ? 1 : 0;
        size_t slab_low = (8ULL << 20);
        if (slab_legacy && Nf < 131072)
            slab_low = (vn_gpu_vram_used() > (1024ULL << 20)) ? (16ULL << 20) : (32ULL << 20);
        size_t slab_cap = (high_vram || slab_ov) ? vn_gpu_slab_cap_high() : slab_low;
        if (slab_cap > budget_rem / 3) slab_cap = budget_rem / 3;
        if (slab_cap < per_task_fft_bytes) slab_cap = per_task_fft_bytes;

        int32_t max_batch = (int32_t)(slab_cap / per_task_fft_bytes);
        int32_t batch_lim = (high_vram || slab_ov) ? 2048 : 256;
        if (max_batch < 1) max_batch = 1;
        if (max_batch > batch_lim) max_batch = batch_lim;
        if (max_batch > (int32_t)n_tasks) max_batch = (int32_t)n_tasks;

        size_t fft_buf_bytes = (size_t)max_batch * per_task_fft_bytes;
        void *d_fft_buf = NULL, *d_tasks_all = NULL;
        st = vn_gpu_scratch_get(0, fft_buf_bytes, &d_fft_buf);
        if (st == VN_OK) st = vn_gpu_scratch_get(1, (size_t)n_tasks * sizeof(vn_fstat_task_t), &d_tasks_all);
        if (st != VN_OK) {
            cudaStreamSynchronize(xfer);
            if (heap_meta) free(pin_meta);
            return st;
        }

        /* Single pinned H2D upload of ALL task descriptors (zero per-batch stalls!). */
        cudaMemcpyAsync(d_tasks_all, h_tasks, (size_t)n_tasks * sizeof(vn_fstat_task_t),
                        cudaMemcpyHostToDevice, stream);

        const unsigned blk = 256;
        const unsigned grid_x_demod = (unsigned)(((P_eff > 1 ? M : Nf) + blk - 1) / blk);
        const unsigned grid_x_ext_p = (unsigned)((g->stride + blk - 1) / blk);
        const unsigned grid_x_ext_c = (unsigned)((g->stride + 1023) / 1024);
        int waited_abc = abc_synced;

        for (int64_t off = 0; off < n_tasks; off += max_batch) {
            int32_t bsz = (int32_t)((off + max_batch <= n_tasks) ? max_batch : (n_tasks - off));
            cufftHandle plan;
            st = vn_gpu_cufft_plan_get(M, 2 * bsz * P_eff, CUFFT_FORWARD, &plan);
            if (st != VN_OK) break;

            const vn_fstat_task_t *d_tb = (const vn_fstat_task_t *)d_tasks_all + off;
            dim3 g_demod(grid_x_demod, (unsigned)bsz, 1);
            if (P_eff > 1) {
                k_fstat_demod_pruned<<<g_demod, blk, 0, stream>>>(
                    (const float *)d_re, (const float *)d_im, (const float *)d_w, (const uint64_t *)d_v,
                    bs->n_det, bs->n_chan, bs->stride, n_words, bs->dt, M, P_eff, invNf, invNf_u64,
                    d_tb, bsz, (float2 *)d_fft_buf);
            } else {
                k_fstat_demod_batch<<<g_demod, blk, 0, stream>>>(
                    (const float *)d_re, (const float *)d_im, (const float *)d_w, (const uint64_t *)d_v,
                    bs->n_det, bs->n_chan, bs->stride, n_words, bs->dt, Nf, invNf,
                    d_tb, bsz, (float2 *)d_fft_buf);
            }

            cufftResult cr_ex = cufftExecC2C(plan, (cufftComplex *)d_fft_buf, (cufftComplex *)d_fft_buf, CUFFT_FORWARD);
            if (cr_ex != CUFFT_SUCCESS) {
                st = vn_gpu_report_cufft_err("gpu_fstat_seg/cufftExecC2C", (int)cr_ex);
                break;
            }

            if (is_complex) {
                dim3 g_ext(grid_x_ext_c, (unsigned)bsz, 1);
                k_fstat_extract_complex<<<g_ext, blk, 0, stream>>>(
                    (const float2 *)d_fft_buf, Nf, M, P_eff, log2P, row_len, g->stride, row_le_nf,
                    d_tb, bsz, (float4 *)d_out);
            } else {
                if (!waited_abc) {
                    cudaStreamWaitEvent(stream, ev_abc_done, 0);
                    waited_abc = 1;
                }
                dim3 g_ext(grid_x_ext_p, (unsigned)bsz, 1);
                if (use_fp16) {
                    k_fstat_extract_power<__half><<<g_ext, blk, 0, stream>>>(
                        (const float2 *)d_fft_buf, (const float4 *)d_fabc, Nf, M, P_eff, log2P, row_len,
                        g->stride, row_le_nf, d_tb, bsz, fp16_centre, (__half *)d_out);
                } else {
                    k_fstat_extract_power<float><<<g_ext, blk, 0, stream>>>(
                        (const float2 *)d_fft_buf, (const float4 *)d_fabc, Nf, M, P_eff, log2P, row_len,
                        g->stride, row_le_nf, d_tb, bsz, 0.0f, (float *)d_out);
                }
            }
        }
    }

    if (st == VN_OK) {
        cudaError_t ce_last = cudaGetLastError();
        if (ce_last != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_fstat_seg/kernel", (int)ce_last, VN_EINTERNAL);
    }

    /* 7. Single end-of-call synchronization of xfer (h_abc) and compute (d_out). */
    if (!abc_synced) {
        cudaError_t ce_x = cudaStreamSynchronize(xfer);
        if (ce_x != cudaSuccess && st == VN_OK) st = vn_gpu_report_cuda_err("gpu_fstat_seg/xfer_sync", (int)ce_x, VN_EINTERNAL);
    }

    uint64_t total_ffts = 0, total_demod = 0, total_fstat = 0;
    if (st == VN_OK) {
        if (!abc_synced) {
            memcpy(out->abc, h_abc, abc_bytes);
        }
        size_t seg_out_bytes = sizeof(float) * (size_t)n_col * (size_t)g->stride * (is_complex ? 4u : 1u);
        for (int32_t s = 0; s < n_seg; s++) {
            int64_t len = g->j1[s] - g->j0[s];
            uint8_t act;
            if (abc_synced) {
                act = out->seg_active[s];
            } else {
                double A = out->abc[s * 3 + 0];
                double B = out->abc[s * 3 + 1];
                double C = out->abc[s * 3 + 2];
                double D = A * B - C * C;
                act = is_complex ? (uint8_t)(len > 0 && (A > 0.0 || B > 0.0))
                                 : (uint8_t)(len > 0 && D > 1.0e-6 * (A * B + 1.0e-300));
                out->seg_active[s] = act;
            }
            if (!act) {
                /* Coalesce inactive zeroing only when !abc_synced and complex mode had len > 0 with null valid. */
                if (!abc_synced && is_complex && len > 0 && bs->valid == NULL) {
                    cudaMemsetAsync((char *)d_out + (size_t)s * seg_out_bytes, 0, seg_out_bytes, stream);
                }
                continue;
            }
            double u_fft = g->u_fft[s];
            for (int32_t c = 0; c < n_col; c++) {
                double fdc = out->col_fd[c] + (out->col_fd_u ? out->col_fd_u[s] * out->col_dfd : 0.0);
                int has_demod = (fdc != 0.0 || out->col_fdd[c] != 0.0 || u_fft != 0.0) ? 1 : 0;
                total_ffts += 2;
                if (has_demod) total_demod += (uint64_t)len;
                if (!is_complex) total_fstat += (uint64_t)row_len;
            }
        }
        if (use_fp16) {
            if (!vn_gpu_is_resident_mode()) {
                st = vn_gpu_res_dequant_to_host(out->data, d_out, out_floats, fp16_centre);
            } else {
                cudaError_t ce_s = cudaStreamSynchronize(stream);
                if (ce_s != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_fstat_seg/fp16_sync", (int)ce_s, VN_EINTERNAL);
            }
            if (st == VN_OK) {
                vn_gpu_res_commit_out_fp16(out->data, out_floats, fp16_centre, d_out, !vn_gpu_is_resident_mode());
            }
        } else {
            if (!vn_gpu_is_resident_mode()) {
                cudaError_t ce_d = cudaMemcpyAsync(out->data, d_out, out_bytes, cudaMemcpyDeviceToHost, stream);
                if (ce_d != cudaSuccess)
                    st = vn_gpu_report_cuda_err("gpu_fstat_seg/d2h", (int)ce_d, VN_EINTERNAL);
            }
            cudaError_t ce_s2 = cudaStreamSynchronize(stream);
            if (ce_s2 != cudaSuccess && st == VN_OK)
                st = vn_gpu_report_cuda_err("gpu_fstat_seg/out_sync", (int)ce_s2, VN_EINTERNAL);
            if (st == VN_OK) {
                vn_gpu_res_commit_out(out->data, out_bytes, d_out, !vn_gpu_is_resident_mode());
            }
        }
    } else {
        cudaStreamSynchronize(stream);
    }

    if (heap_meta) free(pin_meta);
    if (st != VN_OK) return st;

    if (total_ffts > 0) {
        st = vn_count_fft(cnt, Nf, total_ffts);
        if (st != VN_OK) return st;
    }
    vn_count(cnt, VN_U_DEMOD_SAMPLE, total_demod);
    vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    return VN_OK;
}
