/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_zoom.cu -- CUDA implementation of lazy Zoom-FFT (`VN_SPEC_ZOOM` / `COH_DIRECT/zoom`, Lever 7b).
 *
 * Exact fp32-tolerance twin of src/spectra/zoom.c:
 *  - Operates directly on GPU-resident bandseries (zero H2D after gpu_prep_wls);
 *  - Multi-SM parallel demodulation + boxcar decimation across all 30 SMs (both narrow survivor requests
 *    with small mb and huge len = 2M..90M via multi-block fp64 atomicAdd per boxcar, and wide full-bank
 *    requests with large mb);
 *  - Tracked cuFFT forward transform of length lfft (batched 2x for F-stat Fa/Fb);
 *  - Fused GPU extraction into power (2F / chi2) or midpoint-phase-rotated complex (Fa, Fb).
 */
#include <cuda_runtime.h>
#include <cufft.h>

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"
#include "gpu_cufft_cache.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

extern "C" int64_t vn_fft_next_size(int64_t target);

static int64_t gpu_choose_zoom_mb(int64_t n_bins_req, int32_t P, int64_t len) {
    int64_t need = (int64_t)ceil(12.0 * (double)n_bins_req / (double)P);
    if (need < 8) need = 8;
    int64_t mb = 8;
    while (mb < need && mb < len) mb <<= 1;
    if (mb > len) mb = len;
    return mb;
}

__device__ __forceinline__ int z_bs_valid(const uint64_t *valid, int32_t d, int64_t n_words, int64_t j) {
    if (!valid) return 1;
    uint64_t w = valid[(size_t)d * (size_t)n_words + (size_t)(j >> 6)];
    return (int)((w >> (j & 63)) & 1ULL);
}

__device__ __forceinline__ float warp_sum_f32(float v) {
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        v += __shfl_down_sync(0xFFFFFFFFu, v, off);
    }
    return v;
}

__device__ __forceinline__ double warp_sum_f64(double v) {
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        v += __shfl_down_sync(0xFFFFFFFFu, v, off);
    }
    return v;
}

/* ---- multi-SM segment A, B, C + invalid-count reduction (fp32 block-64 accum -> fp64 flush, 256x fewer fp64!) --- */
__global__ void k_zoom_seg_abc(const float *__restrict__ weight, const uint64_t *__restrict__ valid,
                               int32_t n_det, int32_t merged, int64_t bs_stride, int64_t n_words,
                               int64_t a, int64_t len, double *__restrict__ abc_out,
                               unsigned long long *__restrict__ n_invalid_out) {
    int64_t stride_t = (int64_t)gridDim.x * (int64_t)blockDim.x;
    int64_t start_t = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    double A = 0.0, B = 0.0, C = 0.0;
    unsigned long long n_inv = 0ULL;
    if (merged) {
        const float *na = weight + a;
        const float *nb = weight + bs_stride + a;
        const float *nab = weight + 2 * bs_stride + a;
        if (((a & 3) == 0) && ((bs_stride & 3) == 0)) {
            const int64_t n4 = len >> 2;
            const float4 *na4 = (const float4 *)na;
            const float4 *nb4 = (const float4 *)nb;
            const float4 *nab4 = (const float4 *)nab;
            if (!valid) {
                for (int64_t j4 = start_t; j4 < n4; j4 += stride_t) {
                    float4 va = __ldg(na4 + j4);
                    float4 vb = __ldg(nb4 + j4);
                    float4 vc = __ldg(nab4 + j4);
                    A += ((double)va.x + (double)va.y) + ((double)va.z + (double)va.w);
                    B += ((double)vb.x + (double)vb.y) + ((double)vb.z + (double)vb.w);
                    C += ((double)vc.x + (double)vc.y) + ((double)vc.z + (double)vc.w);
                }
                int64_t tail = n4 << 2;
                for (int64_t j = tail + start_t; j < len; j += stride_t) {
                    A += (double)__ldg(na + j);
                    B += (double)__ldg(nb + j);
                    C += (double)__ldg(nab + j);
                }
            } else {
                const int64_t a4 = a >> 2;
                for (int64_t j4 = start_t; j4 < n4; j4 += stride_t) {
                    int64_t g4 = a4 + j4;
                    uint64_t vw = __ldg(valid + (size_t)(g4 >> 4));
                    uint32_t m4 = (uint32_t)(vw >> ((g4 & 15) << 2)) & 0xFu;
                    if (m4 == 0xFu) {
                        float4 va = __ldg(na4 + j4);
                        float4 vb = __ldg(nb4 + j4);
                        float4 vc = __ldg(nab4 + j4);
                        A += ((double)va.x + (double)va.y) + ((double)va.z + (double)va.w);
                        B += ((double)vb.x + (double)vb.y) + ((double)vb.z + (double)vb.w);
                        C += ((double)vc.x + (double)vc.y) + ((double)vc.z + (double)vc.w);
                    } else if (m4 == 0u) {
                        n_inv += 4ULL;
                    } else {
                        int64_t j0 = j4 << 2;
                        #pragma unroll
                        for (int k = 0; k < 4; k++) {
                            if (m4 & (1u << k)) {
                                A += (double)__ldg(na + j0 + k);
                                B += (double)__ldg(nb + j0 + k);
                                C += (double)__ldg(nab + j0 + k);
                            } else {
                                n_inv++;
                            }
                        }
                    }
                }
                int64_t tail = n4 << 2;
                for (int64_t j = tail + start_t; j < len; j += stride_t) {
                    if (z_bs_valid(valid, 0, n_words, a + j)) {
                        A += (double)__ldg(na + j);
                        B += (double)__ldg(nb + j);
                        C += (double)__ldg(nab + j);
                    } else {
                        n_inv++;
                    }
                }
            }
        } else {
            for (int64_t j = start_t; j < len; j += stride_t) {
                if (!valid || z_bs_valid(valid, 0, n_words, a + j)) {
                    A += (double)__ldg(na + j);
                    B += (double)__ldg(nb + j);
                    C += (double)__ldg(nab + j);
                } else {
                    n_inv++;
                }
            }
        }
    } else {
        for (int64_t j = start_t; j < len; j += stride_t) {
            for (int32_t d = 0; d < n_det; d++) {
                if (!valid || z_bs_valid(valid, d, n_words, a + j)) {
                    double aw = (double)__ldg(weight + (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)(a + j));
                    double bw = (double)__ldg(weight + (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)(a + j));
                    A += aw * aw; B += bw * bw; C += aw * bw;
                } else {
                    n_inv++;
                }
            }
        }
    }
    A = warp_sum_f64(A);
    B = warp_sum_f64(B);
    C = warp_sum_f64(C);
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) n_inv += __shfl_down_sync(0xFFFFFFFFu, n_inv, off);

    __shared__ double shA[8], shB[8], shC[8];
    __shared__ unsigned long long shInv[8];
    int lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
    if (lane == 0) {
        shA[warp] = A; shB[warp] = B; shC[warp] = C; shInv[warp] = n_inv;
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        double sA = 0.0, sB = 0.0, sC = 0.0;
        unsigned long long sI = 0ULL;
        #pragma unroll
        for (int w = 0; w < 8; w++) { sA += shA[w]; sB += shB[w]; sC += shC[w]; sI += shInv[w]; }
        atomicAdd(&abc_out[0], sA);
        atomicAdd(&abc_out[1], sB);
        atomicAdd(&abc_out[2], sC);
        if (sI) atomicAdd(n_invalid_out, sI);
    }
}

static uint64_t zoom_frac_to_u64(double x) {
    double f = x - floor(x);
    double scaled = f * 4294967296.0;
    double hi = floor(scaled);
    double lo = floor((scaled - hi) * 4294967296.0 + 0.5);
    uint64_t uhi = (uint64_t)hi;
    uint64_t ulo = (uint64_t)lo;
    if (ulo >= 4294967296ULL) { uhi += 1ULL; ulo = 0ULL; }
    return (uhi << 32) | ulo;
}

/* ---- register-tiled float4 B=4 boxcar demod: ZERO smem, ZERO inner barriers, 128-bit coalesced loads! ---------- */
typedef struct {
    uint64_t ph0[4];
    uint64_t dph[4];
    float dr1[4];
    float di1[4];
    float drj[4]; /* jump by (4*stride4 - 3) samples */
    float dij[4];
} vn_zoom_batch4_t;

typedef struct {
    double t_start;
    double dt;
    double fc[4];
    double fdc[4];
    float wjj_r[4];
    float wjj_i[4];
    float wd1_r[4];
    float wd1_i[4];
    int32_t B_eff;
} vn_zoom_quad4_t;

typedef struct {
    double t_start;
    double dt;
    double fc[16];
    double fdc[16];
    double fddc[16];
    float wjj_r[16];
    float wjj_i[16];
    float wd32_r[16];
    float wd32_i[16];
    float w32_2_r[16];
    float w32_2_i[16];
    int32_t B_eff;
} vn_zoom_quad16_t;

typedef struct {
    int64_t bin_lo;
    int64_t bin_hi;
    int64_t k_center;
    float *dst_row;
} vn_zoom_ext_one_t;

typedef struct {
    size_t src_off_f;
    size_t pack_off_f;
    int64_t n_floats;
} vn_zoom_pack_desc_t;

__global__ void k_zoom_pack_sparse_d2h(const float *__restrict__ d_out,
                                       const vn_zoom_pack_desc_t *__restrict__ descs,
                                       int32_t n_desc, float *__restrict__ d_pack) {
    int32_t r = (int32_t)blockIdx.x;
    if (r >= n_desc) return;
    const vn_zoom_pack_desc_t d = descs[r];
    const float *src = d_out + d.src_off_f;
    float *dst = d_pack + d.pack_off_f;
    for (int64_t i = (int64_t)threadIdx.x; i < d.n_floats; i += (int64_t)blockDim.x) {
        dst[i] = src[i];
    }
}

typedef struct {
    int64_t bin_lo[16];
    int64_t bin_hi[16];
    int64_t k_center[16];
    float *dst_row[16];
} vn_zoom_ext16_t;

typedef struct {
    int64_t bin_lo[4];
    int64_t bin_hi[4];
    int64_t k_center[4];
    float *dst_row[4];
} vn_zoom_ext4_t;

typedef struct {
    int64_t bin_lo[4];
    int64_t bin_hi[4];
    int64_t k_center[4];
    float *dst_row[4];
    int64_t k0_s;
    int32_t pad_bins;
    int32_t lfft;
    int32_t log2L;
    int32_t is_complex;
    double df;
    double df_z;
    double t_start;
    double dt_box;
    float fA, fB, f2C;
} vn_zoom_fused_fft_t;

template <int HAS_VALID, int FUSED_FFT>
__global__ __launch_bounds__(128, 6)
void k_zoom_boxcar_fstat_b4_reg(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                const uint64_t *__restrict__ valid, int64_t n_words,
                                int64_t bs_stride, int64_t a, int64_t len, int64_t mb,
                                vn_zoom_batch4_t cfg, float *__restrict__ acc4_out,
                                int *__restrict__ d_done_cnt, vn_zoom_fused_fft_t ffft) {
    __shared__ union {
        float red[4][16];
        struct {
            float ar[4][256];
            float ai[4][256];
            float br[4][256];
            float bi[4][256];
        } fft;
    } sh;

    const int64_t q = (int64_t)blockIdx.y;
    if (q >= mb) return;
    const int64_t s0 = (q * len) / mb;
    const int64_t s1 = ((q + 1) * len) / mb;
    const int64_t j_beg = a + s0;
    const int64_t j_end = a + s1;
    const int64_t j4_beg = (j_beg + 3) & ~3LL;
    const int64_t j4_end = j_end & ~3LL;

    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int64_t start4 = (int64_t)blockIdx.x * 128 + (int64_t)tid;
    const int64_t stride4 = (int64_t)gridDim.x * 128;
    const float u32_to_2 = 4.6566128730773926e-10f;

    float ar0 = 0.0f, ai0 = 0.0f, br0 = 0.0f, bi0 = 0.0f;
    float ar1 = 0.0f, ai1 = 0.0f, br1 = 0.0f, bi1 = 0.0f;
    float ar2 = 0.0f, ai2 = 0.0f, br2 = 0.0f, bi2 = 0.0f;
    float ar3 = 0.0f, ai3 = 0.0f, br3 = 0.0f, bi3 = 0.0f;

    /* 1. Aligned float4 body: 4 consecutive samples per 128-bit load, 4 requests simultaneously in registers! */
    if (j4_beg < j4_end) {
        const int64_t n4 = (j4_end - j4_beg) >> 2;
        const int64_t j4_base = j4_beg >> 2;
        const float4 *re_a4 = (const float4 *)(bs_re + j4_beg);
        const float4 *im_a4 = (const float4 *)(bs_im + j4_beg);
        const float4 *re_b4 = (const float4 *)(bs_re + bs_stride + j4_beg);
        const float4 *im_b4 = (const float4 *)(bs_im + bs_stride + j4_beg);

        float cr0 = 1.0f, ci0 = 0.0f, cr1 = 1.0f, ci1 = 0.0f;
        float cr2 = 1.0f, ci2 = 0.0f, cr3 = 1.0f, ci3 = 0.0f;

        int32_t step = 0;
        for (int64_t idx4 = start4; idx4 < n4; idx4 += stride4, step++) {
            if ((step & 127) == 0) {
                uint64_t rel = (uint64_t)((j4_beg - a) + (idx4 << 2));
                sincospif((float)(uint32_t)((cfg.ph0[0] + rel * cfg.dph[0]) >> 32) * u32_to_2, &ci0, &cr0);
                sincospif((float)(uint32_t)((cfg.ph0[1] + rel * cfg.dph[1]) >> 32) * u32_to_2, &ci1, &cr1);
                sincospif((float)(uint32_t)((cfg.ph0[2] + rel * cfg.dph[2]) >> 32) * u32_to_2, &ci2, &cr2);
                sincospif((float)(uint32_t)((cfg.ph0[3] + rel * cfg.dph[3]) >> 32) * u32_to_2, &ci3, &cr3);
            } else {
                float t;
                t = fmaf(cr0, cfg.drj[0], -ci0 * cfg.dij[0]); ci0 = fmaf(cr0, cfg.dij[0], ci0 * cfg.drj[0]); cr0 = t;
                t = fmaf(cr1, cfg.drj[1], -ci1 * cfg.dij[1]); ci1 = fmaf(cr1, cfg.dij[1], ci1 * cfg.drj[1]); cr1 = t;
                t = fmaf(cr2, cfg.drj[2], -ci2 * cfg.dij[2]); ci2 = fmaf(cr2, cfg.dij[2], ci2 * cfg.drj[2]); cr2 = t;
                t = fmaf(cr3, cfg.drj[3], -ci3 * cfg.dij[3]); ci3 = fmaf(cr3, cfg.dij[3], ci3 * cfg.drj[3]); cr3 = t;
            }
            float4 var, vai, vbr, vbi;
            if (!HAS_VALID) {
                var = __ldg(re_a4 + idx4);
                vai = __ldg(im_a4 + idx4);
                vbr = __ldg(re_b4 + idx4);
                vbi = __ldg(im_b4 + idx4);
            } else {
                int64_t g4 = j4_base + idx4;
                uint64_t vw = __ldg(valid + (size_t)(g4 >> 4));
                uint32_t m4 = (uint32_t)(vw >> ((g4 & 15) << 2)) & 0xFu;
                if (m4 == 0xFu) {
                    var = __ldg(re_a4 + idx4);
                    vai = __ldg(im_a4 + idx4);
                    vbr = __ldg(re_b4 + idx4);
                    vbi = __ldg(im_b4 + idx4);
                } else if (m4 == 0u) {
                    var = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    vai = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    vbr = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    vbi = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                } else {
                    var = __ldg(re_a4 + idx4);
                    vai = __ldg(im_a4 + idx4);
                    vbr = __ldg(re_b4 + idx4);
                    vbi = __ldg(im_b4 + idx4);
                    if (!(m4 & 1u)) { var.x = 0.0f; vai.x = 0.0f; vbr.x = 0.0f; vbi.x = 0.0f; }
                    if (!(m4 & 2u)) { var.y = 0.0f; vai.y = 0.0f; vbr.y = 0.0f; vbi.y = 0.0f; }
                    if (!(m4 & 4u)) { var.z = 0.0f; vai.z = 0.0f; vbr.z = 0.0f; vbi.z = 0.0f; }
                    if (!(m4 & 8u)) { var.w = 0.0f; vai.w = 0.0f; vbr.w = 0.0f; vbi.w = 0.0f; }
                }
            }

            #define ZOOM_B4_STEP(XR, XI, YR, YI, DO_ADV) do { \
                ar0 = fmaf((XR), cr0, fmaf(-(XI), ci0, ar0)); ai0 = fmaf((XR), ci0, fmaf((XI), cr0, ai0)); \
                br0 = fmaf((YR), cr0, fmaf(-(YI), ci0, br0)); bi0 = fmaf((YR), ci0, fmaf((YI), cr0, bi0)); \
                ar1 = fmaf((XR), cr1, fmaf(-(XI), ci1, ar1)); ai1 = fmaf((XR), ci1, fmaf((XI), cr1, ai1)); \
                br1 = fmaf((YR), cr1, fmaf(-(YI), ci1, br1)); bi1 = fmaf((YR), ci1, fmaf((YI), cr1, bi1)); \
                ar2 = fmaf((XR), cr2, fmaf(-(XI), ci2, ar2)); ai2 = fmaf((XR), ci2, fmaf((XI), cr2, ai2)); \
                br2 = fmaf((YR), cr2, fmaf(-(YI), ci2, br2)); bi2 = fmaf((YR), ci2, fmaf((YI), cr2, bi2)); \
                ar3 = fmaf((XR), cr3, fmaf(-(XI), ci3, ar3)); ai3 = fmaf((XR), ci3, fmaf((XI), cr3, ai3)); \
                br3 = fmaf((YR), cr3, fmaf(-(YI), ci3, br3)); bi3 = fmaf((YR), ci3, fmaf((YI), cr3, bi3)); \
                if (DO_ADV) { \
                    float t; \
                    t = fmaf(cr0, cfg.dr1[0], -ci0 * cfg.di1[0]); ci0 = fmaf(cr0, cfg.di1[0], ci0 * cfg.dr1[0]); cr0 = t; \
                    t = fmaf(cr1, cfg.dr1[1], -ci1 * cfg.di1[1]); ci1 = fmaf(cr1, cfg.di1[1], ci1 * cfg.dr1[1]); cr1 = t; \
                    t = fmaf(cr2, cfg.dr1[2], -ci2 * cfg.di1[2]); ci2 = fmaf(cr2, cfg.di1[2], ci2 * cfg.dr1[2]); cr2 = t; \
                    t = fmaf(cr3, cfg.dr1[3], -ci3 * cfg.di1[3]); ci3 = fmaf(cr3, cfg.di1[3], ci3 * cfg.dr1[3]); cr3 = t; \
                } \
            } while (0)

            ZOOM_B4_STEP(var.x, vai.x, vbr.x, vbi.x, 1);
            ZOOM_B4_STEP(var.y, vai.y, vbr.y, vbi.y, 1);
            ZOOM_B4_STEP(var.z, vai.z, vbr.z, vbi.z, 1);
            ZOOM_B4_STEP(var.w, vai.w, vbr.w, vbi.w, 0);
            #undef ZOOM_B4_STEP
        }
    }

    /* 2. Prologue & epilogue (at most 6 scalar samples total, handled by blockIdx.x == 0, tid < 6) */
    if (blockIdx.x == 0) {
        int64_t pro_end = (j4_beg < j_end) ? j4_beg : j_end;
        int64_t epi_beg = (j4_beg < j4_end) ? j4_end : j_end;
        int64_t n_pro = pro_end - j_beg;
        int64_t n_epi = j_end - epi_beg;
        if (tid < (int)(n_pro + n_epi)) {
            int64_t j = (tid < (int)n_pro) ? (j_beg + tid) : (epi_beg + (tid - (int)n_pro));
            if (!HAS_VALID || z_bs_valid(valid, 0, n_words, j)) {
                uint64_t rel = (uint64_t)(j - a);
                float xr = __ldg(bs_re + j), xi = __ldg(bs_im + j);
                float yr = __ldg(bs_re + bs_stride + j), yi = __ldg(bs_im + bs_stride + j);
                float c, s;
                sincospif((float)(uint32_t)((cfg.ph0[0] + rel * cfg.dph[0]) >> 32) * u32_to_2, &s, &c);
                ar0 = fmaf(xr, c, fmaf(-xi, s, ar0)); ai0 = fmaf(xr, s, fmaf(xi, c, ai0));
                br0 = fmaf(yr, c, fmaf(-yi, s, br0)); bi0 = fmaf(yr, s, fmaf(yi, c, bi0));
                sincospif((float)(uint32_t)((cfg.ph0[1] + rel * cfg.dph[1]) >> 32) * u32_to_2, &s, &c);
                ar1 = fmaf(xr, c, fmaf(-xi, s, ar1)); ai1 = fmaf(xr, s, fmaf(xi, c, ai1));
                br1 = fmaf(yr, c, fmaf(-yi, s, br1)); bi1 = fmaf(yr, s, fmaf(yi, c, bi1));
                sincospif((float)(uint32_t)((cfg.ph0[2] + rel * cfg.dph[2]) >> 32) * u32_to_2, &s, &c);
                ar2 = fmaf(xr, c, fmaf(-xi, s, ar2)); ai2 = fmaf(xr, s, fmaf(xi, c, ai2));
                br2 = fmaf(yr, c, fmaf(-yi, s, br2)); bi2 = fmaf(yr, s, fmaf(yi, c, bi2));
                sincospif((float)(uint32_t)((cfg.ph0[3] + rel * cfg.dph[3]) >> 32) * u32_to_2, &s, &c);
                ar3 = fmaf(xr, c, fmaf(-xi, s, ar3)); ai3 = fmaf(xr, s, fmaf(xi, c, ai3));
                br3 = fmaf(yr, c, fmaf(-yi, s, br3)); bi3 = fmaf(yr, s, fmaf(yi, c, bi3));
            }
        }
    }

    /* 3. Single-barrier fp32 warp-shuffle reduction for all 4 requests (4 warps -> 16 floats) */
    float r00 = warp_sum_f32(ar0), r01 = warp_sum_f32(ai0), r02 = warp_sum_f32(br0), r03 = warp_sum_f32(bi0);
    float r10 = warp_sum_f32(ar1), r11 = warp_sum_f32(ai1), r12 = warp_sum_f32(br1), r13 = warp_sum_f32(bi1);
    float r20 = warp_sum_f32(ar2), r21 = warp_sum_f32(ai2), r22 = warp_sum_f32(br2), r23 = warp_sum_f32(bi2);
    float r30 = warp_sum_f32(ar3), r31 = warp_sum_f32(ai3), r32 = warp_sum_f32(br3), r33 = warp_sum_f32(bi3);
    if (lane == 0) {
        sh.red[warp][ 0] = r00; sh.red[warp][ 1] = r01; sh.red[warp][ 2] = r02; sh.red[warp][ 3] = r03;
        sh.red[warp][ 4] = r10; sh.red[warp][ 5] = r11; sh.red[warp][ 6] = r12; sh.red[warp][ 7] = r13;
        sh.red[warp][ 8] = r20; sh.red[warp][ 9] = r21; sh.red[warp][10] = r22; sh.red[warp][11] = r23;
        sh.red[warp][12] = r30; sh.red[warp][13] = r31; sh.red[warp][14] = r32; sh.red[warp][15] = r33;
    }
    __syncthreads();
    if (tid < 16) {
        float sum = (sh.red[0][tid] + sh.red[1][tid]) + (sh.red[2][tid] + sh.red[3][tid]);
        int req_i = tid >> 2;
        int cmp_i = tid & 3;
        float *dst = acc4_out + (size_t)req_i * (size_t)(4 * mb) + (size_t)cmp_i * (size_t)mb + (size_t)q;
        if (gridDim.x == 1) *dst = sum; else atomicAdd(dst, sum);
    }

    /* 4. Optional fused last-block warp-local FFT + extract for all 4 requests (lfft in [16, 256], ZERO 2nd launch!) */
    if (FUSED_FFT) {
        __shared__ int is_last;
        __syncthreads(); /* ensure all 16 stores/atomics from tid < 16 are issued before threadfence */
        if (tid == 0) {
            __threadfence();
            int done = atomicAdd(d_done_cnt, 1);
            is_last = (done == (int)(gridDim.x * gridDim.y) - 1) ? 1 : 0;
            if (is_last) *d_done_cnt = 0;
        }
        __syncthreads();
        if (!is_last) return;

        /* 4 warps = 1 warp per request bi = 0..3; zero __syncthreads() across the entire FFT + extract! */
        const int bi = warp;
        const int lfft = ffft.lfft;
        const int log2L = ffft.log2L;
        const int halfL = lfft >> 1;
        const float *acc_bi = acc4_out + (size_t)bi * (size_t)(4 * mb);

        for (int idx = lane; idx < lfft; idx += 32) {
            int rev = (int)(__brev((unsigned int)idx) >> (32 - log2L));
            if (idx < (int)mb) {
                sh.fft.ar[bi][rev] = acc_bi[0 * mb + idx];
                sh.fft.ai[bi][rev] = acc_bi[1 * mb + idx];
                sh.fft.br[bi][rev] = acc_bi[2 * mb + idx];
                sh.fft.bi[bi][rev] = acc_bi[3 * mb + idx];
            } else {
                sh.fft.ar[bi][rev] = 0.0f; sh.fft.ai[bi][rev] = 0.0f;
                sh.fft.br[bi][rev] = 0.0f; sh.fft.bi[bi][rev] = 0.0f;
            }
        }
        __syncwarp();

        for (int stg = 0; stg < log2L; stg++) {
            int half = 1 << stg;
            int mask = half - 1;
            float inv_half = -1.0f / (float)half;
            float wr_c = 1.0f, wi_c = 0.0f;
            float wr_c2 = 1.0f, wi_c2 = 0.0f;
            if (stg == 1) {
                int j0 = lane & 1;
                wr_c = (j0 == 0) ? 1.0f : 0.0f;
                wi_c = (j0 == 0) ? 0.0f : -1.0f;
            } else if (stg == 2) {
                int j0 = lane & 3;
                const float s2 = 0.7071067811865475f;
                wr_c = (j0 == 0) ? 1.0f : (j0 == 1 ? s2 : (j0 == 2 ? 0.0f : -s2));
                wi_c = (j0 == 0) ? 0.0f : (j0 == 1 ? -s2 : (j0 == 2 ? -1.0f : -s2));
            } else if (stg <= 5) {
                sincospif((float)(lane & mask) * inv_half, &wi_c, &wr_c);
            } else if (stg == 6) {
                sincospif((float)lane * inv_half, &wi_c, &wr_c);
            } else if (stg == 7) {
                sincospif((float)lane * inv_half, &wi_c, &wr_c);
                sincospif((float)(lane + 32) * inv_half, &wi_c2, &wr_c2);
            }
            int m_iter = 0;
            for (int b = lane; b < halfL; b += 32, m_iter++) {
                int j = b & mask;
                int i0 = ((b >> stg) << (stg + 1)) | j;
                int i1 = i0 + half;
                float wr, wi;
                if (stg <= 5) {
                    wr = wr_c; wi = wi_c;
                } else if (stg == 6) {
                    if ((m_iter & 1) == 0) { wr = wr_c; wi = wi_c; }
                    else { wr = wi_c; wi = -wr_c; }
                } else {
                    int q4 = m_iter & 3;
                    if (q4 == 0) { wr = wr_c; wi = wi_c; }
                    else if (q4 == 1) { wr = wr_c2; wi = wi_c2; }
                    else if (q4 == 2) { wr = wi_c; wi = -wr_c; }
                    else { wr = wi_c2; wi = -wr_c2; }
                }
                float uar = sh.fft.ar[bi][i0], uai = sh.fft.ai[bi][i0];
                float var = sh.fft.ar[bi][i1], vai = sh.fft.ai[bi][i1];
                float tar = fmaf(var, wr, -vai * wi);
                float tai = fmaf(var, wi,  vai * wr);
                sh.fft.ar[bi][i0] = uar + tar; sh.fft.ai[bi][i0] = uai + tai;
                sh.fft.ar[bi][i1] = uar - tar; sh.fft.ai[bi][i1] = uai - tai;

                float ubr = sh.fft.br[bi][i0], ubi = sh.fft.bi[bi][i0];
                float vbr = sh.fft.br[bi][i1], vbi = sh.fft.bi[bi][i1];
                float tbr = fmaf(vbr, wr, -vbi * wi);
                float tbi = fmaf(vbr, wi,  vbi * wr);
                sh.fft.br[bi][i0] = ubr + tbr; sh.fft.bi[bi][i0] = ubi + tbi;
                sh.fft.br[bi][i1] = ubr - tbr; sh.fft.bi[bi][i1] = ubi - tbi;
            }
            __syncwarp();
        }

        const int64_t bin_lo = ffft.bin_lo[bi];
        const int64_t nb = ffft.bin_hi[bi] - bin_lo;
        const int64_t kc = ffft.k_center[bi];
        float *dst_row = ffft.dst_row[bi];
        const double inv_df_z = ffft.df / ffft.df_z;
        const double t_mid_fac = -ffft.df * (ffft.t_start + 0.5 * ffft.dt_box);
        for (int64_t idx_k = lane; idx_k < nb; idx_k += 32) {
            int64_t k = bin_lo + idx_k;
            int64_t dk = (int64_t)llround((double)(k - kc) * inv_df_z);
            int64_t fidx = dk & (int64_t)(lfft - 1);
            float far = sh.fft.ar[bi][fidx], fai = sh.fft.ai[bi][fidx];
            float fbr = sh.fft.br[bi][fidx], fbi = sh.fft.bi[bi][fidx];
            int64_t slot = (k - ffft.k0_s) + (int64_t)ffft.pad_bins;
            if (ffft.is_complex) {
                double cyc = (double)(k - kc) * t_mid_fac;
                cyc -= floor(cyc);
                float rrf, rif;
                sincospif(2.0f * (float)cyc, &rif, &rrf);
                ((float4 *)dst_row)[slot] = make_float4(
                    fmaf(far, rrf, -fai * rif),
                    fmaf(far, rif,  fai * rrf),
                    fmaf(fbr, rrf, -fbi * rif),
                    fmaf(fbr, rif,  fbi * rrf));
            } else {
                dst_row[slot] = ffft.fB * (far * far + fai * fai) + ffft.fA * (fbr * fbr + fbi * fbi) +
                                ffft.f2C * (far * fbr + fai * fbi);
            }
        }
    }
}

/* ---- register-tiled float4 B=1..4 QUADRATIC-PHASE (fdc != 0, fddc == 0) boxcar demod + optional fused FFT! ----- */
template <int HAS_VALID, int FUSED_FFT>
__global__ __launch_bounds__(128, 4)
void k_zoom_boxcar_fstat_b4_quad(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                 const uint64_t *__restrict__ valid, int64_t n_words,
                                 int64_t bs_stride, int64_t a, int64_t len, int64_t mb,
                                 vn_zoom_quad4_t cfg, float *__restrict__ acc4_out,
                                 int *__restrict__ d_done_cnt, vn_zoom_fused_fft_t ffft) {
    __shared__ union {
        float red[4][16];
        struct {
            float ar[4][256];
            float ai[4][256];
            float br[4][256];
            float bi[4][256];
        } fft;
    } sh;

    const int64_t q = (int64_t)blockIdx.y;
    if (q >= mb) return;
    const int64_t s0 = (q * len) / mb;
    const int64_t s1 = ((q + 1) * len) / mb;
    const int64_t j_beg = a + s0;
    const int64_t j_end = a + s1;
    const int64_t j4_beg = (j_beg + 3) & ~3LL;
    const int64_t j4_end = j_end & ~3LL;

    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int64_t start4 = (int64_t)blockIdx.x * 128 + (int64_t)tid;
    const int64_t stride4 = (int64_t)gridDim.x * 128;
    const int64_t J = stride4 << 2;
    const double dt = cfg.dt;
    const double dt_half = 0.5 * dt;
    const double dt_J3_half = 0.5 * (double)(J + 3) * dt;
    const double dt_Jm3 = (double)(J - 3) * dt;

    float ar0 = 0.0f, ai0 = 0.0f, br0 = 0.0f, bi0 = 0.0f;
    float ar1 = 0.0f, ai1 = 0.0f, br1 = 0.0f, bi1 = 0.0f;
    float ar2 = 0.0f, ai2 = 0.0f, br2 = 0.0f, bi2 = 0.0f;
    float ar3 = 0.0f, ai3 = 0.0f, br3 = 0.0f, bi3 = 0.0f;

    if (j4_beg < j4_end) {
        const int64_t n4 = (j4_end - j4_beg) >> 2;
        const int64_t j4_base = j4_beg >> 2;
        const float4 *re_a4 = (const float4 *)(bs_re + j4_beg);
        const float4 *im_a4 = (const float4 *)(bs_im + j4_beg);
        const float4 *re_b4 = (const float4 *)(bs_re + bs_stride + j4_beg);
        const float4 *im_b4 = (const float4 *)(bs_im + bs_stride + j4_beg);

        float cr0 = 1.0f, ci0 = 0.0f, dr1_0 = 1.0f, di1_0 = 0.0f, wjr0 = 1.0f, wji0 = 0.0f;
        float cr1 = 1.0f, ci1 = 0.0f, dr1_1 = 1.0f, di1_1 = 0.0f, wjr1 = 1.0f, wji1 = 0.0f;
        float cr2 = 1.0f, ci2 = 0.0f, dr1_2 = 1.0f, di1_2 = 0.0f, wjr2 = 1.0f, wji2 = 0.0f;
        float cr3 = 1.0f, ci3 = 0.0f, dr1_3 = 1.0f, di1_3 = 0.0f, wjr3 = 1.0f, wji3 = 0.0f;

        int32_t step = 0;
        for (int64_t idx4 = start4; idx4 < n4; idx4 += stride4, step++) {
            if ((step & 31) == 0) {
                int64_t rel = (j4_beg - a) + (idx4 << 2);
                double t = cfg.t_start + (double)rel * dt;
                int need_jump = (idx4 + stride4 < n4);
                #define QUAD_ANCHOR(BI, CR, CI, DR1, DI1, WJR, WJI) do { \
                    double fc_ = cfg.fc[BI], fdc_ = cfg.fdc[BI]; \
                    double cyc_ = -(fc_ + 0.5 * fdc_ * t) * t; \
                    cyc_ -= floor(cyc_); \
                    sincospif(2.0f * (float)cyc_, &(CI), &(CR)); \
                    double d1_ = -(fc_ + fdc_ * (t + dt_half)) * dt; \
                    d1_ -= floor(d1_); \
                    sincospif(2.0f * (float)d1_, &(DI1), &(DR1)); \
                    if (need_jump) { \
                        double dj_ = -(fc_ + fdc_ * (t + dt_J3_half)) * dt_Jm3; \
                        dj_ -= floor(dj_); \
                        sincospif(2.0f * (float)dj_, &(WJI), &(WJR)); \
                    } \
                } while (0)
                QUAD_ANCHOR(0, cr0, ci0, dr1_0, di1_0, wjr0, wji0);
                QUAD_ANCHOR(1, cr1, ci1, dr1_1, di1_1, wjr1, wji1);
                QUAD_ANCHOR(2, cr2, ci2, dr1_2, di1_2, wjr2, wji2);
                QUAD_ANCHOR(3, cr3, ci3, dr1_3, di1_3, wjr3, wji3);
                #undef QUAD_ANCHOR
            } else {
                #define QUAD_JUMP(BI, CR, CI, DR1, DI1, WJR, WJI) do { \
                    float t_; \
                    t_ = fmaf((CR), (WJR), -(CI) * (WJI)); (CI) = fmaf((CR), (WJI), (CI) * (WJR)); (CR) = t_; \
                    t_ = fmaf((WJR), cfg.wjj_r[BI], -(WJI) * cfg.wjj_i[BI]); (WJI) = fmaf((WJR), cfg.wjj_i[BI], (WJI) * cfg.wjj_r[BI]); (WJR) = t_; \
                    t_ = fmaf((DR1), cfg.wd1_r[BI], -(DI1) * cfg.wd1_i[BI]); (DI1) = fmaf((DR1), cfg.wd1_i[BI], (DI1) * cfg.wd1_r[BI]); (DR1) = t_; \
                } while (0)
                QUAD_JUMP(0, cr0, ci0, dr1_0, di1_0, wjr0, wji0);
                QUAD_JUMP(1, cr1, ci1, dr1_1, di1_1, wjr1, wji1);
                QUAD_JUMP(2, cr2, ci2, dr1_2, di1_2, wjr2, wji2);
                QUAD_JUMP(3, cr3, ci3, dr1_3, di1_3, wjr3, wji3);
                #undef QUAD_JUMP
            }

            float4 var, vai, vbr, vbi;
            if (!HAS_VALID) {
                var = __ldg(re_a4 + idx4);
                vai = __ldg(im_a4 + idx4);
                vbr = __ldg(re_b4 + idx4);
                vbi = __ldg(im_b4 + idx4);
            } else {
                int64_t g4 = j4_base + idx4;
                uint64_t vw = __ldg(valid + (size_t)(g4 >> 4));
                uint32_t m4 = (uint32_t)(vw >> ((g4 & 15) << 2)) & 0xFu;
                if (m4 == 0xFu) {
                    var = __ldg(re_a4 + idx4);
                    vai = __ldg(im_a4 + idx4);
                    vbr = __ldg(re_b4 + idx4);
                    vbi = __ldg(im_b4 + idx4);
                } else if (m4 == 0u) {
                    var = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    vai = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    vbr = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                    vbi = make_float4(0.0f, 0.0f, 0.0f, 0.0f);
                } else {
                    var = __ldg(re_a4 + idx4);
                    vai = __ldg(im_a4 + idx4);
                    vbr = __ldg(re_b4 + idx4);
                    vbi = __ldg(im_b4 + idx4);
                    if (!(m4 & 1u)) { var.x = 0.0f; vai.x = 0.0f; vbr.x = 0.0f; vbi.x = 0.0f; }
                    if (!(m4 & 2u)) { var.y = 0.0f; vai.y = 0.0f; vbr.y = 0.0f; vbi.y = 0.0f; }
                    if (!(m4 & 4u)) { var.z = 0.0f; vai.z = 0.0f; vbr.z = 0.0f; vbi.z = 0.0f; }
                    if (!(m4 & 8u)) { var.w = 0.0f; vai.w = 0.0f; vbr.w = 0.0f; vbi.w = 0.0f; }
                }
            }

            #define ZOOM_Q4_STEP(XR, XI, YR, YI, DO_ADV) do { \
                ar0 = fmaf((XR), cr0, fmaf(-(XI), ci0, ar0)); ai0 = fmaf((XR), ci0, fmaf((XI), cr0, ai0)); \
                br0 = fmaf((YR), cr0, fmaf(-(YI), ci0, br0)); bi0 = fmaf((YR), ci0, fmaf((YI), cr0, bi0)); \
                ar1 = fmaf((XR), cr1, fmaf(-(XI), ci1, ar1)); ai1 = fmaf((XR), ci1, fmaf((XI), cr1, ai1)); \
                br1 = fmaf((YR), cr1, fmaf(-(YI), ci1, br1)); bi1 = fmaf((YR), ci1, fmaf((YI), cr1, bi1)); \
                ar2 = fmaf((XR), cr2, fmaf(-(XI), ci2, ar2)); ai2 = fmaf((XR), ci2, fmaf((XI), cr2, ai2)); \
                br2 = fmaf((YR), cr2, fmaf(-(YI), ci2, br2)); bi2 = fmaf((YR), ci2, fmaf((YI), cr2, bi2)); \
                ar3 = fmaf((XR), cr3, fmaf(-(XI), ci3, ar3)); ai3 = fmaf((XR), ci3, fmaf((XI), cr3, ai3)); \
                br3 = fmaf((YR), cr3, fmaf(-(YI), ci3, br3)); bi3 = fmaf((YR), ci3, fmaf((YI), cr3, bi3)); \
                if (DO_ADV) { \
                    float t_; \
                    t_ = fmaf(cr0, dr1_0, -ci0 * di1_0); ci0 = fmaf(cr0, di1_0, ci0 * dr1_0); cr0 = t_; \
                    t_ = fmaf(cr1, dr1_1, -ci1 * di1_1); ci1 = fmaf(cr1, di1_1, ci1 * dr1_1); cr1 = t_; \
                    t_ = fmaf(cr2, dr1_2, -ci2 * di1_2); ci2 = fmaf(cr2, di1_2, ci2 * dr1_2); cr2 = t_; \
                    t_ = fmaf(cr3, dr1_3, -ci3 * di1_3); ci3 = fmaf(cr3, di1_3, ci3 * dr1_3); cr3 = t_; \
                } \
            } while (0)

            ZOOM_Q4_STEP(var.x, vai.x, vbr.x, vbi.x, 1);
            ZOOM_Q4_STEP(var.y, vai.y, vbr.y, vbi.y, 1);
            ZOOM_Q4_STEP(var.z, vai.z, vbr.z, vbi.z, 1);
            ZOOM_Q4_STEP(var.w, vai.w, vbr.w, vbi.w, 0);
            #undef ZOOM_Q4_STEP
        }
    }

    /* 2. Prologue & epilogue (at most 6 scalar samples total, handled by blockIdx.x == 0, tid < 6) */
    if (blockIdx.x == 0) {
        int64_t pro_end = (j4_beg < j_end) ? j4_beg : j_end;
        int64_t epi_beg = (j4_beg < j4_end) ? j4_end : j_end;
        int64_t n_pro = pro_end - j_beg;
        int64_t n_epi = j_end - epi_beg;
        if (tid < (int)(n_pro + n_epi)) {
            int64_t j = (tid < (int)n_pro) ? (j_beg + tid) : (epi_beg + (tid - (int)n_pro));
            if (!HAS_VALID || z_bs_valid(valid, 0, n_words, j)) {
                double t = cfg.t_start + (double)(j - a) * dt;
                float xr = __ldg(bs_re + j), xi = __ldg(bs_im + j);
                float yr = __ldg(bs_re + bs_stride + j), yi = __ldg(bs_im + bs_stride + j);
                float c, s;
                double cyc;
                cyc = -(cfg.fc[0] + 0.5 * cfg.fdc[0] * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &s, &c);
                ar0 = fmaf(xr, c, fmaf(-xi, s, ar0)); ai0 = fmaf(xr, s, fmaf(xi, c, ai0));
                br0 = fmaf(yr, c, fmaf(-yi, s, br0)); bi0 = fmaf(yr, s, fmaf(yi, c, bi0));
                cyc = -(cfg.fc[1] + 0.5 * cfg.fdc[1] * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &s, &c);
                ar1 = fmaf(xr, c, fmaf(-xi, s, ar1)); ai1 = fmaf(xr, s, fmaf(xi, c, ai1));
                br1 = fmaf(yr, c, fmaf(-yi, s, br1)); bi1 = fmaf(yr, s, fmaf(yi, c, bi1));
                cyc = -(cfg.fc[2] + 0.5 * cfg.fdc[2] * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &s, &c);
                ar2 = fmaf(xr, c, fmaf(-xi, s, ar2)); ai2 = fmaf(xr, s, fmaf(xi, c, ai2));
                br2 = fmaf(yr, c, fmaf(-yi, s, br2)); bi2 = fmaf(yr, s, fmaf(yi, c, bi2));
                cyc = -(cfg.fc[3] + 0.5 * cfg.fdc[3] * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &s, &c);
                ar3 = fmaf(xr, c, fmaf(-xi, s, ar3)); ai3 = fmaf(xr, s, fmaf(xi, c, ai3));
                br3 = fmaf(yr, c, fmaf(-yi, s, br3)); bi3 = fmaf(yr, s, fmaf(yi, c, bi3));
            }
        }
    }

    /* 3. Single-barrier fp32 warp-shuffle reduction for active requests (4 warps -> up to 16 floats) */
    float r00 = warp_sum_f32(ar0), r01 = warp_sum_f32(ai0), r02 = warp_sum_f32(br0), r03 = warp_sum_f32(bi0);
    float r10 = warp_sum_f32(ar1), r11 = warp_sum_f32(ai1), r12 = warp_sum_f32(br1), r13 = warp_sum_f32(bi1);
    float r20 = warp_sum_f32(ar2), r21 = warp_sum_f32(ai2), r22 = warp_sum_f32(br2), r23 = warp_sum_f32(bi2);
    float r30 = warp_sum_f32(ar3), r31 = warp_sum_f32(ai3), r32 = warp_sum_f32(br3), r33 = warp_sum_f32(bi3);
    if (lane == 0) {
        sh.red[warp][ 0] = r00; sh.red[warp][ 1] = r01; sh.red[warp][ 2] = r02; sh.red[warp][ 3] = r03;
        sh.red[warp][ 4] = r10; sh.red[warp][ 5] = r11; sh.red[warp][ 6] = r12; sh.red[warp][ 7] = r13;
        sh.red[warp][ 8] = r20; sh.red[warp][ 9] = r21; sh.red[warp][10] = r22; sh.red[warp][11] = r23;
        sh.red[warp][12] = r30; sh.red[warp][13] = r31; sh.red[warp][14] = r32; sh.red[warp][15] = r33;
    }
    __syncthreads();
    if (tid < cfg.B_eff * 4) {
        float sum = (sh.red[0][tid] + sh.red[1][tid]) + (sh.red[2][tid] + sh.red[3][tid]);
        int req_i = tid >> 2;
        int cmp_i = tid & 3;
        float *dst = acc4_out + (size_t)req_i * (size_t)(4 * mb) + (size_t)cmp_i * (size_t)mb + (size_t)q;
        if (gridDim.x == 1) *dst = sum; else atomicAdd(dst, sum);
    }

    /* 4. Optional fused last-block warp-local FFT + extract for B_eff requests (lfft in [16, 256]) */
    if (FUSED_FFT) {
        __shared__ int is_last;
        __syncthreads();
        if (tid == 0) {
            __threadfence();
            int done = atomicAdd(d_done_cnt, 1);
            is_last = (done == (int)(gridDim.x * gridDim.y) - 1) ? 1 : 0;
            if (is_last) *d_done_cnt = 0;
        }
        __syncthreads();
        if (!is_last) return;

        const int bi = warp;
        if (bi >= cfg.B_eff) return;
        const int lfft = ffft.lfft;
        const int log2L = ffft.log2L;
        const int halfL = lfft >> 1;
        const float *acc_bi = acc4_out + (size_t)bi * (size_t)(4 * mb);

        for (int idx = lane; idx < lfft; idx += 32) {
            int rev = (int)(__brev((unsigned int)idx) >> (32 - log2L));
            if (idx < (int)mb) {
                sh.fft.ar[bi][rev] = acc_bi[0 * mb + idx];
                sh.fft.ai[bi][rev] = acc_bi[1 * mb + idx];
                sh.fft.br[bi][rev] = acc_bi[2 * mb + idx];
                sh.fft.bi[bi][rev] = acc_bi[3 * mb + idx];
            } else {
                sh.fft.ar[bi][rev] = 0.0f; sh.fft.ai[bi][rev] = 0.0f;
                sh.fft.br[bi][rev] = 0.0f; sh.fft.bi[bi][rev] = 0.0f;
            }
        }
        __syncwarp();

        for (int stg = 0; stg < log2L; stg++) {
            int half = 1 << stg;
            int mask = half - 1;
            float inv_half = -1.0f / (float)half;
            float wr_c = 1.0f, wi_c = 0.0f;
            float wr_c2 = 1.0f, wi_c2 = 0.0f;
            if (stg == 1) {
                int j0 = lane & 1;
                wr_c = (j0 == 0) ? 1.0f : 0.0f;
                wi_c = (j0 == 0) ? 0.0f : -1.0f;
            } else if (stg == 2) {
                int j0 = lane & 3;
                const float s2 = 0.7071067811865475f;
                wr_c = (j0 == 0) ? 1.0f : (j0 == 1 ? s2 : (j0 == 2 ? 0.0f : -s2));
                wi_c = (j0 == 0) ? 0.0f : (j0 == 1 ? -s2 : (j0 == 2 ? -1.0f : -s2));
            } else if (stg <= 5) {
                sincospif((float)(lane & mask) * inv_half, &wi_c, &wr_c);
            } else if (stg == 6) {
                sincospif((float)lane * inv_half, &wi_c, &wr_c);
            } else if (stg == 7) {
                sincospif((float)lane * inv_half, &wi_c, &wr_c);
                sincospif((float)(lane + 32) * inv_half, &wi_c2, &wr_c2);
            }
            int m_iter = 0;
            for (int b = lane; b < halfL; b += 32, m_iter++) {
                int j = b & mask;
                int i0 = ((b >> stg) << (stg + 1)) | j;
                int i1 = i0 + half;
                float wr, wi;
                if (stg <= 5) {
                    wr = wr_c; wi = wi_c;
                } else if (stg == 6) {
                    if ((m_iter & 1) == 0) { wr = wr_c; wi = wi_c; }
                    else { wr = wi_c; wi = -wr_c; }
                } else {
                    int q4 = m_iter & 3;
                    if (q4 == 0) { wr = wr_c; wi = wi_c; }
                    else if (q4 == 1) { wr = wr_c2; wi = wi_c2; }
                    else if (q4 == 2) { wr = wi_c; wi = -wr_c; }
                    else { wr = wi_c2; wi = -wr_c2; }
                }
                float uar = sh.fft.ar[bi][i0], uai = sh.fft.ai[bi][i0];
                float var = sh.fft.ar[bi][i1], vai = sh.fft.ai[bi][i1];
                float tar = fmaf(var, wr, -vai * wi);
                float tai = fmaf(var, wi,  vai * wr);
                sh.fft.ar[bi][i0] = uar + tar; sh.fft.ai[bi][i0] = uai + tai;
                sh.fft.ar[bi][i1] = uar - tar; sh.fft.ai[bi][i1] = uai - tai;

                float ubr = sh.fft.br[bi][i0], ubi = sh.fft.bi[bi][i0];
                float vbr = sh.fft.br[bi][i1], vbi = sh.fft.bi[bi][i1];
                float tbr = fmaf(vbr, wr, -vbi * wi);
                float tbi = fmaf(vbr, wi,  vbi * wr);
                sh.fft.br[bi][i0] = ubr + tbr; sh.fft.bi[bi][i0] = ubi + tbi;
                sh.fft.br[bi][i1] = ubr - tbr; sh.fft.bi[bi][i1] = ubi - tbi;
            }
            __syncwarp();
        }

        const int64_t bin_lo = ffft.bin_lo[bi];
        const int64_t nb = ffft.bin_hi[bi] - bin_lo;
        const int64_t kc = ffft.k_center[bi];
        float *dst_row = ffft.dst_row[bi];
        const double inv_df_z = ffft.df / ffft.df_z;
        const double t_mid_fac = -ffft.df * (ffft.t_start + 0.5 * ffft.dt_box);
        for (int64_t idx_k = lane; idx_k < nb; idx_k += 32) {
            int64_t k = bin_lo + idx_k;
            int64_t dk = (int64_t)llround((double)(k - kc) * inv_df_z);
            int64_t fidx = dk & (int64_t)(lfft - 1);
            float far = sh.fft.ar[bi][fidx], fai = sh.fft.ai[bi][fidx];
            float fbr = sh.fft.br[bi][fidx], fbi = sh.fft.bi[bi][fidx];
            int64_t slot = (k - ffft.k0_s) + (int64_t)ffft.pad_bins;
            if (ffft.is_complex) {
                double cyc = (double)(k - kc) * t_mid_fac;
                cyc -= floor(cyc);
                float rrf, rif;
                sincospif(2.0f * (float)cyc, &rif, &rrf);
                ((float4 *)dst_row)[slot] = make_float4(
                    fmaf(far, rrf, -fai * rif),
                    fmaf(far, rif,  fai * rrf),
                    fmaf(fbr, rrf, -fbi * rif),
                    fmaf(fbr, rif,  fbi * rrf));
            } else {
                dst_row[slot] = ffft.fB * (far * far + fai * fai) + ffft.fA * (fbr * fbr + fbi * fbi) +
                                ffft.f2C * (far * fbr + fai * fbi);
            }
        }
    }
}

/* ---- shared-memory tiled B=1..16 QUADRATIC-PHASE (fddc == 0) boxcar demod for ALL (n_det, n_chan) & strides! ---
 * Loads each 256-sample tile of (bs_re, bs_im, bs_w, valid) into 4 KB smem ONCE, then 8 warps evaluate up to 16
 * requests in parallel (~36 regs/thread, 100% occupancy, up to 16x fewer HBM passes, zero alignment restriction). */
__global__ __launch_bounds__(256, 4)
void k_zoom_boxcar_fstat_smem_quad16(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                     const float *__restrict__ bs_w, const uint64_t *__restrict__ valid,
                                     int32_t n_det, int32_t n_chan, int64_t bs_stride,
                                     int64_t n_words, int64_t a, int64_t len, int64_t mb,
                                     vn_zoom_quad16_t cfg, float *__restrict__ acc4_out) {
    __shared__ float sh_ar[256], sh_ai[256], sh_br[256], sh_bi[256];

    const int64_t q = (int64_t)blockIdx.y;
    if (q >= mb) return;
    const int64_t s0 = (q * len) / mb;
    const int64_t s1 = ((q + 1) * len) / mb;
    const int64_t nq = s1 - s0;

    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int r0 = warp;
    const int r1 = warp + 8;
    const int act0 = (r0 < cfg.B_eff) ? 1 : 0;
    const int act1 = (r1 < cfg.B_eff) ? 1 : 0;

    const int64_t chunk_stride = (int64_t)gridDim.x * 256;
    const double dt = cfg.dt;
    const double dt32 = 32.0 * dt;
    const double dt16 = 16.0 * dt;
    const double dtS  = (double)chunk_stride * dt;
    const double dtS2 = 0.5 * dtS;

    float ar0 = 0.0f, ai0 = 0.0f, br0 = 0.0f, bi0 = 0.0f;
    float ar1 = 0.0f, ai1 = 0.0f, br1 = 0.0f, bi1 = 0.0f;
    float cr0 = 1.0f, ci0 = 0.0f, d32r0 = 1.0f, d32i0 = 0.0f, wjr0 = 1.0f, wji0 = 0.0f;
    float cr1 = 1.0f, ci1 = 0.0f, d32r1 = 1.0f, d32i1 = 0.0f, wjr1 = 1.0f, wji1 = 0.0f;

    const double fc0 = act0 ? cfg.fc[r0] : 0.0, fdc0 = act0 ? cfg.fdc[r0] : 0.0, fddc0 = act0 ? cfg.fddc[r0] : 0.0;
    const double fc1 = act1 ? cfg.fc[r1] : 0.0, fdc1 = act1 ? cfg.fdc[r1] : 0.0, fddc1 = act1 ? cfg.fddc[r1] : 0.0;
    const float wjjr0 = act0 ? cfg.wjj_r[r0] : 1.0f, wjji0 = act0 ? cfg.wjj_i[r0] : 0.0f;
    const float wd32r0 = act0 ? cfg.wd32_r[r0] : 1.0f, wd32i0 = act0 ? cfg.wd32_i[r0] : 0.0f;
    const float w32_2r0 = act0 ? cfg.w32_2_r[r0] : 1.0f, w32_2i0 = act0 ? cfg.w32_2_i[r0] : 0.0f;
    const float wjjr1 = act1 ? cfg.wjj_r[r1] : 1.0f, wjji1 = act1 ? cfg.wjj_i[r1] : 0.0f;
    const float wd32r1 = act1 ? cfg.wd32_r[r1] : 1.0f, wd32i1 = act1 ? cfg.wd32_i[r1] : 0.0f;
    const float w32_2r1 = act1 ? cfg.w32_2_r[r1] : 1.0f, w32_2i1 = act1 ? cfg.w32_2_i[r1] : 0.0f;
    const double dt32_sq_12 = (dt32 * dt32) * (1.0 / 12.0);
    const double dt32_sq = dt32 * dt32;

    int32_t step = 0;
    for (int64_t base = (int64_t)blockIdx.x * 256; base < nq; base += chunk_stride, step++) {
        int64_t idx = base + tid;
        float vx = 0.0f, vy = 0.0f, vz = 0.0f, vw = 0.0f;
        if (idx < nq) {
            int64_t j = a + s0 + idx;
            if (n_chan == 2 && n_det == 1) {
                if (!valid || z_bs_valid(valid, 0, n_words, j)) {
                    vx = __ldg(bs_re + j);
                    vy = __ldg(bs_im + j);
                    vz = __ldg(bs_re + bs_stride + j);
                    vw = __ldg(bs_im + bs_stride + j);
                }
            } else if (n_chan == 2) {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        vx += __ldg(bs_re + o0); vy += __ldg(bs_im + o0);
                        vz += __ldg(bs_re + o1); vw += __ldg(bs_im + o1);
                    }
                }
            } else {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)j;
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        vx = fmaf(aw, zr, vx); vy = fmaf(aw, zi, vy);
                        vz = fmaf(bw, zr, vz); vw = fmaf(bw, zi, vw);
                    }
                }
            }
        }
        sh_ar[tid] = vx; sh_ai[tid] = vy; sh_br[tid] = vz; sh_bi[tid] = vw;
        __syncthreads();

        if (act0) {
            float w2r0 = w32_2r0, w2i0 = w32_2i0;
            if (fddc0 != 0.0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc0 + (0.5 * fdc0 + (1.0 / 6.0) * fddc0 * t) * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci0, &cr0);
                double tm = t + dt16;
                double d32 = -(fc0 + fdc0 * tm + 0.5 * fddc0 * (tm * tm + dt32_sq_12)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i0, &d32r0);
                double d2 = -(fdc0 + fddc0 * (t + dt32)) * dt32_sq; d2 -= floor(d2);
                sincospif(2.0f * (float)d2, &w2i0, &w2r0);
            } else if ((step & 15) == 0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc0 + 0.5 * fdc0 * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci0, &cr0);
                double d32 = -(fc0 + fdc0 * (t + dt16)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i0, &d32r0);
                if (base + chunk_stride < nq) {
                    double dj = -(fc0 + fdc0 * (t + dtS2)) * dtS; dj -= floor(dj);
                    sincospif(2.0f * (float)dj, &wji0, &wjr0);
                }
            } else {
                float t_;
                t_ = fmaf(cr0, wjr0, -ci0 * wji0); ci0 = fmaf(cr0, wji0, ci0 * wjr0); cr0 = t_;
                t_ = fmaf(wjr0, wjjr0, -wji0 * wjji0); wji0 = fmaf(wjr0, wjji0, wji0 * wjjr0); wjr0 = t_;
                t_ = fmaf(d32r0, wd32r0, -d32i0 * wd32i0); d32i0 = fmaf(d32r0, wd32i0, d32i0 * wd32r0); d32r0 = t_;
            }
            float cr = cr0, ci = ci0, dr = d32r0, di = d32i0;
            #pragma unroll
            for (int k = 0; k < 8; k++) {
                int p = lane + (k << 5);
                float rx = sh_ar[p], ry = sh_ai[p], rz = sh_br[p], rw = sh_bi[p];
                ar0 = fmaf(rx, cr, fmaf(-ry, ci, ar0));
                ai0 = fmaf(rx, ci, fmaf( ry, cr, ai0));
                br0 = fmaf(rz, cr, fmaf(-rw, ci, br0));
                bi0 = fmaf(rz, ci, fmaf( rw, cr, bi0));
                if (k < 7) {
                    float t_;
                    t_ = fmaf(cr, dr, -ci * di); ci = fmaf(cr, di, ci * dr); cr = t_;
                    t_ = fmaf(dr, w2r0, -di * w2i0); di = fmaf(dr, w2i0, di * w2r0); dr = t_;
                }
            }
        }
        if (act1) {
            float w2r1 = w32_2r1, w2i1 = w32_2i1;
            if (fddc1 != 0.0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc1 + (0.5 * fdc1 + (1.0 / 6.0) * fddc1 * t) * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci1, &cr1);
                double tm = t + dt16;
                double d32 = -(fc1 + fdc1 * tm + 0.5 * fddc1 * (tm * tm + dt32_sq_12)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i1, &d32r1);
                double d2 = -(fdc1 + fddc1 * (t + dt32)) * dt32_sq; d2 -= floor(d2);
                sincospif(2.0f * (float)d2, &w2i1, &w2r1);
            } else if ((step & 15) == 0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc1 + 0.5 * fdc1 * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci1, &cr1);
                double d32 = -(fc1 + fdc1 * (t + dt16)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i1, &d32r1);
                if (base + chunk_stride < nq) {
                    double dj = -(fc1 + fdc1 * (t + dtS2)) * dtS; dj -= floor(dj);
                    sincospif(2.0f * (float)dj, &wji1, &wjr1);
                }
            } else {
                float t_;
                t_ = fmaf(cr1, wjr1, -ci1 * wji1); ci1 = fmaf(cr1, wji1, ci1 * wjr1); cr1 = t_;
                t_ = fmaf(wjr1, wjjr1, -wji1 * wjji1); wji1 = fmaf(wjr1, wjji1, wji1 * wjjr1); wjr1 = t_;
                t_ = fmaf(d32r1, wd32r1, -d32i1 * wd32i1); d32i1 = fmaf(d32r1, wd32i1, d32i1 * wd32r1); d32r1 = t_;
            }
            float cr = cr1, ci = ci1, dr = d32r1, di = d32i1;
            #pragma unroll
            for (int k = 0; k < 8; k++) {
                int p = lane + (k << 5);
                float rx = sh_ar[p], ry = sh_ai[p], rz = sh_br[p], rw = sh_bi[p];
                ar1 = fmaf(rx, cr, fmaf(-ry, ci, ar1));
                ai1 = fmaf(rx, ci, fmaf( ry, cr, ai1));
                br1 = fmaf(rz, cr, fmaf(-rw, ci, br1));
                bi1 = fmaf(rz, ci, fmaf( rw, cr, bi1));
                if (k < 7) {
                    float t_;
                    t_ = fmaf(cr, dr, -ci * di); ci = fmaf(cr, di, ci * dr); cr = t_;
                    t_ = fmaf(dr, w2r1, -di * w2i1); di = fmaf(dr, w2i1, di * w2r1); dr = t_;
                }
            }
        }
        __syncthreads();
    }

    if (act0) {
        ar0 = warp_sum_f32(ar0); ai0 = warp_sum_f32(ai0);
        br0 = warp_sum_f32(br0); bi0 = warp_sum_f32(bi0);
        if (lane == 0) {
            float *dst = acc4_out + (size_t)r0 * (size_t)(4 * mb);
            if (gridDim.x == 1) {
                dst[0 * mb + q] = ar0; dst[1 * mb + q] = ai0;
                dst[2 * mb + q] = br0; dst[3 * mb + q] = bi0;
            } else {
                atomicAdd(&dst[0 * mb + q], ar0); atomicAdd(&dst[1 * mb + q], ai0);
                atomicAdd(&dst[2 * mb + q], br0); atomicAdd(&dst[3 * mb + q], bi0);
            }
        }
    }
    if (act1) {
        ar1 = warp_sum_f32(ar1); ai1 = warp_sum_f32(ai1);
        br1 = warp_sum_f32(br1); bi1 = warp_sum_f32(bi1);
        if (lane == 0) {
            float *dst = acc4_out + (size_t)r1 * (size_t)(4 * mb);
            if (gridDim.x == 1) {
                dst[0 * mb + q] = ar1; dst[1 * mb + q] = ai1;
                dst[2 * mb + q] = br1; dst[3 * mb + q] = bi1;
            } else {
                atomicAdd(&dst[0 * mb + q], ar1); atomicAdd(&dst[1 * mb + q], ai1);
                atomicAdd(&dst[2 * mb + q], br1); atomicAdd(&dst[3 * mb + q], bi1);
            }
        }
    }
}

/* ---- Multi-group L2-shared quad16 boxcar (dim3(n_groups, chunks, mb)): all n_groups on the same (chunk, box)
 * launch concurrently on SMs and share the exact same bandseries slice in A100's 40 MB L2 cache! ----------------- */
__global__ __launch_bounds__(256, 4)
void k_zoom_boxcar_fstat_smem_quad16_multi(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                           const float *__restrict__ bs_w, const uint64_t *__restrict__ valid,
                                           int32_t n_det, int32_t n_chan, int64_t bs_stride,
                                           int64_t n_words, int64_t a, int64_t len, int64_t mb,
                                           const vn_zoom_quad16_t *__restrict__ cfgs, float *__restrict__ acc4_out) {
    __shared__ float sh_ar[256], sh_ai[256], sh_br[256], sh_bi[256];

    const int32_t grp = (int32_t)blockIdx.x;
    const int64_t q = (int64_t)blockIdx.z;
    if (q >= mb) return;
    const vn_zoom_quad16_t &cfg = cfgs[grp];
    const int64_t s0 = (q * len) / mb;
    const int64_t s1 = ((q + 1) * len) / mb;
    const int64_t nq = s1 - s0;

    const int tid = (int)threadIdx.x;
    const int warp = tid >> 5;
    const int lane = tid & 31;
    const int r0 = warp;
    const int r1 = warp + 8;
    const int act0 = (r0 < cfg.B_eff) ? 1 : 0;
    const int act1 = (r1 < cfg.B_eff) ? 1 : 0;

    const int64_t chunk_stride = (int64_t)gridDim.y * 256;
    const double dt = cfg.dt;
    const double dt32 = 32.0 * dt;
    const double dt16 = 16.0 * dt;
    const double dtS  = (double)chunk_stride * dt;
    const double dtS2 = 0.5 * dtS;
    const double dt32_sq_12 = (dt32 * dt32) * (1.0 / 12.0);
    const double dt32_sq = dt32 * dt32;

    float ar0 = 0.0f, ai0 = 0.0f, br0 = 0.0f, bi0 = 0.0f;
    float ar1 = 0.0f, ai1 = 0.0f, br1 = 0.0f, bi1 = 0.0f;
    float cr0 = 1.0f, ci0 = 0.0f, d32r0 = 1.0f, d32i0 = 0.0f, wjr0 = 1.0f, wji0 = 0.0f;
    float cr1 = 1.0f, ci1 = 0.0f, d32r1 = 1.0f, d32i1 = 0.0f, wjr1 = 1.0f, wji1 = 0.0f;

    const double fc0 = act0 ? cfg.fc[r0] : 0.0, fdc0 = act0 ? cfg.fdc[r0] : 0.0, fddc0 = act0 ? cfg.fddc[r0] : 0.0;
    const double fc1 = act1 ? cfg.fc[r1] : 0.0, fdc1 = act1 ? cfg.fdc[r1] : 0.0, fddc1 = act1 ? cfg.fddc[r1] : 0.0;
    const float wjjr0 = act0 ? cfg.wjj_r[r0] : 1.0f, wjji0 = act0 ? cfg.wjj_i[r0] : 0.0f;
    const float wd32r0 = act0 ? cfg.wd32_r[r0] : 1.0f, wd32i0 = act0 ? cfg.wd32_i[r0] : 0.0f;
    const float w32_2r0 = act0 ? cfg.w32_2_r[r0] : 1.0f, w32_2i0 = act0 ? cfg.w32_2_i[r0] : 0.0f;
    const float wjjr1 = act1 ? cfg.wjj_r[r1] : 1.0f, wjji1 = act1 ? cfg.wjj_i[r1] : 0.0f;
    const float wd32r1 = act1 ? cfg.wd32_r[r1] : 1.0f, wd32i1 = act1 ? cfg.wd32_i[r1] : 0.0f;
    const float w32_2r1 = act1 ? cfg.w32_2_r[r1] : 1.0f, w32_2i1 = act1 ? cfg.w32_2_i[r1] : 0.0f;

    int32_t step = 0;
    for (int64_t base = (int64_t)blockIdx.y * 256; base < nq; base += chunk_stride, step++) {
        int64_t idx = base + tid;
        float vx = 0.0f, vy = 0.0f, vz = 0.0f, vw = 0.0f;
        if (idx < nq) {
            int64_t j = a + s0 + idx;
            if (n_chan == 2 && n_det == 1) {
                if (!valid || z_bs_valid(valid, 0, n_words, j)) {
                    vx = __ldg(bs_re + j); vy = __ldg(bs_im + j);
                    vz = __ldg(bs_re + bs_stride + j); vw = __ldg(bs_im + bs_stride + j);
                }
            } else if (n_chan == 2) {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        vx += __ldg(bs_re + o0); vy += __ldg(bs_im + o0);
                        vz += __ldg(bs_re + o1); vw += __ldg(bs_im + o1);
                    }
                }
            } else {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)j;
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        vx = fmaf(aw, zr, vx); vy = fmaf(aw, zi, vy);
                        vz = fmaf(bw, zr, vz); vw = fmaf(bw, zi, vw);
                    }
                }
            }
        }
        sh_ar[tid] = vx; sh_ai[tid] = vy; sh_br[tid] = vz; sh_bi[tid] = vw;
        __syncthreads();

        if (act0) {
            float w2r0 = w32_2r0, w2i0 = w32_2i0;
            if (fddc0 != 0.0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc0 + (0.5 * fdc0 + (1.0 / 6.0) * fddc0 * t) * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci0, &cr0);
                double tm = t + dt16;
                double d32 = -(fc0 + fdc0 * tm + 0.5 * fddc0 * (tm * tm + dt32_sq_12)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i0, &d32r0);
                double d2 = -(fdc0 + fddc0 * (t + dt32)) * dt32_sq; d2 -= floor(d2);
                sincospif(2.0f * (float)d2, &w2i0, &w2r0);
            } else if ((step & 15) == 0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc0 + 0.5 * fdc0 * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci0, &cr0);
                double d32 = -(fc0 + fdc0 * (t + dt16)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i0, &d32r0);
                if (base + chunk_stride < nq) {
                    double dj = -(fc0 + fdc0 * (t + dtS2)) * dtS; dj -= floor(dj);
                    sincospif(2.0f * (float)dj, &wji0, &wjr0);
                }
            } else {
                float t_;
                t_ = fmaf(cr0, wjr0, -ci0 * wji0); ci0 = fmaf(cr0, wji0, ci0 * wjr0); cr0 = t_;
                t_ = fmaf(wjr0, wjjr0, -wji0 * wjji0); wji0 = fmaf(wjr0, wjji0, wji0 * wjjr0); wjr0 = t_;
                t_ = fmaf(d32r0, wd32r0, -d32i0 * wd32i0); d32i0 = fmaf(d32r0, wd32i0, d32i0 * wd32r0); d32r0 = t_;
            }
            float cr = cr0, ci = ci0, dr = d32r0, di = d32i0;
            #pragma unroll
            for (int k = 0; k < 8; k++) {
                int p = lane + (k << 5);
                float rx = sh_ar[p], ry = sh_ai[p], rz = sh_br[p], rw = sh_bi[p];
                ar0 = fmaf(rx, cr, fmaf(-ry, ci, ar0));
                ai0 = fmaf(rx, ci, fmaf( ry, cr, ai0));
                br0 = fmaf(rz, cr, fmaf(-rw, ci, br0));
                bi0 = fmaf(rz, ci, fmaf( rw, cr, bi0));
                if (k < 7) {
                    float t_;
                    t_ = fmaf(cr, dr, -ci * di); ci = fmaf(cr, di, ci * dr); cr = t_;
                    t_ = fmaf(dr, w2r0, -di * w2i0); di = fmaf(dr, w2i0, di * w2r0); dr = t_;
                }
            }
        }
        if (act1) {
            float w2r1 = w32_2r1, w2i1 = w32_2i1;
            if (fddc1 != 0.0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc1 + (0.5 * fdc1 + (1.0 / 6.0) * fddc1 * t) * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci1, &cr1);
                double tm = t + dt16;
                double d32 = -(fc1 + fdc1 * tm + 0.5 * fddc1 * (tm * tm + dt32_sq_12)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i1, &d32r1);
                double d2 = -(fdc1 + fddc1 * (t + dt32)) * dt32_sq; d2 -= floor(d2);
                sincospif(2.0f * (float)d2, &w2i1, &w2r1);
            } else if ((step & 15) == 0) {
                double t = cfg.t_start + (double)(s0 + base + lane) * dt;
                double cyc = -(fc1 + 0.5 * fdc1 * t) * t; cyc -= floor(cyc);
                sincospif(2.0f * (float)cyc, &ci1, &cr1);
                double d32 = -(fc1 + fdc1 * (t + dt16)) * dt32; d32 -= floor(d32);
                sincospif(2.0f * (float)d32, &d32i1, &d32r1);
                if (base + chunk_stride < nq) {
                    double dj = -(fc1 + fdc1 * (t + dtS2)) * dtS; dj -= floor(dj);
                    sincospif(2.0f * (float)dj, &wji1, &wjr1);
                }
            } else {
                float t_;
                t_ = fmaf(cr1, wjr1, -ci1 * wji1); ci1 = fmaf(cr1, wji1, ci1 * wjr1); cr1 = t_;
                t_ = fmaf(wjr1, wjjr1, -wji1 * wjji1); wji1 = fmaf(wjr1, wjji1, wji1 * wjjr1); wjr1 = t_;
                t_ = fmaf(d32r1, wd32r1, -d32i1 * wd32i1); d32i1 = fmaf(d32r1, wd32i1, d32i1 * wd32r1); d32r1 = t_;
            }
            float cr = cr1, ci = ci1, dr = d32r1, di = d32i1;
            #pragma unroll
            for (int k = 0; k < 8; k++) {
                int p = lane + (k << 5);
                float rx = sh_ar[p], ry = sh_ai[p], rz = sh_br[p], rw = sh_bi[p];
                ar1 = fmaf(rx, cr, fmaf(-ry, ci, ar1));
                ai1 = fmaf(rx, ci, fmaf( ry, cr, ai1));
                br1 = fmaf(rz, cr, fmaf(-rw, ci, br1));
                bi1 = fmaf(rz, ci, fmaf( rw, cr, bi1));
                if (k < 7) {
                    float t_;
                    t_ = fmaf(cr, dr, -ci * di); ci = fmaf(cr, di, ci * dr); cr = t_;
                    t_ = fmaf(dr, w2r1, -di * w2i1); di = fmaf(dr, w2i1, di * w2r1); dr = t_;
                }
            }
        }
        __syncthreads();
    }

    const size_t base_req = (size_t)grp * 16u;
    if (act0) {
        ar0 = warp_sum_f32(ar0); ai0 = warp_sum_f32(ai0);
        br0 = warp_sum_f32(br0); bi0 = warp_sum_f32(bi0);
        if (lane == 0) {
            float *dst = acc4_out + (base_req + (size_t)r0) * (size_t)(4 * mb);
            if (gridDim.y == 1) {
                dst[0 * mb + q] = ar0; dst[1 * mb + q] = ai0;
                dst[2 * mb + q] = br0; dst[3 * mb + q] = bi0;
            } else {
                atomicAdd(&dst[0 * mb + q], ar0); atomicAdd(&dst[1 * mb + q], ai0);
                atomicAdd(&dst[2 * mb + q], br0); atomicAdd(&dst[3 * mb + q], bi0);
            }
        }
    }
    if (act1) {
        ar1 = warp_sum_f32(ar1); ai1 = warp_sum_f32(ai1);
        br1 = warp_sum_f32(br1); bi1 = warp_sum_f32(bi1);
        if (lane == 0) {
            float *dst = acc4_out + (base_req + (size_t)r1) * (size_t)(4 * mb);
            if (gridDim.y == 1) {
                dst[0 * mb + q] = ar1; dst[1 * mb + q] = ai1;
                dst[2 * mb + q] = br1; dst[3 * mb + q] = bi1;
            } else {
                atomicAdd(&dst[0 * mb + q], ar1); atomicAdd(&dst[1 * mb + q], ai1);
                atomicAdd(&dst[2 * mb + q], br1); atomicAdd(&dst[3 * mb + q], bi1);
            }
        }
    }
}

__global__ void k_zoom_fft_extract_smem_f32_multi(const float *__restrict__ acc4_all, int32_t B, int32_t mb,
                                                  int32_t lfft, int32_t log2L, int64_t k0_s, int32_t pad_bins,
                                                  double df, double df_z, double t_start, double dt_box,
                                                  int32_t is_complex, float fA, float fB, float f2C,
                                                  const vn_zoom_ext_one_t *__restrict__ exts) {
    __shared__ float sa_r[1024], sa_i[1024], sb_r[1024], sb_i[1024];
    const int32_t bi = (int32_t)blockIdx.x;
    if (bi >= B) return;
    const int tid = (int)threadIdx.x;
    const int halfL = lfft >> 1;
    const float *acc4 = acc4_all + (size_t)bi * (size_t)(4 * mb);

    for (int idx = tid; idx < lfft; idx += blockDim.x) {
        int rev = (int)(__brev((unsigned int)idx) >> (32 - log2L));
        if (idx < mb) {
            sa_r[rev] = acc4[0 * mb + idx];
            sa_i[rev] = acc4[1 * mb + idx];
            sb_r[rev] = acc4[2 * mb + idx];
            sb_i[rev] = acc4[3 * mb + idx];
        } else {
            sa_r[rev] = 0.0f; sa_i[rev] = 0.0f;
            sb_r[rev] = 0.0f; sb_i[rev] = 0.0f;
        }
    }
    __syncthreads();

    for (int stg = 0; stg < log2L; stg++) {
        int half = 1 << stg;
        int mask = half - 1;
        if (tid < halfL) {
            int j = tid & mask;
            int i0 = ((tid >> stg) << (stg + 1)) | j;
            int i1 = i0 + half;
            float wi, wr;
            sincospif(-(float)j / (float)half, &wi, &wr);
            float uar = sa_r[i0], uai = sa_i[i0];
            float var = sa_r[i1], vai = sa_i[i1];
            float tar = fmaf(var, wr, -vai * wi);
            float tai = fmaf(var, wi,  vai * wr);
            sa_r[i0] = uar + tar; sa_i[i0] = uai + tai;
            sa_r[i1] = uar - tar; sa_i[i1] = uai - tai;

            float ubr = sb_r[i0], ubi = sb_i[i0];
            float vbr = sb_r[i1], vbi = sb_i[i1];
            float tbr = fmaf(vbr, wr, -vbi * wi);
            float tbi = fmaf(vbr, wi,  vbi * wr);
            sb_r[i0] = ubr + tbr; sb_i[i0] = ubi + tbi;
            sb_r[i1] = ubr - tbr; sb_i[i1] = ubi - tbi;
        }
        __syncthreads();
    }

    const vn_zoom_ext_one_t ex = exts[bi];
    int64_t bin_lo = ex.bin_lo;
    int64_t nb = ex.bin_hi - bin_lo;
    int64_t kc = ex.k_center;
    float *dst_row = ex.dst_row;
    for (int64_t idx_k = tid; idx_k < nb; idx_k += blockDim.x) {
        int64_t k = bin_lo + idx_k;
        int64_t dk = (int64_t)llround(((double)(k - kc) * df) / df_z);
        int64_t fidx = dk & (int64_t)(lfft - 1);
        float far = sa_r[fidx], fai = sa_i[fidx];
        float fbr = sb_r[fidx], fbi = sb_i[fidx];
        int64_t slot = (k - k0_s) + (int64_t)pad_bins;
        if (is_complex) {
            double cyc = -(double)(k - kc) * df * (t_start + 0.5 * dt_box);
            cyc -= floor(cyc);
            float rrf, rif;
            sincospif(2.0f * (float)cyc, &rif, &rrf);
            ((float4 *)dst_row)[slot] = make_float4(
                fmaf(far, rrf, -fai * rif),
                fmaf(far, rif,  fai * rrf),
                fmaf(fbr, rrf, -fbi * rif),
                fmaf(fbr, rif,  fbi * rrf));
        } else {
            dst_row[slot] = fB * (far * far + fai * fai) + fA * (fbr * fbr + fbi * fbi) +
                            f2C * (far * fbr + fai * fbi);
        }
    }
}

/* ---- float-acc4 wrapper for k_zoom_fft_extract_smem / k_zoom_pack_fstat when using float d_acc4 ----------------- */
__global__ void k_zoom_fft_extract_smem_f32_16(const float *__restrict__ acc4_all, int32_t B, int32_t mb,
                                               int32_t lfft, int32_t log2L, int64_t k0_s, int32_t pad_bins,
                                               double df, double df_z, double t_start, double dt_box,
                                               int32_t is_complex, float fA, float fB, float f2C,
                                               vn_zoom_ext16_t ext) {
    __shared__ float sa_r[1024], sa_i[1024], sb_r[1024], sb_i[1024];
    const int32_t bi = (int32_t)blockIdx.x;
    if (bi >= B) return;
    const int tid = (int)threadIdx.x;
    const int halfL = lfft >> 1;
    const float *acc4 = acc4_all + (size_t)bi * (size_t)(4 * mb);

    for (int idx = tid; idx < lfft; idx += blockDim.x) {
        int rev = (int)(__brev((unsigned int)idx) >> (32 - log2L));
        if (idx < mb) {
            sa_r[rev] = acc4[0 * mb + idx];
            sa_i[rev] = acc4[1 * mb + idx];
            sb_r[rev] = acc4[2 * mb + idx];
            sb_i[rev] = acc4[3 * mb + idx];
        } else {
            sa_r[rev] = 0.0f; sa_i[rev] = 0.0f;
            sb_r[rev] = 0.0f; sb_i[rev] = 0.0f;
        }
    }
    __syncthreads();

    for (int stg = 0; stg < log2L; stg++) {
        int half = 1 << stg;
        int mask = half - 1;
        if (tid < halfL) {
            int j = tid & mask;
            int i0 = ((tid >> stg) << (stg + 1)) | j;
            int i1 = i0 + half;
            float wi, wr;
            sincospif(-(float)j / (float)half, &wi, &wr);
            float uar = sa_r[i0], uai = sa_i[i0];
            float var = sa_r[i1], vai = sa_i[i1];
            float tar = fmaf(var, wr, -vai * wi);
            float tai = fmaf(var, wi,  vai * wr);
            sa_r[i0] = uar + tar; sa_i[i0] = uai + tai;
            sa_r[i1] = uar - tar; sa_i[i1] = uai - tai;

            float ubr = sb_r[i0], ubi = sb_i[i0];
            float vbr = sb_r[i1], vbi = sb_i[i1];
            float tbr = fmaf(vbr, wr, -vbi * wi);
            float tbi = fmaf(vbr, wi,  vbi * wr);
            sb_r[i0] = ubr + tbr; sb_i[i0] = ubi + tbi;
            sb_r[i1] = ubr - tbr; sb_i[i1] = ubi - tbi;
        }
        __syncthreads();
    }

    int64_t bin_lo = ext.bin_lo[bi];
    int64_t nb = ext.bin_hi[bi] - bin_lo;
    int64_t kc = ext.k_center[bi];
    float *dst_row = ext.dst_row[bi];
    for (int64_t idx_k = tid; idx_k < nb; idx_k += blockDim.x) {
        int64_t k = bin_lo + idx_k;
        int64_t dk = (int64_t)llround(((double)(k - kc) * df) / df_z);
        int64_t fidx = dk & (int64_t)(lfft - 1);
        float far = sa_r[fidx], fai = sa_i[fidx];
        float fbr = sb_r[fidx], fbi = sb_i[fidx];
        int64_t slot = (k - k0_s) + (int64_t)pad_bins;
        if (is_complex) {
            double cyc = -(double)(k - kc) * df * (t_start + 0.5 * dt_box);
            cyc -= floor(cyc);
            float rrf, rif;
            sincospif(2.0f * (float)cyc, &rif, &rrf);
            ((float4 *)dst_row)[slot] = make_float4(
                fmaf(far, rrf, -fai * rif),
                fmaf(far, rif,  fai * rrf),
                fmaf(fbr, rrf, -fbi * rif),
                fmaf(fbr, rif,  fbi * rrf));
        } else {
            dst_row[slot] = fB * (far * far + fai * fai) + fA * (fbr * fbr + fbi * fbi) +
                            f2C * (far * fbr + fai * fbi);
        }
    }
}

__global__ void k_zoom_fft_extract_smem_f32(const float *__restrict__ acc4_all, int32_t B, int32_t mb,
                                            int32_t lfft, int32_t log2L, int64_t k0_s, int32_t pad_bins,
                                            double df, double df_z, double t_start, double dt_box,
                                            int32_t is_complex, float fA, float fB, float f2C,
                                            vn_zoom_ext4_t ext) {
    __shared__ float sa_r[1024], sa_i[1024], sb_r[1024], sb_i[1024];
    const int32_t bi = (int32_t)blockIdx.x;
    if (bi >= B) return;
    const int tid = (int)threadIdx.x;
    const int halfL = lfft >> 1;
    const float *acc4 = acc4_all + (size_t)bi * (size_t)(4 * mb);

    for (int idx = tid; idx < lfft; idx += blockDim.x) {
        int rev = (int)(__brev((unsigned int)idx) >> (32 - log2L));
        if (idx < mb) {
            sa_r[rev] = acc4[0 * mb + idx];
            sa_i[rev] = acc4[1 * mb + idx];
            sb_r[rev] = acc4[2 * mb + idx];
            sb_i[rev] = acc4[3 * mb + idx];
        } else {
            sa_r[rev] = 0.0f; sa_i[rev] = 0.0f;
            sb_r[rev] = 0.0f; sb_i[rev] = 0.0f;
        }
    }
    __syncthreads();

    for (int stg = 0; stg < log2L; stg++) {
        int half = 1 << stg;
        int mask = half - 1;
        if (tid < halfL) {
            int j = tid & mask;
            int i0 = ((tid >> stg) << (stg + 1)) | j;
            int i1 = i0 + half;
            float wi, wr;
            sincospif(-(float)j / (float)half, &wi, &wr);
            float uar = sa_r[i0], uai = sa_i[i0];
            float var = sa_r[i1], vai = sa_i[i1];
            float tar = fmaf(var, wr, -vai * wi);
            float tai = fmaf(var, wi,  vai * wr);
            sa_r[i0] = uar + tar; sa_i[i0] = uai + tai;
            sa_r[i1] = uar - tar; sa_i[i1] = uai - tai;

            float ubr = sb_r[i0], ubi = sb_i[i0];
            float vbr = sb_r[i1], vbi = sb_i[i1];
            float tbr = fmaf(vbr, wr, -vbi * wi);
            float tbi = fmaf(vbr, wi,  vbi * wr);
            sb_r[i0] = ubr + tbr; sb_i[i0] = ubi + tbi;
            sb_r[i1] = ubr - tbr; sb_i[i1] = ubi - tbi;
        }
        __syncthreads();
    }

    int64_t bin_lo = ext.bin_lo[bi];
    int64_t nb = ext.bin_hi[bi] - bin_lo;
    int64_t kc = ext.k_center[bi];
    float *dst_row = ext.dst_row[bi];
    for (int64_t idx_k = tid; idx_k < nb; idx_k += blockDim.x) {
        int64_t k = bin_lo + idx_k;
        int64_t dk = (int64_t)llround(((double)(k - kc) * df) / df_z);
        int64_t fidx = dk & (int64_t)(lfft - 1);
        float far = sa_r[fidx], fai = sa_i[fidx];
        float fbr = sb_r[fidx], fbi = sb_i[fidx];
        int64_t slot = (k - k0_s) + (int64_t)pad_bins;
        if (is_complex) {
            double cyc = -(double)(k - kc) * df * (t_start + 0.5 * dt_box);
            cyc -= floor(cyc);
            float rrf, rif;
            sincospif(2.0f * (float)cyc, &rif, &rrf);
            ((float4 *)dst_row)[slot] = make_float4(
                fmaf(far, rrf, -fai * rif),
                fmaf(far, rif,  fai * rrf),
                fmaf(fbr, rrf, -fbi * rif),
                fmaf(fbr, rif,  fbi * rrf));
        } else {
            dst_row[slot] = fB * (far * far + fai * fai) + fA * (fbr * fbr + fbi * fbi) +
                            f2C * (far * fbr + fai * fbi);
        }
    }
}

__global__ void k_zoom_pack_fstat_f32(const float *__restrict__ acc4, int64_t mb, int64_t lfft,
                                      cufftComplex *__restrict__ fft_buf) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= lfft) return;
    if (q < mb) {
        fft_buf[q]        = make_float2(acc4[0 * mb + q], acc4[1 * mb + q]);
        fft_buf[lfft + q] = make_float2(acc4[2 * mb + q], acc4[3 * mb + q]);
    } else {
        fft_buf[q]        = make_float2(0.0f, 0.0f);
        fft_buf[lfft + q] = make_float2(0.0f, 0.0f);
    }
}

/* ---- bank-conflict-free SoA shared-memory B=4 fallback (multi-det or valid mask or unaligned stride) ------------ */
__global__ __launch_bounds__(256, 4)
void k_zoom_boxcar_fstat_b4(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                            const float *__restrict__ bs_w, const uint64_t *__restrict__ valid,
                            int32_t n_det, int32_t n_chan, int64_t bs_stride,
                            int64_t n_words, int64_t a, int64_t len, int64_t mb,
                            vn_zoom_batch4_t cfg, double *__restrict__ acc4_out) {
    __shared__ float sh_ar[256], sh_ai[256], sh_br[256], sh_bi[256];
    __shared__ double sh_red[8][4];

    const int64_t q = (int64_t)blockIdx.y;
    if (q >= mb) return;
    const int64_t s0 = (q * len) / mb;
    const int64_t s1 = ((q + 1) * len) / mb;
    const int64_t nq = s1 - s0;

    const int tid = (int)threadIdx.x;
    const int r = tid >> 6;
    const int sub = tid & 63;
    const int warp = tid >> 5;
    const int lane = tid & 31;

    const int64_t chunk_stride = (int64_t)gridDim.x * 256;
    const float u32_to_2 = 4.6566128730773926e-10f;

    const uint64_t dph_r = cfg.dph[r];
    const uint64_t dph_64 = 64ULL * dph_r;
    const uint64_t dph_blk = (uint64_t)chunk_stride * dph_r;
    float dr64, di64, drb, dib;
    sincospif((float)(uint32_t)(dph_64 >> 32) * u32_to_2, &di64, &dr64);
    sincospif((float)(uint32_t)(dph_blk >> 32) * u32_to_2, &dib, &drb);

    uint64_t ph_b = cfg.ph0[r] + (uint64_t)(s0 + (int64_t)blockIdx.x * 256 + (int64_t)sub) * dph_r;
    float cr_b = 1.0f, ci_b = 0.0f;
    float ar = 0.0f, ai = 0.0f, br = 0.0f, bi = 0.0f;

    int32_t step = 0;
    for (int64_t base = (int64_t)blockIdx.x * 256; base < nq; base += chunk_stride, step++) {
        int64_t idx = base + tid;
        float vx = 0.0f, vy = 0.0f, vz = 0.0f, vw = 0.0f;
        if (idx < nq) {
            int64_t j = a + s0 + idx;
            if (n_chan == 2 && n_det == 1) {
                if (!valid || z_bs_valid(valid, 0, n_words, j)) {
                    vx = __ldg(bs_re + j);
                    vy = __ldg(bs_im + j);
                    vz = __ldg(bs_re + bs_stride + j);
                    vw = __ldg(bs_im + bs_stride + j);
                }
            } else if (n_chan == 2) {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        vx += __ldg(bs_re + o0); vy += __ldg(bs_im + o0);
                        vz += __ldg(bs_re + o1); vw += __ldg(bs_im + o1);
                    }
                }
            } else {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)j;
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        vx = fmaf(aw, zr, vx); vy = fmaf(aw, zi, vy);
                        vz = fmaf(bw, zr, vz); vw = fmaf(bw, zi, vw);
                    }
                }
            }
        }
        sh_ar[tid] = vx; sh_ai[tid] = vy; sh_br[tid] = vz; sh_bi[tid] = vw;
        __syncthreads();

        if ((step & 63) == 0) {
            sincospif((float)(uint32_t)(ph_b >> 32) * u32_to_2, &ci_b, &cr_b);
        } else {
            float ncr = fmaf(cr_b, drb, -ci_b * dib);
            ci_b = fmaf(cr_b, dib, ci_b * drb);
            cr_b = ncr;
        }
        ph_b += dph_blk;

        float cr = cr_b, ci = ci_b;
        #pragma unroll
        for (int m = 0; m < 4; m++) {
            int p = sub + m * 64;
            float rx = sh_ar[p], ry = sh_ai[p], rz = sh_br[p], rw = sh_bi[p];
            ar = fmaf(rx, cr, fmaf(-ry, ci, ar));
            ai = fmaf(rx, ci, fmaf( ry, cr, ai));
            br = fmaf(rz, cr, fmaf(-rw, ci, br));
            bi = fmaf(rz, ci, fmaf( rw, cr, bi));
            if (m < 3) {
                float ncr = fmaf(cr, dr64, -ci * di64);
                ci = fmaf(cr, di64, ci * dr64);
                cr = ncr;
            }
        }
        __syncthreads();
    }

    double dar = warp_sum_f64((double)ar);
    double dai = warp_sum_f64((double)ai);
    double dbr = warp_sum_f64((double)br);
    double dbi = warp_sum_f64((double)bi);
    if (lane == 0) {
        sh_red[warp][0] = dar;
        sh_red[warp][1] = dai;
        sh_red[warp][2] = dbr;
        sh_red[warp][3] = dbi;
    }
    __syncthreads();
    if (tid < 4) {
        double s0v = sh_red[2 * tid][0] + sh_red[2 * tid + 1][0];
        double s1v = sh_red[2 * tid][1] + sh_red[2 * tid + 1][1];
        double s2v = sh_red[2 * tid][2] + sh_red[2 * tid + 1][2];
        double s3v = sh_red[2 * tid][3] + sh_red[2 * tid + 1][3];
        double *dst = acc4_out + (size_t)tid * (size_t)(4 * mb);
        if (gridDim.x == 1) {
            dst[0 * mb + q] = s0v;
            dst[1 * mb + q] = s1v;
            dst[2 * mb + q] = s2v;
            dst[3 * mb + q] = s3v;
        } else {
            atomicAdd(&dst[0 * mb + q], s0v);
            atomicAdd(&dst[1 * mb + q], s1v);
            atomicAdd(&dst[2 * mb + q], s2v);
            atomicAdd(&dst[3 * mb + q], s3v);
        }
    }
}

/* ---- fused 1-launch in-smem radix-2 FFT + extract for power-of-2 lfft in [16, 1024] (B=1..4 blocks!) ------------ */
__global__ void k_zoom_fft_extract_smem(const double *__restrict__ acc4_all, int32_t B, int32_t mb,
                                        int32_t lfft, int32_t log2L, int64_t k0_s, int32_t pad_bins,
                                        double df, double df_z, double t_start, double dt_box,
                                        int32_t is_complex, float fA, float fB, float f2C,
                                        vn_zoom_ext4_t ext) {
    __shared__ float sa_r[1024], sa_i[1024], sb_r[1024], sb_i[1024];
    const int32_t bi = (int32_t)blockIdx.x;
    if (bi >= B) return;
    const int tid = (int)threadIdx.x;
    const int halfL = lfft >> 1;
    const double *acc4 = acc4_all + (size_t)bi * (size_t)(4 * mb);

    /* 1. Load & zero-pad directly into bit-reversed shared memory slots */
    for (int idx = tid; idx < lfft; idx += blockDim.x) {
        int rev = (int)(__brev((unsigned int)idx) >> (32 - log2L));
        if (idx < mb) {
            sa_r[rev] = (float)acc4[0 * mb + idx];
            sa_i[rev] = (float)acc4[1 * mb + idx];
            sb_r[rev] = (float)acc4[2 * mb + idx];
            sb_i[rev] = (float)acc4[3 * mb + idx];
        } else {
            sa_r[rev] = 0.0f; sa_i[rev] = 0.0f;
            sb_r[rev] = 0.0f; sb_i[rev] = 0.0f;
        }
    }
    __syncthreads();

    /* 2. Iterative radix-2 Cooley-Tukey forward FFT on both Fa and Fb */
    for (int half = 1; half < lfft; half <<= 1) {
        if (tid < halfL) {
            int grp = tid / half;
            int j = tid & (half - 1);
            int i0 = grp * (half << 1) + j;
            int i1 = i0 + half;
            float wi, wr;
            sincospif(-(float)j / (float)half, &wi, &wr);

            float uar = sa_r[i0], uai = sa_i[i0];
            float var = sa_r[i1], vai = sa_i[i1];
            float tar = fmaf(var, wr, -vai * wi);
            float tai = fmaf(var, wi,  vai * wr);
            sa_r[i0] = uar + tar; sa_i[i0] = uai + tai;
            sa_r[i1] = uar - tar; sa_i[i1] = uai - tai;

            float ubr = sb_r[i0], ubi = sb_i[i0];
            float vbr = sb_r[i1], vbi = sb_i[i1];
            float tbr = fmaf(vbr, wr, -vbi * wi);
            float tbi = fmaf(vbr, wi,  vbi * wr);
            sb_r[i0] = ubr + tbr; sb_i[i0] = ubi + tbi;
            sb_r[i1] = ubr - tbr; sb_i[i1] = ubi - tbi;
        }
        __syncthreads();
    }

    /* 3. Fused midpoint-phase complex or 2F power extraction */
    int64_t bin_lo = ext.bin_lo[bi];
    int64_t nb = ext.bin_hi[bi] - bin_lo;
    int64_t kc = ext.k_center[bi];
    float *dst_row = ext.dst_row[bi];
    for (int64_t idx_k = tid; idx_k < nb; idx_k += blockDim.x) {
        int64_t k = bin_lo + idx_k;
        int64_t dk = (int64_t)llround(((double)(k - kc) * df) / df_z);
        int64_t fidx = dk % (int64_t)lfft;
        if (fidx < 0) fidx += lfft;
        float far = sa_r[fidx], fai = sa_i[fidx];
        float fbr = sb_r[fidx], fbi = sb_i[fidx];
        int64_t slot = (k - k0_s) + (int64_t)pad_bins;
        if (is_complex) {
            double cyc = -(double)(k - kc) * df * (t_start + 0.5 * dt_box);
            cyc -= floor(cyc);
            float rrf, rif;
            sincospif(2.0f * (float)cyc, &rif, &rrf);
            float *dst4 = dst_row + (size_t)slot * 4u;
            dst4[0] = fmaf(far, rrf, -fai * rif);
            dst4[1] = fmaf(far, rif,  fai * rrf);
            dst4[2] = fmaf(fbr, rrf, -fbi * rif);
            dst4[3] = fmaf(fbr, rif,  fbi * rrf);
        } else {
            dst_row[slot] = fB * (far * far + fai * fai) + fA * (fbr * fbr + fbi * fbi) +
                            f2C * (far * fbr + fai * fbi);
        }
    }
}

/* ---- F-stat boxcar demodulation (narrow mb: multi-block per boxcar; zero fp64 in inner loop when fdc==fddc==0!) -- */
__global__ void k_zoom_boxcar_fstat(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                    const float *__restrict__ bs_w, const uint64_t *__restrict__ valid,
                                    int32_t n_det, int32_t n_chan, int64_t bs_stride,
                                    int64_t n_words, int64_t a, int64_t len, int64_t mb,
                                    double t_start, double dt, double f_center, double fdc, double fddc,
                                    int32_t linear_phase, uint64_t ph0_u64, uint64_t dph_u64,
                                    double *__restrict__ acc4_out) {
    /* acc4_out layout: [4 * mb] doubles: [0..mb-1]=ar, [mb..2mb-1]=ai, [2mb..3mb-1]=br, [3mb..4mb-1]=bi */
    int64_t q = (int64_t)blockIdx.y;
    if (q >= mb) return;
    int64_t s0 = (q * len) / mb;
    int64_t s1 = ((q + 1) * len) / mb;
    int64_t nq = s1 - s0;
    int64_t stride_t = (int64_t)gridDim.x * (int64_t)blockDim.x;
    int64_t start_t = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;

    float ar = 0.0f, ai = 0.0f, br = 0.0f, bi = 0.0f;
    if (linear_phase) {
        const float u32_to_2 = 4.6566128730773926e-10f; /* 2.0 / 2^32 */
        uint64_t ph = ph0_u64 + (uint64_t)(s0 + start_t) * dph_u64;
        uint64_t dph_step = (uint64_t)stride_t * dph_u64;
        float dr, di;
        sincospif((float)(uint32_t)(dph_step >> 32) * u32_to_2, &di, &dr);
        float cr = 1.0f, ci = 0.0f;
        int32_t step = 0;
        for (int64_t idx = start_t; idx < nq; idx += stride_t, step++) {
            if ((step & 127) == 0) {
                sincospif((float)(uint32_t)(ph >> 32) * u32_to_2, &ci, &cr);
            } else {
                float ncr = fmaf(cr, dr, -ci * di);
                ci = fmaf(cr, di, ci * dr);
                cr = ncr;
            }
            ph += dph_step;

            int64_t j = a + s0 + idx;
            if (n_chan == 2 && n_det == 1) {
                if (!valid || z_bs_valid(valid, 0, n_words, j)) {
                    float sr_a = __ldg(bs_re + j);
                    float si_a = __ldg(bs_im + j);
                    float sr_b = __ldg(bs_re + bs_stride + j);
                    float si_b = __ldg(bs_im + bs_stride + j);
                    ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
                    ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
                    br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
                    bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
                }
            } else if (n_chan == 2) {
                float sr_a = 0.0f, si_a = 0.0f, sr_b = 0.0f, si_b = 0.0f;
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        sr_a += __ldg(bs_re + o0); si_a += __ldg(bs_im + o0);
                        sr_b += __ldg(bs_re + o1); si_b += __ldg(bs_im + o1);
                    }
                }
                ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
                ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
                br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
                bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
            } else {
                float sr_a = 0.0f, si_a = 0.0f, sr_b = 0.0f, si_b = 0.0f;
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, j)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)j;
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)j;
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)j;
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        sr_a = fmaf(aw, zr, sr_a); si_a = fmaf(aw, zi, si_a);
                        sr_b = fmaf(bw, zr, sr_b); si_b = fmaf(bw, zi, si_b);
                    }
                }
                ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
                ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
                br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
                bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
            }
        }
    } else {
        for (int64_t idx = start_t; idx < nq; idx += stride_t) {
            int64_t j = s0 + idx;
            double t = t_start + (double)j * dt;
            double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
            cyc -= floor(cyc);
            float cr, ci;
            sincospif(2.0f * (float)cyc, &ci, &cr);

            float sr_a = 0.0f, si_a = 0.0f, sr_b = 0.0f, si_b = 0.0f;
            if (n_chan == 2) {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, a + j)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)(a + j);
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)(a + j);
                        sr_a += __ldg(bs_re + o0); si_a += __ldg(bs_im + o0);
                        sr_b += __ldg(bs_re + o1); si_b += __ldg(bs_im + o1);
                    }
                }
            } else {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, a + j)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)(a + j);
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)(a + j);
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)(a + j);
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        sr_a = fmaf(aw, zr, sr_a); si_a = fmaf(aw, zi, si_a);
                        sr_b = fmaf(bw, zr, sr_b); si_b = fmaf(bw, zi, si_b);
                    }
                }
            }
            ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
            ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
            br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
            bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
        }
    }

    __shared__ double sh0[256], sh1[256], sh2[256], sh3[256];
    sh0[threadIdx.x] = (double)ar; sh1[threadIdx.x] = (double)ai;
    sh2[threadIdx.x] = (double)br; sh3[threadIdx.x] = (double)bi;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (threadIdx.x < off) {
            sh0[threadIdx.x] += sh0[threadIdx.x + off];
            sh1[threadIdx.x] += sh1[threadIdx.x + off];
            sh2[threadIdx.x] += sh2[threadIdx.x + off];
            sh3[threadIdx.x] += sh3[threadIdx.x + off];
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        if (gridDim.x == 1) {
            acc4_out[0 * mb + q] = sh0[0];
            acc4_out[1 * mb + q] = sh1[0];
            acc4_out[2 * mb + q] = sh2[0];
            acc4_out[3 * mb + q] = sh3[0];
        } else {
            atomicAdd(&acc4_out[0 * mb + q], sh0[0]);
            atomicAdd(&acc4_out[1 * mb + q], sh1[0]);
            atomicAdd(&acc4_out[2 * mb + q], sh2[0]);
            atomicAdd(&acc4_out[3 * mb + q], sh3[0]);
        }
    }
}

/* Pruned P=2 1:1 wide-mb kernel (M = lfft/2 >= len): emits p=0 and p=1 half-length FFTs in 1 pass! */
template <int HAS_VALID>
__global__ void k_zoom_boxcar_fstat_wide_1to1_p2(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                                 const uint64_t *__restrict__ valid, int64_t bs_stride, int64_t n_words,
                                                 int64_t a, int64_t len, int64_t M,
                                                 uint64_t ph0_u64, uint64_t dph_u64, float dr256, float di256,
                                                 uint64_t dph_tw, float tr256, float ti256,
                                                 cufftComplex *__restrict__ fft_buf) {
    int64_t q0 = (int64_t)blockIdx.x * 1024 + (int64_t)threadIdx.x;
    if (q0 >= M) return;
    float cr = 1.0f, ci = 0.0f, tr = 1.0f, ti = 0.0f;
    if (q0 < len) {
        const float u32_to_2 = 4.6566128730773926e-10f;
        uint64_t ph = ph0_u64 + (uint64_t)q0 * dph_u64;
        sincospif((float)(uint32_t)(ph >> 32) * u32_to_2, &ci, &cr);
        uint64_t pht = (uint64_t)q0 * dph_tw;
        sincospif((float)(uint32_t)(pht >> 32) * u32_to_2, &ti, &tr);
    }
    #pragma unroll
    for (int u = 0; u < 4; u++) {
        int64_t q = q0 + (int64_t)u * 256;
        if (q >= M) break;
        if (q >= len) {
            fft_buf[0 * M + q] = make_float2(0.0f, 0.0f);
            fft_buf[1 * M + q] = make_float2(0.0f, 0.0f);
            fft_buf[2 * M + q] = make_float2(0.0f, 0.0f);
            fft_buf[3 * M + q] = make_float2(0.0f, 0.0f);
            continue;
        }
        int64_t gj = a + q;
        float ar = 0.0f, ai = 0.0f, br = 0.0f, bi = 0.0f;
        if (!HAS_VALID || z_bs_valid(valid, 0, n_words, gj)) {
            float sr_a = __ldg(bs_re + gj), si_a = __ldg(bs_im + gj);
            float sr_b = __ldg(bs_re + bs_stride + gj), si_b = __ldg(bs_im + bs_stride + gj);
            ar = fmaf(sr_a, cr, -si_a * ci);
            ai = fmaf(sr_a, ci,  si_a * cr);
            br = fmaf(sr_b, cr, -si_b * ci);
            bi = fmaf(sr_b, ci,  si_b * cr);
        }
        fft_buf[0 * M + q] = make_float2(ar, ai);
        fft_buf[1 * M + q] = make_float2(fmaf(ar, tr, -ai * ti), fmaf(ar, ti, ai * tr));
        fft_buf[2 * M + q] = make_float2(br, bi);
        fft_buf[3 * M + q] = make_float2(fmaf(br, tr, -bi * ti), fmaf(br, ti, bi * tr));
        if (u < 3) {
            float ncr = fmaf(cr, dr256, -ci * di256); ci = fmaf(cr, di256, ci * dr256); cr = ncr;
            float ntr = fmaf(tr, tr256, -ti * ti256); ti = fmaf(tr, ti256, ti * tr256); tr = ntr;
        }
    }
}

/* Fast 1:1 wide-mb kernel (mb == len, linear_phase, n_det == 1): zero i64 divs, ILP=4 coalesced, 1 sincos/4! */
template <int HAS_VALID>
__global__ void k_zoom_boxcar_fstat_wide_1to1(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                              const uint64_t *__restrict__ valid, int64_t bs_stride, int64_t n_words,
                                              int64_t a, int64_t len, int64_t lfft,
                                              uint64_t ph0_u64, uint64_t dph_u64, float dr256, float di256,
                                              cufftComplex *__restrict__ fft_buf) {
    int64_t q0 = (int64_t)blockIdx.x * 1024 + (int64_t)threadIdx.x;
    if (q0 >= lfft) return;
    float cr = 1.0f, ci = 0.0f;
    if (q0 < len) {
        const float u32_to_2 = 4.6566128730773926e-10f;
        uint64_t ph = ph0_u64 + (uint64_t)q0 * dph_u64;
        sincospif((float)(uint32_t)(ph >> 32) * u32_to_2, &ci, &cr);
    }
    #pragma unroll
    for (int u = 0; u < 4; u++) {
        int64_t q = q0 + (int64_t)u * 256;
        if (q >= lfft) break;
        if (q >= len) {
            fft_buf[q] = make_float2(0.0f, 0.0f);
            fft_buf[lfft + q] = make_float2(0.0f, 0.0f);
            continue;
        }
        int64_t gj = a + q;
        float ar = 0.0f, ai = 0.0f, br = 0.0f, bi = 0.0f;
        if (!HAS_VALID || z_bs_valid(valid, 0, n_words, gj)) {
            float sr_a = __ldg(bs_re + gj), si_a = __ldg(bs_im + gj);
            float sr_b = __ldg(bs_re + bs_stride + gj), si_b = __ldg(bs_im + bs_stride + gj);
            ar = fmaf(sr_a, cr, -si_a * ci);
            ai = fmaf(sr_a, ci,  si_a * cr);
            br = fmaf(sr_b, cr, -si_b * ci);
            bi = fmaf(sr_b, ci,  si_b * cr);
        }
        fft_buf[q] = make_float2(ar, ai);
        fft_buf[lfft + q] = make_float2(br, bi);
        if (u < 3) {
            float ncr = fmaf(cr, dr256, -ci * di256);
            ci = fmaf(cr, di256, ci * dr256);
            cr = ncr;
        }
    }
}

/* Coalesced ILP=4 stride-256 float4 complex extractor: zero fp64 div, zero i64 %, 1 sincos/4, 100% coalesced! */
__global__ void k_zoom_extract_fstat_c4(const cufftComplex *__restrict__ fft_buf, int64_t lfft, int64_t M,
                                        int32_t pruned_p2, int64_t bin_lo, int64_t nb, int64_t k_center,
                                        int64_t k0_s, int32_t pad_bins, double inv_df_z, int32_t fast_wrap,
                                        uint64_t ph0_ext, uint64_t dph_ext, float dr256, float di256,
                                        float4 *__restrict__ dst_row4) {
    int64_t idx0 = (int64_t)blockIdx.x * 1024 + (int64_t)threadIdx.x;
    if (idx0 >= nb) return;
    const float u32_to_2 = 4.6566128730773926e-10f;
    uint64_t ph = ph0_ext + (uint64_t)idx0 * dph_ext;
    float rrf, rif;
    sincospif((float)(uint32_t)(ph >> 32) * u32_to_2, &rif, &rrf);

    #pragma unroll
    for (int u = 0; u < 4; u++) {
        int64_t idx_k = idx0 + (int64_t)u * 256;
        if (idx_k >= nb) break;
        int64_t k = bin_lo + idx_k;
        int64_t dk = (int64_t)llround((double)(k - k_center) * inv_df_z);
        int64_t fidx;
        if (fast_wrap) {
            fidx = dk;
            if (fidx < 0) fidx += lfft;
            else if (fidx >= lfft) fidx -= lfft;
        } else {
            fidx = dk % lfft;
            if (fidx < 0) fidx += lfft;
        }
        cufftComplex fa, fb;
        if (pruned_p2) {
            int64_t p = fidx & 1LL;
            int64_t q = fidx >> 1;
            fa = __ldg(fft_buf + p * M + q);
            fb = __ldg(fft_buf + (2 + p) * M + q);
        } else {
            fa = __ldg(fft_buf + fidx);
            fb = __ldg(fft_buf + lfft + fidx);
        }
        int64_t slot = (k - k0_s) + (int64_t)pad_bins;
        dst_row4[slot] = make_float4(
            fmaf(fa.x, rrf, -fa.y * rif),
            fmaf(fa.x, rif,  fa.y * rrf),
            fmaf(fb.x, rrf, -fb.y * rif),
            fmaf(fb.x, rif,  fb.y * rrf));
        if (u < 3) {
            float nrr = fmaf(rrf, dr256, -rif * di256);
            rif = fmaf(rrf, di256, rif * dr256);
            rrf = nrr;
        }
    }
}

/* Wide-mb fast kernel (when mb > 4096, e.g. full-band zoom: zero fp64 when fdc==fddc==0!) */
__global__ void k_zoom_boxcar_fstat_wide(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                         const float *__restrict__ bs_w, const uint64_t *__restrict__ valid,
                                         int32_t n_det, int32_t n_chan, int64_t bs_stride,
                                         int64_t n_words, int64_t a, int64_t len, int64_t mb, int64_t lfft,
                                         double t_start, double dt, double f_center, double fdc, double fddc,
                                         int32_t linear_phase, uint64_t ph0_u64, uint64_t dph_u64,
                                         cufftComplex *__restrict__ fft_buf) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= lfft) return;
    if (q >= mb) {
        fft_buf[q] = make_float2(0.0f, 0.0f);
        fft_buf[lfft + q] = make_float2(0.0f, 0.0f);
        return;
    }
    int64_t s0 = (q * len) / mb;
    int64_t s1 = ((q + 1) * len) / mb;
    float ar = 0.0f, ai = 0.0f, br = 0.0f, bi = 0.0f;
    if (linear_phase) {
        const float u32_to_2 = 4.6566128730773926e-10f;
        uint64_t ph = ph0_u64 + (uint64_t)s0 * dph_u64;
        for (int64_t j = s0; j < s1; j++) {
            float cr, ci;
            sincospif((float)(uint32_t)(ph >> 32) * u32_to_2, &ci, &cr);
            ph += dph_u64;
            int64_t gj = a + j;
            if (n_chan == 2 && n_det == 1) {
                if (!valid || z_bs_valid(valid, 0, n_words, gj)) {
                    float sr_a = __ldg(bs_re + gj), si_a = __ldg(bs_im + gj);
                    float sr_b = __ldg(bs_re + bs_stride + gj), si_b = __ldg(bs_im + bs_stride + gj);
                    ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
                    ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
                    br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
                    bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
                }
            } else if (n_chan == 2) {
                float sr_a = 0.0f, si_a = 0.0f, sr_b = 0.0f, si_b = 0.0f;
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, gj)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)gj;
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)gj;
                        sr_a += __ldg(bs_re + o0); si_a += __ldg(bs_im + o0);
                        sr_b += __ldg(bs_re + o1); si_b += __ldg(bs_im + o1);
                    }
                }
                ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
                ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
                br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
                bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
            } else {
                float sr_a = 0.0f, si_a = 0.0f, sr_b = 0.0f, si_b = 0.0f;
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, gj)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)gj;
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)gj;
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)gj;
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        sr_a = fmaf(aw, zr, sr_a); si_a = fmaf(aw, zi, si_a);
                        sr_b = fmaf(bw, zr, sr_b); si_b = fmaf(bw, zi, si_b);
                    }
                }
                ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
                ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
                br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
                bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
            }
        }
    } else {
        for (int64_t j = s0; j < s1; j++) {
            double t = t_start + (double)j * dt;
            double cyc = -(f_center + (0.5 * fdc + (fddc / 6.0) * t) * t) * t;
            cyc -= floor(cyc);
            float cr, ci;
            sincospif(2.0f * (float)cyc, &ci, &cr);
            float sr_a = 0.0f, si_a = 0.0f, sr_b = 0.0f, si_b = 0.0f;
            if (n_chan == 2) {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, a + j)) {
                        size_t o0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)(a + j);
                        size_t o1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)(a + j);
                        sr_a += __ldg(bs_re + o0); si_a += __ldg(bs_im + o0);
                        sr_b += __ldg(bs_re + o1); si_b += __ldg(bs_im + o1);
                    }
                }
            } else {
                for (int32_t d = 0; d < n_det; d++) {
                    if (!valid || z_bs_valid(valid, d, n_words, a + j)) {
                        size_t od = (size_t)d * (size_t)bs_stride + (size_t)(a + j);
                        size_t w0 = (size_t)(2 * d + 0) * (size_t)bs_stride + (size_t)(a + j);
                        size_t w1 = (size_t)(2 * d + 1) * (size_t)bs_stride + (size_t)(a + j);
                        float zr = __ldg(bs_re + od), zi = __ldg(bs_im + od);
                        float aw = __ldg(bs_w + w0), bw = __ldg(bs_w + w1);
                        sr_a = fmaf(aw, zr, sr_a); si_a = fmaf(aw, zi, si_a);
                        sr_b = fmaf(bw, zr, sr_b); si_b = fmaf(bw, zi, si_b);
                    }
                }
            }
            ar = fmaf(sr_a, cr, fmaf(-si_a, ci, ar));
            ai = fmaf(sr_a, ci, fmaf( si_a, cr, ai));
            br = fmaf(sr_b, cr, fmaf(-si_b, ci, br));
            bi = fmaf(sr_b, ci, fmaf( si_b, cr, bi));
        }
    }
    fft_buf[q] = make_float2(ar, ai);
    fft_buf[lfft + q] = make_float2(br, bi);
}

__global__ void k_zoom_pack_fstat(const double *__restrict__ acc4, int64_t mb, int64_t lfft,
                                  cufftComplex *__restrict__ fft_buf) {
    int64_t q = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (q >= lfft) return;
    if (q < mb) {
        fft_buf[q]        = make_float2((float)acc4[0 * mb + q], (float)acc4[1 * mb + q]);
        fft_buf[lfft + q] = make_float2((float)acc4[2 * mb + q], (float)acc4[3 * mb + q]);
    } else {
        fft_buf[q]        = make_float2(0.0f, 0.0f);
        fft_buf[lfft + q] = make_float2(0.0f, 0.0f);
    }
}

__global__ void k_zoom_extract_fstat(const cufftComplex *__restrict__ fft_buf, int64_t lfft,
                                     int64_t bin_lo, int64_t bin_hi, int64_t k_center, int64_t k0_s, int32_t pad_bins,
                                     double df, double df_z, double t_start, double dt_box,
                                     int32_t is_complex, float fA, float fB, float f2C,
                                     float *__restrict__ dst_row) {
    int64_t idx_k = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int64_t nb = bin_hi - bin_lo;
    if (idx_k >= nb) return;
    int64_t k = bin_lo + idx_k;
    int64_t dk = (int64_t)llround(((double)(k - k_center) * df) / df_z);
    int64_t fidx = dk % lfft;
    if (fidx < 0) fidx += lfft;
    cufftComplex fa = fft_buf[fidx];
    cufftComplex fb = fft_buf[lfft + fidx];
    int64_t slot = (k - k0_s) + (int64_t)pad_bins;

    if (is_complex) {
        double cyc = -(double)(k - k_center) * df * (t_start + 0.5 * dt_box);
        cyc -= floor(cyc);
        float rrf, rif;
        sincospif(2.0f * (float)cyc, &rif, &rrf);
        float *dst4 = dst_row + (size_t)slot * 4u;
        dst4[0] = fa.x * rrf - fa.y * rif;
        dst4[1] = fa.x * rif + fa.y * rrf;
        dst4[2] = fb.x * rrf - fb.y * rif;
        dst4[3] = fb.x * rif + fb.y * rrf;
    } else {
        dst_row[slot] = fB * (fa.x * fa.x + fa.y * fa.y) + fA * (fb.x * fb.x + fb.y * fb.y) +
                        f2C * (fa.x * fb.x + fa.y * fb.y);
    }
}

/* ---- Generation-keyed segment (A, B, C, n_inv) cache across lazy calls on the same tile bandseries ------------- */
#define VN_ZOOM_ABC_CACHE_MAX 32
typedef struct {
    int valid;
    const void *w_host;
    const void *v_host;
    void *d_w;
    void *d_valid;
    uint64_t w_gen;
    uint64_t v_gen;
    int32_t n_det, merged;
    int64_t bs_stride, a, len;
    double A, B, C;
    unsigned long long n_inv;
} vn_zoom_abc_ent_t;

static vn_zoom_abc_ent_t g_z_abc[VN_ZOOM_ABC_CACHE_MAX];
static int g_z_abc_next = 0;
static int *g_z_done_dev = NULL;

extern "C" void vn_gpu_zoom_invalidate_cache(void) {
    memset(g_z_abc, 0, sizeof(g_z_abc));
    g_z_abc_next = 0;
    if (g_z_done_dev) {
        vn_gpu_free(g_z_done_dev, 256);
        g_z_done_dev = NULL;
    }
}

struct ZoomResPinGuard {
    const void *ptrs[4];
    int n;
    ZoomResPinGuard() : n(0) {}
    void pin(const void *p) {
        if (!p || n >= 4) return;
        vn_gpu_res_set_pin(p, +1);
        ptrs[n++] = p;
    }
    ~ZoomResPinGuard() {
        for (int i = 0; i < n; i++) vn_gpu_res_set_pin(ptrs[i], -1);
    }
};

/* ---- public internal entry point: vn_gpu_spec_zoom_lazy --------------------------------------------------------- */
extern "C" vn_status vn_gpu_spec_zoom_lazy(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                           const vn_gpu_spec_geom *g, const vn_spectra_request *req, int64_t n_req,
                                           vn_segspectra *out, vn_counters *cnt) {
    if (!spec || !bs || !g || !req || !out) return VN_EINVAL;
    const int is_fstat = (bs->weight != NULL);
    const int is_complex = (spec->emit == VN_EMIT_COMPLEX);
    if (is_complex && !is_fstat) return VN_EINVAL;
    /* Non-Fstat (unweighted 1-chan power) zoom falls back cleanly to CPU */
    if (!is_fstat) return VN_ENOTIMPL;
    if (bs->n_chan != 1 && bs->n_chan != 2) return VN_ENOTIMPL;

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();

    const int32_t n_col = g->n_col, n_det = bs->n_det, n_chan = bs->n_chan, P = spec->P;
    const double df = g->df_out;
    const int64_t n_words = (bs->n_samp + 63) / 64;

    size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    size_t w_rows   = bs->merged ? 3u : (size_t)bs->n_det * 2u;
    size_t w_bytes  = sizeof(float) * w_rows * (size_t)bs->stride;
    size_t v_bytes  = bs->valid ? (sizeof(uint64_t) * (size_t)bs->n_det * (size_t)n_words) : 0;
    size_t out_floats = (size_t)g->n_seg * (size_t)n_col * (size_t)g->stride * (is_complex ? 4u : 1u);
    size_t out_bytes  = out_floats * sizeof(float);

    void *d_re = NULL, *d_im = NULL, *d_w = NULL, *d_valid = NULL, *d_out = NULL;
    ZoomResPinGuard pin_guard;
    if ((st = vn_gpu_res_get_ro(bs->re, re_bytes, &d_re)) != VN_OK) return st;
    pin_guard.pin(bs->re);
    if ((st = vn_gpu_res_get_ro(bs->im, re_bytes, &d_im)) != VN_OK) return st;
    pin_guard.pin(bs->im);
    if ((st = vn_gpu_res_get_ro(bs->weight, w_bytes, &d_w)) != VN_OK) return st;
    pin_guard.pin(bs->weight);
    if (bs->valid) {
        if ((st = vn_gpu_res_get_ro_fullhash(bs->valid, v_bytes, &d_valid)) != VN_OK) return st;
        pin_guard.pin(bs->valid);
    }
    const uint64_t w_gen = vn_gpu_res_gen(bs->weight);
    const uint64_t v_gen = bs->valid ? vn_gpu_res_gen(bs->valid) : 0ULL;
    if ((st = vn_gpu_res_alloc_out(out->data, out_bytes, &d_out)) != VN_OK) return st;
    /* Zero output buffer so unrequested cells and pad bins stay deterministic even in resident mode. */
    if (out_bytes > 0) {
        cudaMemsetAsync(d_out, 0, out_bytes, stream);
    }

    /* Stack-backed segment flag arrays for n_seg <= 64 (zero heap alloc on common single/small-seg calls!) */
    uint8_t stk_flags[3 * 64];
    uint8_t *touched = NULL, *seg_gapfree = NULL, *seg_abc_cached = NULL;
    int own_flags = 0;
    if (g->n_seg <= 64) {
        memset(stk_flags, 0, (size_t)g->n_seg * 3u);
        touched = stk_flags;
        seg_gapfree = stk_flags + g->n_seg;
        seg_abc_cached = stk_flags + 2 * g->n_seg;
    } else {
        touched = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
        seg_gapfree = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
        seg_abc_cached = (uint8_t *)calloc((size_t)g->n_seg, sizeof(uint8_t));
        own_flags = 1;
        if (!touched || !seg_gapfree || !seg_abc_cached) {
            free(touched); free(seg_gapfree); free(seg_abc_cached); return VN_ENOMEM;
        }
    }
    for (int64_t r = 0; r < n_req; r++) touched[req[r].seg] = 1;

    /* Check generation-keyed cache for each touched segment (coherent across host re-uploads & device-only evictions). */
    int any_abc_miss = 0;
    for (int32_t s = 0; s < g->n_seg; s++) {
        if (!touched[s]) continue;
        int64_t a = g->j0[s], len = g->j1[s] - a;
        int hit = -1;
        for (int ci = 0; ci < VN_ZOOM_ABC_CACHE_MAX; ci++) {
            const vn_zoom_abc_ent_t *e = &g_z_abc[ci];
            if (e->valid && e->w_gen == w_gen && w_gen != 0ULL &&
                e->v_gen == v_gen && (!bs->valid || v_gen != 0ULL) &&
                e->d_w == d_w && e->d_valid == d_valid &&
                e->w_host == bs->weight && e->v_host == bs->valid &&
                e->n_det == n_det && e->merged == bs->merged &&
                e->bs_stride == bs->stride && e->a == a && e->len == len) {
                hit = ci; break;
            }
        }
        if (hit >= 0) {
            const vn_zoom_abc_ent_t *e = &g_z_abc[hit];
            seg_abc_cached[s] = 1;
            seg_gapfree[s] = (e->n_inv == 0ULL) ? 1 : 0;
            out->abc[s * 3 + 0] = e->A;
            out->abc[s * 3 + 1] = e->B;
            out->abc[s * 3 + 2] = e->C;
            if (is_complex) {
                out->seg_active[s] = (uint8_t)(len > 0 && (e->A > 0.0 || e->B > 0.0));
            } else {
                double D = e->A * e->B - e->C * e->C;
                out->seg_active[s] = (uint8_t)(len > 0 && D > 1.0e-12 * (e->A * e->B + 1.0e-300));
            }
        } else {
            any_abc_miss = 1;
        }
    }

    cudaStream_t stream_abc = is_complex ? (cudaStream_t)vn_gpu_stream_xfer() : stream;
    static cudaEvent_t s_ev_abc_ready = NULL;
    double *h_abc_all = NULL;
    int own_h_abc = 0;
    size_t abc_stride = 4u * sizeof(double); /* [0..2]=A,B,C; [3]=uint64 n_inv */
    size_t abc_total_bytes = (size_t)g->n_seg * abc_stride;

    if (any_abc_miss) {
        if (is_complex) {
            if (!s_ev_abc_ready) cudaEventCreateWithFlags(&s_ev_abc_ready, cudaEventDisableTiming);
            cudaEventRecord(s_ev_abc_ready, stream);
            cudaStreamWaitEvent(stream_abc, s_ev_abc_ready, 0);
        }
        void *d_abc_all = NULL;
        if ((st = vn_gpu_scratch_get(2, abc_total_bytes + 16, &d_abc_all)) != VN_OK) {
            if (own_flags) { free(touched); free(seg_gapfree); free(seg_abc_cached); }
            return st;
        }
        h_abc_all = (double *)((abc_total_bytes <= (1ULL << 20)) ? vn_gpu_staging_get(abc_total_bytes) : NULL);
        if (!h_abc_all) {
            h_abc_all = (double *)malloc(abc_total_bytes);
            own_h_abc = 1;
            if (!h_abc_all) {
                if (own_flags) { free(touched); free(seg_gapfree); free(seg_abc_cached); }
                return VN_ENOMEM;
            }
        }
        cudaMemsetAsync(d_abc_all, 0, abc_total_bytes, stream_abc);

        const int sm_cnt_abc = vn_gpu_sm_count();
        const int32_t max_abc_blk = (sm_cnt_abc > 0 ? sm_cnt_abc : 30) * 8;
        for (int32_t s = 0; s < g->n_seg; s++) {
            if (!touched[s] || seg_abc_cached[s]) continue;
            int64_t a = g->j0[s], b = g->j1[s], len = b - a;
            if (len > 0) {
                int32_t nblk = (int32_t)((len + 4095) / 4096);
                if (nblk > max_abc_blk) nblk = max_abc_blk;
                if (nblk < 1) nblk = 1;
                double *d_abc_s = (double *)d_abc_all + (size_t)s * 4u;
                unsigned long long *d_ninv_s = (unsigned long long *)(d_abc_s + 3);
                k_zoom_seg_abc<<<(unsigned)nblk, 256, 0, stream_abc>>>(
                    (const float *)d_w, (const uint64_t *)d_valid, n_det, bs->merged, bs->stride, n_words,
                    a, len, d_abc_s, d_ninv_s);
            }
            if (is_complex) {
                out->seg_active[s] = (uint8_t)(len > 0);
                seg_gapfree[s] = (bs->valid == NULL) ? 1 : 0;
            }
        }
        cudaMemcpyAsync(h_abc_all, d_abc_all, abc_total_bytes, cudaMemcpyDeviceToHost, stream_abc);
        if (!is_complex) {
            cudaStreamSynchronize(stream_abc);
            for (int32_t s = 0; s < g->n_seg; s++) {
                if (!touched[s] || seg_abc_cached[s]) continue;
                int64_t a = g->j0[s], len = g->j1[s] - a;
                const double *hs = h_abc_all + (size_t)s * 4u;
                unsigned long long h_ninv = 0ULL;
                memcpy(&h_ninv, hs + 3, sizeof(unsigned long long));
                seg_gapfree[s] = (h_ninv == 0ULL) ? 1 : 0;
                out->abc[s * 3 + 0] = hs[0];
                out->abc[s * 3 + 1] = hs[1];
                out->abc[s * 3 + 2] = hs[2];
                double D = hs[0] * hs[1] - hs[2] * hs[2];
                out->seg_active[s] = (uint8_t)(len > 0 && D > 1.0e-12 * (hs[0] * hs[1] + 1.0e-300));
                vn_zoom_abc_ent_t *e = &g_z_abc[g_z_abc_next];
                g_z_abc_next = (g_z_abc_next + 1) % VN_ZOOM_ABC_CACHE_MAX;
                e->valid = 1; e->w_host = bs->weight; e->v_host = bs->valid;
                e->d_w = d_w; e->d_valid = d_valid; e->w_gen = w_gen; e->v_gen = v_gen;
                e->n_det = n_det; e->merged = bs->merged;
                e->bs_stride = bs->stride; e->a = a; e->len = len;
                e->A = hs[0]; e->B = hs[1]; e->C = hs[2]; e->n_inv = h_ninv;
            }
        }
    }

    auto zoom_log2_pow2 = [](int64_t n) -> int32_t {
        if (n < 16 || n > 1024 || (n & (n - 1)) != 0) return -1;
        int32_t lg = 0;
        while ((1LL << lg) < n) lg++;
        return lg;
    };

    const int sm_cnt = vn_gpu_sm_count();
    const int64_t target_blks_reg = (int64_t)(sm_cnt > 0 ? sm_cnt : 30) * 6LL;
    const int64_t target_blks_gen = (int64_t)(sm_cnt > 0 ? sm_cnt : 30) * 8LL;
    const int32_t max_chunks_sm = (sm_cnt >= 64) ? 128 : 64;

    /* Order requests by (seg, fddc!=0, mb) so non-consecutive islands sharing (seg, mb) fuse into full Bq=16
     * shared-memory quad16 groups (matching CPU zoom_lazy_fast's grouping across arbitrary column order). */
    vn_spectra_request stk_req[256];
    vn_spectra_request *req_sorted = NULL;
    int own_req_sorted = 0;
    const vn_spectra_request *req_use = req;
    if (n_req > 1) {
        if (n_req <= 256) {
            req_sorted = stk_req;
        } else {
            req_sorted = (vn_spectra_request *)malloc((size_t)n_req * sizeof(vn_spectra_request));
            own_req_sorted = 1;
        }
        if (req_sorted) {
            memcpy(req_sorted, req, (size_t)n_req * sizeof(vn_spectra_request));
            /* Insertion sort is O(n_req^2) with n_req <= 256 (nanoseconds) and preserves exact tie order. */
            for (int64_t ii = 1; ii < n_req; ii++) {
                vn_spectra_request key = req_sorted[ii];
                int32_t ks = key.seg;
                int64_t klen = g->j1[ks] - g->j0[ks];
                int64_t kmb = (klen > 0) ? gpu_choose_zoom_mb(key.bin_hi - key.bin_lo, P, klen) : 8;
                int64_t jj = ii - 1;
                while (jj >= 0) {
                    const vn_spectra_request &cur = req_sorted[jj];
                    int32_t cs = cur.seg;
                    int64_t clen = g->j1[cs] - g->j0[cs];
                    int64_t cmb = (clen > 0) ? gpu_choose_zoom_mb(cur.bin_hi - cur.bin_lo, P, clen) : 8;
                    if (cs > ks || (cs == ks && cmb > kmb)) {
                        req_sorted[jj + 1] = cur;
                        jj--;
                    } else {
                        break;
                    }
                }
                req_sorted[jj + 1] = key;
            }
            req_use = req_sorted;
        }
    }
    req = req_use;

    uint64_t total_zoom_samp = 0, total_fstat = 0;
    for (int64_t r = 0; r < n_req && st == VN_OK; ) {
        int32_t s = req[r].seg, c = req[r].col;
        if (!out->seg_active[s]) { r++; continue; }
        const uint64_t *d_valid_eff = seg_gapfree[s] ? NULL : (const uint64_t *)d_valid;

        int64_t a = g->j0[s], b = g->j1[s], len = b - a;
        int64_t nb = req[r].bin_hi - req[r].bin_lo;
        int64_t mb = (len > 0) ? gpu_choose_zoom_mb(nb, P, len) : 8;
        int64_t lfft = vn_fft_next_size(mb * (int64_t)P);
        if (lfft < 2) lfft = 2;
        int32_t log2L = zoom_log2_pow2(lfft);

        double fdc = out->col_fd[c], fddc = out->col_fdd[c];
        double t_start = ((bs->t0_gps + (double)a * bs->dt) - bs->ref_time_gps) - out->t_mid[s];
        int32_t linear_phase = (fdc == 0.0 && fddc == 0.0) ? 1 : 0;

        /* Group up to 256 consecutive narrow requests sharing (s, mb) (both fddc == 0 and fddc != 0!)
         * into shared-memory tiled quad16 groups. For >16 requests, launch all n_groups in a single 3D
         * grid dim3(n_groups, chunks, mb) so concurrent SMs share the bandseries slice in L2 cache! */
        const int can_smem_quad16 = (mb <= 4096 && (!linear_phase || n_det > 1 || n_chan == 1)) ? 1 : 0;
        if (can_smem_quad16) {
            int32_t Btot = 1;
            for (int32_t bi = 1; bi < 256 && (r + bi) < n_req; bi++) {
                int32_t s2 = req[r + bi].seg;
                if (s2 != s || !out->seg_active[s2]) break;
                int64_t nb2 = req[r + bi].bin_hi - req[r + bi].bin_lo;
                int64_t mb2 = (len > 0) ? gpu_choose_zoom_mb(nb2, P, len) : 8;
                if (mb2 != mb) break;
                Btot++;
            }
            const int32_t n_grp = (Btot + 15) / 16;
            int64_t per_box = (len + mb - 1) / mb;
            int64_t eff_mb = mb * (int64_t)n_grp;
            int32_t chunks;
            if (eff_mb >= target_blks_gen) {
                chunks = 1;
            } else {
                int32_t target_ch = (int32_t)((target_blks_gen + eff_mb - 1) / eff_mb);
                int32_t max_ch = (int32_t)((per_box + 4095) / 4096);
                chunks = (target_ch < max_ch) ? target_ch : max_ch;
                if (chunks > max_chunks_sm) chunks = max_chunks_sm;
                if (chunks < 1) chunks = 1;
            }

            double A = out->abc[s * 3 + 0], Bv = out->abc[s * 3 + 1], C = out->abc[s * 3 + 2];
            double D = A * Bv - C * C;
            float fA  = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
            float fB  = (!is_complex && D > 0.0) ? (float)(2.0 * Bv / D) : 0.0f;
            float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;
            double T_act = (double)len * bs->dt;
            double dt_box = T_act / (double)mb;
            double df_z = 1.0 / ((double)lfft * dt_box);

            void *d_acc4 = NULL;
            size_t acc_bytes = (size_t)Btot * (size_t)(4 * mb) * sizeof(float);
            if ((st = vn_gpu_scratch_get(1, acc_bytes, &d_acc4)) != VN_OK) break;
            if (chunks > 1) cudaMemsetAsync(d_acc4, 0, acc_bytes, stream);

            const int64_t S = (int64_t)chunks * 256LL;
            const double dt2 = bs->dt * bs->dt;

            if (n_grp == 1) {
                vn_zoom_quad16_t q16;
                memset(&q16, 0, sizeof(q16));
                q16.t_start = t_start;
                q16.dt = bs->dt;
                q16.B_eff = Btot;
                for (int32_t bi = 0; bi < Btot; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    int64_t kc = req[r + bi].bin_lo + nbi / 2;
                    double fc_i = (double)kc * df;
                    double fdc_i = out->col_fd[ci];
                    q16.fc[bi] = fc_i;
                    q16.fdc[bi] = fdc_i;
                    q16.fddc[bi] = out->col_fdd[ci];
                    double djj = -fdc_i * (double)S * (double)S * dt2; djj -= floor(djj);
                    q16.wjj_r[bi] = (float)cos(2.0 * M_PI * djj);
                    q16.wjj_i[bi] = (float)sin(2.0 * M_PI * djj);
                    double dd32 = -fdc_i * 32.0 * (double)S * dt2; dd32 -= floor(dd32);
                    q16.wd32_r[bi] = (float)cos(2.0 * M_PI * dd32);
                    q16.wd32_i[bi] = (float)sin(2.0 * M_PI * dd32);
                    double d32_2 = -fdc_i * 1024.0 * dt2; d32_2 -= floor(d32_2);
                    q16.w32_2_r[bi] = (float)cos(2.0 * M_PI * d32_2);
                    q16.w32_2_i[bi] = (float)sin(2.0 * M_PI * d32_2);
                }
                dim3 gb((unsigned)chunks, (unsigned)mb);
                k_zoom_boxcar_fstat_smem_quad16<<<gb, 256, 0, stream>>>(
                    (const float *)d_re, (const float *)d_im, (const float *)d_w, d_valid_eff,
                    n_det, n_chan, bs->stride, n_words, a, len, mb, q16, (float *)d_acc4);
                total_zoom_samp += (uint64_t)Btot * (uint64_t)len;

                if (log2L >= 4) {
                    vn_zoom_ext16_t ext;
                    memset(&ext, 0, sizeof(ext));
                    for (int32_t bi = 0; bi < Btot; bi++) {
                        int32_t ci = req[r + bi].col;
                        int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                        ext.bin_lo[bi] = req[r + bi].bin_lo;
                        ext.bin_hi[bi] = req[r + bi].bin_hi;
                        ext.k_center[bi] = req[r + bi].bin_lo + nbi / 2;
                        ext.dst_row[bi] = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                        if (!is_complex && nbi > 0) total_fstat += (uint64_t)nbi;
                    }
                    unsigned tpb = (unsigned)(lfft >> 1);
                    if (tpb < 32u) tpb = 32u;
                    k_zoom_fft_extract_smem_f32_16<<<(unsigned)Btot, tpb, 0, stream>>>(
                        (const float *)d_acc4, Btot, (int32_t)mb, (int32_t)lfft, log2L,
                        out->k0[s], g->pad_bins, df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, ext);
                    if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Btot))) != VN_OK) break;
                } else {
                    void *d_fft = NULL;
                    if ((st = vn_gpu_scratch_get(0, (size_t)Btot * (size_t)(2 * lfft) * sizeof(cufftComplex), &d_fft)) != VN_OK) break;
                    for (int32_t bi = 0; bi < Btot; bi++) {
                        k_zoom_pack_fstat_f32<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                            (const float *)d_acc4 + (size_t)bi * (size_t)(4 * mb), mb, lfft,
                            (cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft));
                    }
                    cufftHandle plan;
                    if ((st = vn_gpu_cufft_plan_get(lfft, 2 * Btot, CUFFT_FORWARD, &plan)) != VN_OK) break;
                    cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                    if (cr != CUFFT_SUCCESS) {
                        st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                        break;
                    }
                    if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Btot))) != VN_OK) break;
                    for (int32_t bi = 0; bi < Btot; bi++) {
                        int32_t ci = req[r + bi].col;
                        int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                        int64_t kc = req[r + bi].bin_lo + nbi / 2;
                        float *dst_row = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                        if (nbi > 0) {
                            k_zoom_extract_fstat<<<(unsigned)((nbi + 255) / 256), 256, 0, stream>>>(
                                (const cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft), lfft,
                                req[r + bi].bin_lo, req[r + bi].bin_hi, kc, out->k0[s], g->pad_bins,
                                df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, dst_row);
                            if (!is_complex) total_fstat += (uint64_t)nbi;
                        }
                    }
                }
            } else {
                vn_zoom_quad16_t h_q16[16];
                vn_zoom_ext_one_t h_ext[256];
                for (int32_t gidx = 0; gidx < n_grp; gidx++) {
                    vn_zoom_quad16_t &q16 = h_q16[gidx];
                    memset(&q16, 0, sizeof(q16));
                    q16.t_start = t_start;
                    q16.dt = bs->dt;
                    int32_t b0 = gidx * 16;
                    int32_t b_eff = ((Btot - b0) < 16) ? (Btot - b0) : 16;
                    q16.B_eff = b_eff;
                    for (int32_t bi = 0; bi < b_eff; bi++) {
                        int32_t idx_r = b0 + bi;
                        int32_t ci = req[r + idx_r].col;
                        int64_t nbi = req[r + idx_r].bin_hi - req[r + idx_r].bin_lo;
                        int64_t kc = req[r + idx_r].bin_lo + nbi / 2;
                        double fc_i = (double)kc * df;
                        double fdc_i = out->col_fd[ci];
                        q16.fc[bi] = fc_i;
                        q16.fdc[bi] = fdc_i;
                        q16.fddc[bi] = out->col_fdd[ci];
                        double djj = -fdc_i * (double)S * (double)S * dt2; djj -= floor(djj);
                        q16.wjj_r[bi] = (float)cos(2.0 * M_PI * djj);
                        q16.wjj_i[bi] = (float)sin(2.0 * M_PI * djj);
                        double dd32 = -fdc_i * 32.0 * (double)S * dt2; dd32 -= floor(dd32);
                        q16.wd32_r[bi] = (float)cos(2.0 * M_PI * dd32);
                        q16.wd32_i[bi] = (float)sin(2.0 * M_PI * dd32);
                        double d32_2 = -fdc_i * 1024.0 * dt2; d32_2 -= floor(d32_2);
                        q16.w32_2_r[bi] = (float)cos(2.0 * M_PI * d32_2);
                        q16.w32_2_i[bi] = (float)sin(2.0 * M_PI * d32_2);
                        h_ext[idx_r].bin_lo = req[r + idx_r].bin_lo;
                        h_ext[idx_r].bin_hi = req[r + idx_r].bin_hi;
                        h_ext[idx_r].k_center = kc;
                        h_ext[idx_r].dst_row = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                        if (!is_complex && nbi > 0) total_fstat += (uint64_t)nbi;
                    }
                }
                size_t q_bytes = ((size_t)n_grp * sizeof(vn_zoom_quad16_t) + 15u) & ~15u;
                size_t e_bytes = (size_t)Btot * sizeof(vn_zoom_ext_one_t);
                void *d_cfg = NULL;
                if ((st = vn_gpu_scratch_get(3, q_bytes + e_bytes, &d_cfg)) != VN_OK) break;
                vn_zoom_quad16_t *d_q16 = (vn_zoom_quad16_t *)d_cfg;
                vn_zoom_ext_one_t *d_ext = (vn_zoom_ext_one_t *)((char *)d_cfg + q_bytes);
                cudaMemcpyAsync(d_q16, h_q16, (size_t)n_grp * sizeof(vn_zoom_quad16_t), cudaMemcpyHostToDevice, stream);
                if (log2L >= 4) {
                    cudaMemcpyAsync(d_ext, h_ext, e_bytes, cudaMemcpyHostToDevice, stream);
                }
                dim3 gb((unsigned)n_grp, (unsigned)chunks, (unsigned)mb);
                k_zoom_boxcar_fstat_smem_quad16_multi<<<gb, 256, 0, stream>>>(
                    (const float *)d_re, (const float *)d_im, (const float *)d_w, d_valid_eff,
                    n_det, n_chan, bs->stride, n_words, a, len, mb, d_q16, (float *)d_acc4);
                total_zoom_samp += (uint64_t)Btot * (uint64_t)len;

                if (log2L >= 4) {
                    unsigned tpb = (unsigned)(lfft >> 1);
                    if (tpb < 32u) tpb = 32u;
                    k_zoom_fft_extract_smem_f32_multi<<<(unsigned)Btot, tpb, 0, stream>>>(
                        (const float *)d_acc4, Btot, (int32_t)mb, (int32_t)lfft, log2L,
                        out->k0[s], g->pad_bins, df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, d_ext);
                    if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Btot))) != VN_OK) break;
                } else {
                    void *d_fft = NULL;
                    if ((st = vn_gpu_scratch_get(0, (size_t)Btot * (size_t)(2 * lfft) * sizeof(cufftComplex), &d_fft)) != VN_OK) break;
                    for (int32_t bi = 0; bi < Btot; bi++) {
                        k_zoom_pack_fstat_f32<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                            (const float *)d_acc4 + (size_t)bi * (size_t)(4 * mb), mb, lfft,
                            (cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft));
                    }
                    cufftHandle plan;
                    if ((st = vn_gpu_cufft_plan_get(lfft, 2 * Btot, CUFFT_FORWARD, &plan)) != VN_OK) break;
                    cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                    if (cr != CUFFT_SUCCESS) {
                        st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                        break;
                    }
                    if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Btot))) != VN_OK) break;
                    for (int32_t bi = 0; bi < Btot; bi++) {
                        int64_t nbi = h_ext[bi].bin_hi - h_ext[bi].bin_lo;
                        if (nbi > 0) {
                            k_zoom_extract_fstat<<<(unsigned)((nbi + 255) / 256), 256, 0, stream>>>(
                                (const cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft), lfft,
                                h_ext[bi].bin_lo, h_ext[bi].bin_hi, h_ext[bi].k_center, out->k0[s], g->pad_bins,
                                df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, h_ext[bi].dst_row);
                        }
                    }
                }
            }
            r += Btot;
            continue;
        }

        /* Group up to 4 consecutive quadratic-phase (fdc != 0, fddc == 0) narrow requests sharing (s, mb)
         * into register-tiled float4 batched kernel (cuts HBM reads 4x + eliminates 99% of sincospif!). */
        const int can_quad4 = (!linear_phase && fddc == 0.0 && mb <= 4096 &&
                               n_chan == 2 && n_det == 1 && ((bs->stride & 3) == 0) &&
                               fabs(fdc) * bs->dt * bs->dt < 1.0e-8) ? 1 : 0;
        if (can_quad4) {
            int32_t Bq = 1;
            for (int32_t bi = 1; bi < 4 && (r + bi) < n_req; bi++) {
                int32_t s2 = req[r + bi].seg, c2 = req[r + bi].col;
                if (s2 != s || !out->seg_active[s2] || out->col_fdd[c2] != 0.0) break;
                if (fabs(out->col_fd[c2]) * bs->dt * bs->dt >= 1.0e-8) break;
                int64_t nb2 = req[r + bi].bin_hi - req[r + bi].bin_lo;
                int64_t mb2 = (len > 0) ? gpu_choose_zoom_mb(nb2, P, len) : 8;
                if (mb2 != mb) break;
                Bq++;
            }
            const int fused_fft = (log2L >= 4 && log2L <= 8) ? 1 : 0;
            int64_t per_box = (len + mb - 1) / mb;
            int32_t chunks;
            if (mb >= target_blks_reg) {
                chunks = 1;
            } else {
                int32_t target_ch = (int32_t)((target_blks_reg + mb - 1) / mb);
                int32_t max_ch = (int32_t)((per_box + 4095) / 4096);
                chunks = (target_ch < max_ch) ? target_ch : max_ch;
                if (chunks > max_chunks_sm) chunks = max_chunks_sm;
                if (chunks < 1) chunks = 1;
            }

            vn_zoom_quad4_t qcfg;
            qcfg.t_start = t_start;
            qcfg.dt = bs->dt;
            qcfg.B_eff = Bq;
            const int64_t J = (int64_t)chunks * 128LL * 4LL;
            const double dt2 = bs->dt * bs->dt;
            for (int32_t bi = 0; bi < 4; bi++) {
                int32_t idx_r = (bi < Bq) ? bi : 0;
                int32_t ci = req[r + idx_r].col;
                int64_t nbi = req[r + idx_r].bin_hi - req[r + idx_r].bin_lo;
                int64_t kc = req[r + idx_r].bin_lo + nbi / 2;
                double fc_i = (double)kc * df;
                double fdc_i = out->col_fd[ci];
                qcfg.fc[bi] = fc_i;
                qcfg.fdc[bi] = fdc_i;
                double djj = -fdc_i * (double)J * (double)(J - 3) * dt2;
                djj -= floor(djj);
                qcfg.wjj_r[bi] = (float)cos(2.0 * M_PI * djj);
                qcfg.wjj_i[bi] = (float)sin(2.0 * M_PI * djj);
                double dd1 = -fdc_i * (double)J * dt2;
                dd1 -= floor(dd1);
                qcfg.wd1_r[bi] = (float)cos(2.0 * M_PI * dd1);
                qcfg.wd1_i[bi] = (float)sin(2.0 * M_PI * dd1);
            }

            double A = out->abc[s * 3 + 0], Bv = out->abc[s * 3 + 1], C = out->abc[s * 3 + 2];
            double D = A * Bv - C * C;
            float fA  = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
            float fB  = (!is_complex && D > 0.0) ? (float)(2.0 * Bv / D) : 0.0f;
            float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;
            double T_act = (double)len * bs->dt;
            double dt_box = T_act / (double)mb;
            double df_z = 1.0 / ((double)lfft * dt_box);

            void *d_acc4 = NULL;
            size_t acc_bytes = (size_t)Bq * (size_t)(4 * mb) * sizeof(float);
            if ((st = vn_gpu_scratch_get(1, acc_bytes, &d_acc4)) != VN_OK) break;
            if (chunks > 1) cudaMemsetAsync(d_acc4, 0, acc_bytes, stream);

            vn_zoom_fused_fft_t ffft;
            memset(&ffft, 0, sizeof(ffft));
            if (fused_fft) {
                if (!g_z_done_dev) {
                    void *dp = NULL;
                    if ((st = vn_gpu_alloc(256, &dp)) != VN_OK) break;
                    cudaMemsetAsync(dp, 0, 256, stream);
                    g_z_done_dev = (int *)dp;
                }
                for (int32_t bi = 0; bi < Bq; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    ffft.bin_lo[bi] = req[r + bi].bin_lo;
                    ffft.bin_hi[bi] = req[r + bi].bin_hi;
                    ffft.k_center[bi] = req[r + bi].bin_lo + nbi / 2;
                    ffft.dst_row[bi] = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                    if (!is_complex && nbi > 0) total_fstat += (uint64_t)nbi;
                }
                ffft.k0_s = out->k0[s];
                ffft.pad_bins = g->pad_bins;
                ffft.lfft = (int32_t)lfft;
                ffft.log2L = log2L;
                ffft.is_complex = is_complex;
                ffft.df = df;
                ffft.df_z = df_z;
                ffft.t_start = t_start;
                ffft.dt_box = dt_box;
                ffft.fA = fA; ffft.fB = fB; ffft.f2C = f2C;
            }

            dim3 gb((unsigned)chunks, (unsigned)mb);
            if (fused_fft) {
                if (d_valid_eff) {
                    k_zoom_boxcar_fstat_b4_quad<1, 1><<<gb, 128, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, d_valid_eff, n_words,
                        bs->stride, a, len, mb, qcfg, (float *)d_acc4, g_z_done_dev, ffft);
                } else {
                    k_zoom_boxcar_fstat_b4_quad<0, 1><<<gb, 128, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, NULL, n_words,
                        bs->stride, a, len, mb, qcfg, (float *)d_acc4, g_z_done_dev, ffft);
                }
                total_zoom_samp += (uint64_t)Bq * (uint64_t)len;
                if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Bq))) != VN_OK) break;
                r += Bq;
                continue;
            } else {
                if (d_valid_eff) {
                    k_zoom_boxcar_fstat_b4_quad<1, 0><<<gb, 128, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, d_valid_eff, n_words,
                        bs->stride, a, len, mb, qcfg, (float *)d_acc4, NULL, ffft);
                } else {
                    k_zoom_boxcar_fstat_b4_quad<0, 0><<<gb, 128, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, NULL, n_words,
                        bs->stride, a, len, mb, qcfg, (float *)d_acc4, NULL, ffft);
                }
            }
            total_zoom_samp += (uint64_t)Bq * (uint64_t)len;

            if (log2L >= 4) {
                vn_zoom_ext4_t ext;
                for (int32_t bi = 0; bi < Bq; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    ext.bin_lo[bi] = req[r + bi].bin_lo;
                    ext.bin_hi[bi] = req[r + bi].bin_hi;
                    ext.k_center[bi] = req[r + bi].bin_lo + nbi / 2;
                    ext.dst_row[bi] = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                    if (!is_complex && nbi > 0) total_fstat += (uint64_t)nbi;
                }
                unsigned tpb = (unsigned)(lfft >> 1);
                if (tpb < 32u) tpb = 32u;
                k_zoom_fft_extract_smem_f32<<<(unsigned)Bq, tpb, 0, stream>>>(
                    (const float *)d_acc4, Bq, (int32_t)mb, (int32_t)lfft, log2L,
                    out->k0[s], g->pad_bins, df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, ext);
                if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Bq))) != VN_OK) break;
            } else {
                void *d_fft = NULL;
                if ((st = vn_gpu_scratch_get(0, (size_t)Bq * (size_t)(2 * lfft) * sizeof(cufftComplex), &d_fft)) != VN_OK) break;
                for (int32_t bi = 0; bi < Bq; bi++) {
                    k_zoom_pack_fstat_f32<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                        (const float *)d_acc4 + (size_t)bi * (size_t)(4 * mb), mb, lfft,
                        (cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft));
                }
                cufftHandle plan;
                if ((st = vn_gpu_cufft_plan_get(lfft, 2 * Bq, CUFFT_FORWARD, &plan)) != VN_OK) break;
                cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                if (cr != CUFFT_SUCCESS) {
                    st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                    break;
                }
                if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * Bq))) != VN_OK) break;
                for (int32_t bi = 0; bi < Bq; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    int64_t kc = req[r + bi].bin_lo + nbi / 2;
                    float *dst_row = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                    if (nbi > 0) {
                        k_zoom_extract_fstat<<<(unsigned)((nbi + 255) / 256), 256, 0, stream>>>(
                            (const cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft), lfft,
                            req[r + bi].bin_lo, req[r + bi].bin_hi, kc, out->k0[s], g->pad_bins,
                            df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, dst_row);
                        if (!is_complex) total_fstat += (uint64_t)nbi;
                    }
                }
            }
            r += Bq;
            continue;
        }

        /* Group 4 consecutive linear-phase narrow requests sharing (s, mb) -> single DRAM pass, 0 spills! */
        int32_t B = 1;
        if (linear_phase && mb <= 4096 && r + 4 <= n_req) {
            int ok4 = 1;
            for (int32_t bi = 1; bi < 4; bi++) {
                int32_t s2 = req[r + bi].seg, c2 = req[r + bi].col;
                if (s2 != s || !out->seg_active[s2] || out->col_fd[c2] != 0.0 || out->col_fdd[c2] != 0.0) { ok4 = 0; break; }
                int64_t nb2 = req[r + bi].bin_hi - req[r + bi].bin_lo;
                int64_t mb2 = (len > 0) ? gpu_choose_zoom_mb(nb2, P, len) : 8;
                if (mb2 != mb) { ok4 = 0; break; }
            }
            if (ok4) B = 4;
        }

        if (B == 4) {
            const int use_reg4 = (n_chan == 2 && n_det == 1 && ((bs->stride & 3) == 0)) ? 1 : 0;
            const int fused_fft = (use_reg4 && log2L >= 4 && log2L <= 8) ? 1 : 0;
            int64_t per_box = (len + mb - 1) / mb;
            int32_t chunks;
            if (use_reg4) {
                if (mb >= target_blks_reg) {
                    chunks = 1;
                } else {
                    int32_t target_ch = (int32_t)((target_blks_reg + mb - 1) / mb);
                    int32_t max_ch = (int32_t)((per_box + 4095) / 4096);
                    chunks = (target_ch < max_ch) ? target_ch : max_ch;
                    if (chunks > max_chunks_sm) chunks = max_chunks_sm;
                    if (chunks < 1) chunks = 1;
                }
            } else {
                int32_t target_ch = (int32_t)((target_blks_gen + mb - 1) / mb);
                int32_t max_ch = (int32_t)((per_box + 4095) / 4096);
                chunks = (target_ch < max_ch) ? target_ch : max_ch;
                if (mb >= target_blks_gen && per_box <= 8192) chunks = 1;
                if (chunks > max_chunks_sm) chunks = max_chunks_sm;
                if (chunks < 1) chunks = 1;
            }

            vn_zoom_batch4_t cfg;
            const int64_t jump_samp = (int64_t)chunks * (use_reg4 ? 128LL : 256LL) * 4LL - 3LL;
            for (int32_t bi = 0; bi < 4; bi++) {
                int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                int64_t kc = req[r + bi].bin_lo + nbi / 2;
                double fc = (double)kc * df;
                double d1_cyc = -fc * bs->dt;
                cfg.ph0[bi] = zoom_frac_to_u64(-fc * t_start);
                cfg.dph[bi] = zoom_frac_to_u64(d1_cyc);
                double d1_f = d1_cyc - floor(d1_cyc);
                cfg.dr1[bi] = (float)cos(2.0 * M_PI * d1_f);
                cfg.di1[bi] = (float)sin(2.0 * M_PI * d1_f);
                double dj_cyc = d1_cyc * (double)jump_samp;
                double dj_f = dj_cyc - floor(dj_cyc);
                cfg.drj[bi] = (float)cos(2.0 * M_PI * dj_f);
                cfg.dij[bi] = (float)sin(2.0 * M_PI * dj_f);
            }

            double A = out->abc[s * 3 + 0], Bv = out->abc[s * 3 + 1], C = out->abc[s * 3 + 2];
            double D = A * Bv - C * C;
            float fA  = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
            float fB  = (!is_complex && D > 0.0) ? (float)(2.0 * Bv / D) : 0.0f;
            float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;
            double T_act = (double)len * bs->dt;
            double dt_box = T_act / (double)mb;
            double df_z = 1.0 / ((double)lfft * dt_box);

            void *d_acc4 = NULL;
            size_t acc_bytes = (size_t)4 * (size_t)(4 * mb) * (use_reg4 ? sizeof(float) : sizeof(double));
            if ((st = vn_gpu_scratch_get(1, acc_bytes, &d_acc4)) != VN_OK) break;
            if (chunks > 1) cudaMemsetAsync(d_acc4, 0, acc_bytes, stream);

            vn_zoom_fused_fft_t ffft;
            memset(&ffft, 0, sizeof(ffft));
            if (fused_fft) {
                if (!g_z_done_dev) {
                    void *dp = NULL;
                    if ((st = vn_gpu_alloc(256, &dp)) != VN_OK) break;
                    cudaMemsetAsync(dp, 0, 256, stream);
                    g_z_done_dev = (int *)dp;
                }
                for (int32_t bi = 0; bi < 4; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    ffft.bin_lo[bi] = req[r + bi].bin_lo;
                    ffft.bin_hi[bi] = req[r + bi].bin_hi;
                    ffft.k_center[bi] = req[r + bi].bin_lo + nbi / 2;
                    ffft.dst_row[bi] = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                    if (!is_complex && nbi > 0) total_fstat += (uint64_t)nbi;
                }
                ffft.k0_s = out->k0[s];
                ffft.pad_bins = g->pad_bins;
                ffft.lfft = (int32_t)lfft;
                ffft.log2L = log2L;
                ffft.is_complex = is_complex;
                ffft.df = df;
                ffft.df_z = df_z;
                ffft.t_start = t_start;
                ffft.dt_box = dt_box;
                ffft.fA = fA; ffft.fB = fB; ffft.f2C = f2C;
            }

            dim3 gb((unsigned)chunks, (unsigned)mb);
            if (use_reg4) {
                if (fused_fft) {
                    if (d_valid_eff) {
                        k_zoom_boxcar_fstat_b4_reg<1, 1><<<gb, 128, 0, stream>>>(
                            (const float *)d_re, (const float *)d_im, d_valid_eff, n_words,
                            bs->stride, a, len, mb, cfg, (float *)d_acc4, g_z_done_dev, ffft);
                    } else {
                        k_zoom_boxcar_fstat_b4_reg<0, 1><<<gb, 128, 0, stream>>>(
                            (const float *)d_re, (const float *)d_im, NULL, n_words,
                            bs->stride, a, len, mb, cfg, (float *)d_acc4, g_z_done_dev, ffft);
                    }
                    total_zoom_samp += (uint64_t)B * (uint64_t)len;
                    if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * B))) != VN_OK) break;
                    r += B;
                    continue;
                } else {
                    if (d_valid_eff) {
                        k_zoom_boxcar_fstat_b4_reg<1, 0><<<gb, 128, 0, stream>>>(
                            (const float *)d_re, (const float *)d_im, d_valid_eff, n_words,
                            bs->stride, a, len, mb, cfg, (float *)d_acc4, NULL, ffft);
                    } else {
                        k_zoom_boxcar_fstat_b4_reg<0, 0><<<gb, 128, 0, stream>>>(
                            (const float *)d_re, (const float *)d_im, NULL, n_words,
                            bs->stride, a, len, mb, cfg, (float *)d_acc4, NULL, ffft);
                    }
                }
            } else {
                k_zoom_boxcar_fstat_b4<<<gb, 256, 0, stream>>>(
                    (const float *)d_re, (const float *)d_im, (const float *)d_w, d_valid_eff,
                    n_det, n_chan, bs->stride, n_words, a, len, mb, cfg, (double *)d_acc4);
            }
            total_zoom_samp += (uint64_t)B * (uint64_t)len;

            if (log2L >= 4) {
                vn_zoom_ext4_t ext;
                for (int32_t bi = 0; bi < B; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    ext.bin_lo[bi] = req[r + bi].bin_lo;
                    ext.bin_hi[bi] = req[r + bi].bin_hi;
                    ext.k_center[bi] = req[r + bi].bin_lo + nbi / 2;
                    ext.dst_row[bi] = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                    if (!is_complex && nbi > 0) total_fstat += (uint64_t)nbi;
                }
                unsigned tpb = (unsigned)(lfft >> 1);
                if (tpb < 32u) tpb = 32u;
                if (use_reg4) {
                    k_zoom_fft_extract_smem_f32<<<(unsigned)B, tpb, 0, stream>>>(
                        (const float *)d_acc4, B, (int32_t)mb, (int32_t)lfft, log2L,
                        out->k0[s], g->pad_bins, df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, ext);
                } else {
                    k_zoom_fft_extract_smem<<<(unsigned)B, tpb, 0, stream>>>(
                        (const double *)d_acc4, B, (int32_t)mb, (int32_t)lfft, log2L,
                        out->k0[s], g->pad_bins, df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, ext);
                }
                if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * B))) != VN_OK) break;
            } else {
                void *d_fft = NULL;
                if ((st = vn_gpu_scratch_get(0, (size_t)4 * (size_t)(2 * lfft) * sizeof(cufftComplex), &d_fft)) != VN_OK) break;
                for (int32_t bi = 0; bi < B; bi++) {
                    if (use_reg4) {
                        k_zoom_pack_fstat_f32<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                            (const float *)d_acc4 + (size_t)bi * (size_t)(4 * mb), mb, lfft,
                            (cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft));
                    } else {
                        k_zoom_pack_fstat<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                            (const double *)d_acc4 + (size_t)bi * (size_t)(4 * mb), mb, lfft,
                            (cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft));
                    }
                }
                cufftHandle plan;
                if ((st = vn_gpu_cufft_plan_get(lfft, 2 * B, CUFFT_FORWARD, &plan)) != VN_OK) break;
                cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                if (cr != CUFFT_SUCCESS) {
                    st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                    break;
                }
                if ((st = vn_count_fft(cnt, lfft, (uint64_t)(2 * B))) != VN_OK) break;
                for (int32_t bi = 0; bi < B; bi++) {
                    int32_t ci = req[r + bi].col;
                    int64_t nbi = req[r + bi].bin_hi - req[r + bi].bin_lo;
                    int64_t kc = req[r + bi].bin_lo + nbi / 2;
                    float *dst_row = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)ci) * (size_t)g->stride * (is_complex ? 4u : 1u);
                    if (nbi > 0) {
                        k_zoom_extract_fstat<<<(unsigned)((nbi + 255) / 256), 256, 0, stream>>>(
                            (const cufftComplex *)d_fft + (size_t)bi * (size_t)(2 * lfft), lfft,
                            req[r + bi].bin_lo, req[r + bi].bin_hi, kc, out->k0[s], g->pad_bins,
                            df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, dst_row);
                        if (!is_complex) total_fstat += (uint64_t)nbi;
                    }
                }
            }
            r += B;
            continue;
        }

        int64_t k_center = req[r].bin_lo + nb / 2;
        double f_center = (double)k_center * df;

        uint64_t ph0_u64 = linear_phase ? zoom_frac_to_u64(-f_center * t_start) : 0ULL;
        uint64_t dph_u64 = linear_phase ? zoom_frac_to_u64(-f_center * bs->dt) : 0ULL;

        double A = out->abc[s * 3 + 0], Bv = out->abc[s * 3 + 1], C = out->abc[s * 3 + 2];
        double D = A * Bv - C * C;
        float fA  = (!is_complex && D > 0.0) ? (float)(2.0 * A / D) : 0.0f;
        float fB  = (!is_complex && D > 0.0) ? (float)(2.0 * Bv / D) : 0.0f;
        float f2C = (!is_complex && D > 0.0) ? (float)(-4.0 * C / D) : 0.0f;
        double T_act = (double)len * bs->dt;
        double dt_box = T_act / (double)mb;
        double df_z = 1.0 / ((double)lfft * dt_box);
        float *dst_row = (float *)d_out + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)g->stride * (is_complex ? 4u : 1u);

        if (mb <= 4096) {
            void *d_acc4 = NULL;
            size_t acc_bytes = (size_t)(4 * mb) * sizeof(double);
            if ((st = vn_gpu_scratch_get(1, acc_bytes, &d_acc4)) != VN_OK) break;
            int64_t per_box = (len + mb - 1) / mb;
            int32_t target_ch = (int32_t)((target_blks_gen + mb - 1) / mb);
            int32_t max_ch = (int32_t)((per_box + 4095) / 4096);
            int32_t chunks = (target_ch < max_ch) ? target_ch : max_ch;
            if (mb >= target_blks_gen && per_box <= 8192) chunks = 1;
            if (chunks > max_chunks_sm) chunks = max_chunks_sm;
            if (chunks < 1) chunks = 1;
            if (chunks > 1) cudaMemsetAsync(d_acc4, 0, acc_bytes, stream);

            dim3 gb((unsigned)chunks, (unsigned)mb);
            k_zoom_boxcar_fstat<<<gb, 256, 0, stream>>>(
                (const float *)d_re, (const float *)d_im, (const float *)d_w, d_valid_eff,
                n_det, n_chan, bs->stride, n_words, a, len, mb, t_start, bs->dt, f_center, fdc, fddc,
                linear_phase, ph0_u64, dph_u64, (double *)d_acc4);
            total_zoom_samp += (uint64_t)len;

            if (log2L >= 4) {
                vn_zoom_ext4_t ext;
                ext.bin_lo[0] = req[r].bin_lo; ext.bin_hi[0] = req[r].bin_hi;
                ext.k_center[0] = k_center; ext.dst_row[0] = dst_row;
                unsigned tpb = (unsigned)(lfft >> 1);
                if (tpb < 32u) tpb = 32u;
                k_zoom_fft_extract_smem<<<1, tpb, 0, stream>>>(
                    (const double *)d_acc4, 1, (int32_t)mb, (int32_t)lfft, log2L,
                    out->k0[s], g->pad_bins, df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, ext);
                if ((st = vn_count_fft(cnt, lfft, 2)) != VN_OK) break;
                if (!is_complex && nb > 0) total_fstat += (uint64_t)nb;
                r++;
                continue;
            }
            void *d_fft = NULL;
            if ((st = vn_gpu_scratch_get(0, (size_t)(2 * lfft) * sizeof(cufftComplex), &d_fft)) != VN_OK) break;
            k_zoom_pack_fstat<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                (const double *)d_acc4, mb, lfft, (cufftComplex *)d_fft);
            cufftHandle plan;
            if ((st = vn_gpu_cufft_plan_get(lfft, 2, CUFFT_FORWARD, &plan)) != VN_OK) break;
            cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
            if (cr != CUFFT_SUCCESS) {
                st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                break;
            }
            if ((st = vn_count_fft(cnt, lfft, 2)) != VN_OK) break;
            if (nb > 0) {
                k_zoom_extract_fstat<<<(unsigned)((nb + 255) / 256), 256, 0, stream>>>(
                    (const cufftComplex *)d_fft, lfft, req[r].bin_lo, req[r].bin_hi, k_center, out->k0[s], g->pad_bins,
                    df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, dst_row);
                if (!is_complex) total_fstat += (uint64_t)nb;
            }
            r++;
            continue;
        } else {
            void *d_fft = NULL;
            if ((st = vn_gpu_scratch_get(0, (size_t)(2 * lfft) * sizeof(cufftComplex), &d_fft)) != VN_OK) break;
            const int pruned_p2 = (mb == len && linear_phase && n_chan == 2 && n_det == 1 && is_complex &&
                                   lfft >= 4194304 && (lfft & 1) == 0 && len <= (lfft >> 1)) ? 1 : 0;
            const int64_t M_fft = pruned_p2 ? (lfft >> 1) : lfft;
            if (pruned_p2) {
                double step256 = -256.0 * f_center * bs->dt;
                double s256f = step256 - floor(step256);
                float dr256 = (float)cos(2.0 * M_PI * s256f);
                float di256 = (float)sin(2.0 * M_PI * s256f);
                double tw_cyc = -1.0 / (double)lfft;
                uint64_t dph_tw = zoom_frac_to_u64(tw_cyc);
                double tw256 = 256.0 * tw_cyc;
                double tw256f = tw256 - floor(tw256);
                float tr256 = (float)cos(2.0 * M_PI * tw256f);
                float ti256 = (float)sin(2.0 * M_PI * tw256f);
                unsigned gx = (unsigned)((M_fft + 1023) / 1024);
                if (d_valid_eff) {
                    k_zoom_boxcar_fstat_wide_1to1_p2<1><<<gx, 256, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, d_valid_eff, bs->stride, n_words,
                        a, len, M_fft, ph0_u64, dph_u64, dr256, di256, dph_tw, tr256, ti256, (cufftComplex *)d_fft);
                } else {
                    k_zoom_boxcar_fstat_wide_1to1_p2<0><<<gx, 256, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, NULL, bs->stride, n_words,
                        a, len, M_fft, ph0_u64, dph_u64, dr256, di256, dph_tw, tr256, ti256, (cufftComplex *)d_fft);
                }
            } else if (mb == len && linear_phase && n_chan == 2 && n_det == 1) {
                double step256 = -256.0 * f_center * bs->dt;
                double s256f = step256 - floor(step256);
                float dr256 = (float)cos(2.0 * M_PI * s256f);
                float di256 = (float)sin(2.0 * M_PI * s256f);
                unsigned gx = (unsigned)((lfft + 1023) / 1024);
                if (d_valid_eff) {
                    k_zoom_boxcar_fstat_wide_1to1<1><<<gx, 256, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, d_valid_eff, bs->stride, n_words,
                        a, len, lfft, ph0_u64, dph_u64, dr256, di256, (cufftComplex *)d_fft);
                } else {
                    k_zoom_boxcar_fstat_wide_1to1<0><<<gx, 256, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, NULL, bs->stride, n_words,
                        a, len, lfft, ph0_u64, dph_u64, dr256, di256, (cufftComplex *)d_fft);
                }
            } else {
                k_zoom_boxcar_fstat_wide<<<(unsigned)((lfft + 255) / 256), 256, 0, stream>>>(
                    (const float *)d_re, (const float *)d_im, (const float *)d_w, d_valid_eff,
                    n_det, n_chan, bs->stride, n_words, a, len, mb, lfft, t_start, bs->dt, f_center, fdc, fddc,
                    linear_phase, ph0_u64, dph_u64, (cufftComplex *)d_fft);
            }
            total_zoom_samp += (uint64_t)len;

            cufftHandle plan;
            if (pruned_p2) {
                if ((st = vn_gpu_cufft_plan_get(M_fft, 4, CUFFT_FORWARD, &plan)) != VN_OK) break;
                cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                if (cr != CUFFT_SUCCESS) {
                    st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                    break;
                }
            } else if (lfft > 4194304) {
                if ((st = vn_gpu_cufft_plan_get(lfft, 1, CUFFT_FORWARD, &plan)) != VN_OK) break;
                cufftResult cr1 = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                cufftResult cr2 = (cr1 == CUFFT_SUCCESS)
                    ? cufftExecC2C(plan, (cufftComplex *)d_fft + lfft, (cufftComplex *)d_fft + lfft, CUFFT_FORWARD)
                    : cr1;
                if (cr2 != CUFFT_SUCCESS) {
                    st = vn_gpu_report_cufft_err("gpu_zoom/large_cufftExecC2C", (int)cr2);
                    break;
                }
            } else {
                if ((st = vn_gpu_cufft_plan_get(lfft, 2, CUFFT_FORWARD, &plan)) != VN_OK) break;
                cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                if (cr != CUFFT_SUCCESS) {
                    st = vn_gpu_report_cufft_err("gpu_zoom/cufftExecC2C", (int)cr);
                    break;
                }
            }
            if ((st = vn_count_fft(cnt, lfft, 2)) != VN_OK) break;
            if (nb > 0) {
                if (is_complex) {
                    double inv_df_z = df / df_z;
                    int64_t a0 = llabs(req[r].bin_lo - k_center);
                    int64_t a1 = llabs(req[r].bin_hi - 1 - k_center);
                    int64_t max_k = (a0 > a1) ? a0 : a1;
                    int32_t fast_wrap = (((double)max_k * inv_df_z + 2.0) < (double)lfft) ? 1 : 0;
                    double c_phase = -df * (t_start + 0.5 * dt_box);
                    uint64_t ph0_ext = zoom_frac_to_u64((double)(req[r].bin_lo - k_center) * c_phase);
                    uint64_t dph_ext = zoom_frac_to_u64(c_phase);
                    double step256 = 256.0 * c_phase;
                    double s256f = step256 - floor(step256);
                    float dr256 = (float)cos(2.0 * M_PI * s256f);
                    float di256 = (float)sin(2.0 * M_PI * s256f);
                    k_zoom_extract_fstat_c4<<<(unsigned)((nb + 1023) / 1024), 256, 0, stream>>>(
                        (const cufftComplex *)d_fft, lfft, M_fft, pruned_p2, req[r].bin_lo, nb, k_center,
                        out->k0[s], g->pad_bins, inv_df_z, fast_wrap, ph0_ext, dph_ext, dr256, di256, (float4 *)dst_row);
                } else {
                    k_zoom_extract_fstat<<<(unsigned)((nb + 255) / 256), 256, 0, stream>>>(
                        (const cufftComplex *)d_fft, lfft, req[r].bin_lo, req[r].bin_hi, k_center, out->k0[s], g->pad_bins,
                        df, df_z, t_start, dt_box, is_complex, fA, fB, f2C, dst_row);
                    total_fstat += (uint64_t)nb;
                }
            }
            r++;
        }
    }

    if (is_complex && any_abc_miss) {
        cudaError_t ce_abc = cudaStreamSynchronize(stream_abc);
        if (ce_abc != cudaSuccess && st == VN_OK)
            st = vn_gpu_report_cuda_err("gpu_zoom/abc_sync", (int)ce_abc, VN_EINTERNAL);
        if (st == VN_OK) {
            for (int32_t s = 0; s < g->n_seg; s++) {
                if (!touched[s] || seg_abc_cached[s]) continue;
                int64_t a = g->j0[s], len = g->j1[s] - a;
                const double *hs = h_abc_all + (size_t)s * 4u;
                unsigned long long h_ninv = 0ULL;
                memcpy(&h_ninv, hs + 3, sizeof(unsigned long long));
                out->abc[s * 3 + 0] = hs[0];
                out->abc[s * 3 + 1] = hs[1];
                out->abc[s * 3 + 2] = hs[2];
                uint8_t act = (uint8_t)(len > 0 && (hs[0] > 0.0 || hs[1] > 0.0));
                out->seg_active[s] = act;
                if (!act && len > 0) {
                    size_t seg_bytes = (size_t)n_col * (size_t)g->stride * 4u * sizeof(float);
                    cudaMemsetAsync((char *)d_out + (size_t)s * seg_bytes, 0, seg_bytes, stream);
                }
                vn_zoom_abc_ent_t *e = &g_z_abc[g_z_abc_next];
                g_z_abc_next = (g_z_abc_next + 1) % VN_ZOOM_ABC_CACHE_MAX;
                e->valid = 1; e->w_host = bs->weight; e->v_host = bs->valid;
                e->d_w = d_w; e->d_valid = d_valid; e->w_gen = w_gen; e->v_gen = v_gen;
                e->n_det = n_det; e->merged = bs->merged;
                e->bs_stride = bs->stride; e->a = a; e->len = len;
                e->A = hs[0]; e->B = hs[1]; e->C = hs[2]; e->n_inv = h_ninv;
            }
        }
    }
    if (own_h_abc) free(h_abc_all);
    if (own_flags) {
        free(touched);
        free(seg_gapfree);
        free(seg_abc_cached);
    }

    if (st == VN_OK) {
        cudaError_t ce_last = cudaGetLastError();
        if (ce_last != cudaSuccess) {
            if (getenv("VN_GPU_DEBUG"))
                fprintf(stderr, "[gpu_zoom] cudaGetLastError=%d (%s)\n", (int)ce_last, cudaGetErrorString(ce_last));
            st = vn_gpu_report_cuda_err("gpu_zoom/kernel", (int)ce_last, VN_EINTERNAL);
        }
    }
    if (st == VN_OK) {
        int used_sparse_d2h = 0;
        if (vn_gpu_is_resident_mode() && out_bytes >= (64u << 10) && n_req > 0 && n_req <= 4096) {
            const size_t elem_f = is_complex ? 4u : 1u;
            size_t total_req_f = 0;
            int32_t n_desc = 0;
            for (int64_t ri = 0; ri < n_req; ri++) {
                int32_t rs = req[ri].seg;
                int64_t nb = req[ri].bin_hi - req[ri].bin_lo;
                if (out->seg_active[rs] && nb > 0) {
                    total_req_f += (size_t)nb * elem_f;
                    n_desc++;
                }
            }
            size_t req_bytes = total_req_f * sizeof(float);
            if (n_desc > 0 && req_bytes > 0 && req_bytes * 4u < out_bytes) {
                vn_zoom_pack_desc_t stk_desc[256];
                vn_zoom_pack_desc_t *h_desc = (n_desc <= 256)
                    ? stk_desc
                    : (vn_zoom_pack_desc_t *)malloc((size_t)n_desc * sizeof(vn_zoom_pack_desc_t));
                size_t desc_bytes = (size_t)n_desc * sizeof(vn_zoom_pack_desc_t);
                void *d_desc = NULL, *d_pack = NULL;
                float *h_pack = NULL;
                int own_h_pack = 0;
                if (h_desc &&
                    vn_gpu_scratch_get(3, desc_bytes, &d_desc) == VN_OK &&
                    vn_gpu_scratch_get(0, req_bytes, &d_pack) == VN_OK) {
                    h_pack = (float *)((req_bytes <= (4ULL << 20)) ? vn_gpu_staging_get(req_bytes) : NULL);
                    if (!h_pack) {
                        h_pack = (float *)malloc(req_bytes);
                        own_h_pack = 1;
                    }
                    if (h_pack) {
                        size_t off_f = 0;
                        int32_t di = 0;
                        for (int64_t ri = 0; ri < n_req; ri++) {
                            int32_t rs = req[ri].seg;
                            int32_t rc = req[ri].col;
                            int64_t nb = req[ri].bin_hi - req[ri].bin_lo;
                            if (!out->seg_active[rs] || nb <= 0) continue;
                            int64_t slot0 = (req[ri].bin_lo - out->k0[rs]) + (int64_t)g->pad_bins;
                            size_t row_off = ((size_t)rs * (size_t)n_col + (size_t)rc) * (size_t)g->stride;
                            size_t nf = (size_t)nb * elem_f;
                            h_desc[di].src_off_f = (row_off + (size_t)slot0) * elem_f;
                            h_desc[di].pack_off_f = off_f;
                            h_desc[di].n_floats = (int64_t)nf;
                            off_f += nf;
                            di++;
                        }
                        cudaMemcpyAsync(d_desc, h_desc, desc_bytes, cudaMemcpyHostToDevice, stream);
                        k_zoom_pack_sparse_d2h<<<(unsigned)n_desc, 128, 0, stream>>>(
                            (const float *)d_out, (const vn_zoom_pack_desc_t *)d_desc, n_desc, (float *)d_pack);
                        cudaError_t ce_d2h = cudaMemcpyAsync(h_pack, d_pack, req_bytes, cudaMemcpyDeviceToHost, stream);
                        cudaError_t ce_sy = (ce_d2h == cudaSuccess) ? cudaStreamSynchronize(stream) : ce_d2h;
                        if (ce_sy == cudaSuccess) {
                            for (int32_t dj = 0; dj < n_desc; dj++) {
                                memcpy(out->data + h_desc[dj].src_off_f, h_pack + h_desc[dj].pack_off_f,
                                       (size_t)h_desc[dj].n_floats * sizeof(float));
                            }
                            vn_gpu_res_commit_out(out->data, out_bytes, d_out, 1);
                            used_sparse_d2h = 1;
                        } else {
                            st = vn_gpu_report_cuda_err("gpu_zoom/sparse_d2h", (int)ce_sy, VN_EINTERNAL);
                        }
                    }
                }
                if (own_h_pack) free(h_pack);
                if (h_desc && h_desc != stk_desc) free(h_desc);
            }
        }
        if (st == VN_OK && !used_sparse_d2h) {
            if (!vn_gpu_is_resident_mode()) {
                cudaError_t ce_d2h = cudaMemcpyAsync(out->data, d_out, out_bytes, cudaMemcpyDeviceToHost, stream);
                if (ce_d2h != cudaSuccess) {
                    if (getenv("VN_GPU_DEBUG"))
                        fprintf(stderr, "[gpu_zoom] d2h fail=%d (%s)\n", (int)ce_d2h, cudaGetErrorString(ce_d2h));
                    st = vn_gpu_report_cuda_err("gpu_zoom/d2h", (int)ce_d2h, VN_EINTERNAL);
                }
            }
            cudaError_t ce_sy = cudaStreamSynchronize(stream);
            if (ce_sy != cudaSuccess) {
                if (getenv("VN_GPU_DEBUG"))
                    fprintf(stderr, "[gpu_zoom] sync fail=%d (%s)\n", (int)ce_sy, cudaGetErrorString(ce_sy));
                if (st == VN_OK) st = vn_gpu_report_cuda_err("gpu_zoom/out_sync", (int)ce_sy, VN_EINTERNAL);
            }
            if (st == VN_OK) {
                vn_gpu_res_commit_out(out->data, out_bytes, d_out, !vn_gpu_is_resident_mode());
            }
        }
    }

    if (own_req_sorted) free(req_sorted);
    if (st == VN_OK) {
        vn_count(cnt, VN_U_ZOOM_SAMPLE, total_zoom_samp);
        vn_count(cnt, VN_U_FSTAT_BIN, total_fstat);
    }
    return st;
}
