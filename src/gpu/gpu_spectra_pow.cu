/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_spectra_pow.cu -- CUDA implementations of power spectra providers (Lever 5):
 *   - spectra/fft_seg (`cuda_fft_seg`): plain batched cuFFT + gap-aware 2*|X|^2/n_valid
 *   - spectra/dib     (`cuda_dib`):     batched cuFFT + 2-tap interbin + exact gap-aware (e_bin, e_half)
 *   - spectra/h4      (`cuda_h4`):      batched cuFFT + 4-tap half-bin + exact gap-aware (e_bin, e_half)
 *   - spectra/sc_a    (`cuda_sc_a`):    batched cuFFT + GPU-built symmetric spectral chirp filters (g, h)
 *                                       + exact gap-aware (e_b, e_h) + fused multi-detector extraction.
 *
 * All four providers operate natively on GPU-resident bandseries (zero H2D after gpu_prep_wls) and
 * leave output power spectra GPU-resident in tile resident mode (zero D2H before INCOH_DIRECT /
 * INCOH_TREE / MAXPLUS_TRACK). Exact at fp32 tolerance, zero --use_fast_math.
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
extern "C" {
#include "../exec/gapseg.h"
}

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ---- device helpers --------------------------------------------------------------------------------------------- */
__device__ __forceinline__ int dev_bs_valid(const uint64_t *valid, int32_t d, int64_t n_words, int64_t j) {
    if (!valid) return 1;
    uint64_t w = valid[(size_t)d * (size_t)n_words + (size_t)(j >> 6)];
    return (int)((w >> (j & 63)) & 1ULL);
}

__device__ __forceinline__ int64_t dev_wrap_bin(int64_t k, int64_t Nf) {
    int64_t r = k % Nf;
    return (r < 0) ? (r + Nf) : r;
}

typedef struct {
    int32_t seg;
    int32_t det;
    int64_t j0;
    int64_t len;
    double u_fft;
    float step_f; /* (float)(-u_fft / (double)Nf), precomputed on host (zero fp64 div on GPU!) */
    int32_t _pad;
} vn_pow_task_t;

static uint64_t pow_frac_to_u64(double x) {
    double f = x - floor(x);
    double scaled = f * 4294967296.0;
    double hi = floor(scaled);
    double lo = floor((scaled - hi) * 4294967296.0 + 0.5);
    uint64_t uhi = (uint64_t)hi;
    uint64_t ulo = (uint64_t)lo;
    if (ulo >= 4294967296ULL) { uhi += 1ULL; ulo = 0ULL; }
    return (uhi << 32) | ulo;
}

/* ---- shared kernel 1: subbin ramp + fold + zero-pad into batched cuFFT buffer ----------------------------------- */
__global__ void k_pow_prep_fft(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                               int64_t bs_stride, int32_t bs_n_chan,
                               const vn_pow_task_t *__restrict__ tasks, int32_t n_tasks,
                               int64_t Nf, cufftComplex *__restrict__ fft_buf) {
    int32_t t = (int32_t)blockIdx.y;
    int64_t r = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (t >= n_tasks || r >= Nf) return;

    const vn_pow_task_t T = tasks[t];
    if (r >= T.len) {
        fft_buf[(size_t)t * (size_t)Nf + (size_t)r] = make_float2(0.0f, 0.0f);
        return;
    }
    const size_t row_off = (size_t)T.det * (size_t)bs_n_chan * (size_t)bs_stride + (size_t)T.j0;
    const float *re = bs_re + row_off;
    const float *im = bs_im + row_off;

    float sr = 0.0f, si = 0.0f;
    if (T.u_fft == 0.0) {
        for (int64_t j = r; j < T.len; j += Nf) {
            sr += __ldg(re + j);
            si += __ldg(im + j);
        }
    } else {
        const float step_f = T.step_f;
        for (int64_t j = r; j < T.len; j += Nf) {
            float rr, ri;
            sincospif(2.0f * (step_f * (float)j), &ri, &rr);
            float xr = __ldg(re + j), xi = __ldg(im + j);
            sr = fmaf(xr, rr, fmaf(-xi, ri, sr));
            si = fmaf(xr, ri, fmaf( xi, rr, si));
        }
    }
    fft_buf[(size_t)t * (size_t)Nf + (size_t)r] = make_float2(sr, si);
}

/* ---- pruned P_eff x M subbin ramp + twiddle fanout for fft_seg (len <= M = Nf / P_eff) -------------------------- */
__global__ void k_pow_prep_pruned(const float *__restrict__ bs_re, const float *__restrict__ bs_im,
                                  int64_t bs_stride, int32_t bs_n_chan,
                                  const vn_pow_task_t *__restrict__ tasks, int32_t n_tasks,
                                  int64_t M, int32_t P_eff, uint64_t invNf_u64,
                                  cufftComplex *__restrict__ fft_buf) {
    int32_t t = (int32_t)blockIdx.y;
    int64_t j = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (t >= n_tasks || j >= M) return;

    const vn_pow_task_t T = tasks[t];
    size_t plane = (size_t)t * (size_t)P_eff * (size_t)M + (size_t)j;
    if (j >= T.len) {
        for (int32_t p = 0; p < P_eff; p++) {
            fft_buf[plane + (size_t)p * (size_t)M] = make_float2(0.0f, 0.0f);
        }
        return;
    }
    const size_t row_off = (size_t)T.det * (size_t)bs_n_chan * (size_t)bs_stride + (size_t)T.j0;
    float xr = __ldg(bs_re + row_off + (size_t)j);
    float xi = __ldg(bs_im + row_off + (size_t)j);
    if (T.u_fft != 0.0) {
        float rr, ri;
        sincospif(2.0f * (T.step_f * (float)j), &ri, &rr);
        float nr = fmaf(xr, rr, -xi * ri);
        float ni = fmaf(xr, ri,  xi * rr);
        xr = nr; xi = ni;
    }
    fft_buf[plane] = make_float2(xr, xi);

    uint64_t tw_u64 = (uint64_t)j * invNf_u64;
    float wi, wr;
    sincospif(-(float)(uint32_t)(tw_u64 >> 32) * 4.6566128730773926e-10f, &wi, &wr);
    float pr = wr, pi = wi;
    for (int32_t p = 1; p < P_eff; p++) {
        fft_buf[plane + (size_t)p * (size_t)M] = make_float2(fmaf(xr, pr, -xi * pi), fmaf(xr, pi, xi * pr));
        if (p + 1 < P_eff) {
            float nr = fmaf(pr, wr, -pi * wi);
            float ni = fmaf(pr, wi,  pi * wr);
            pr = nr; pi = ni;
        }
    }
}

/* ---- fft_seg: GPU per-(seg, det) n_valid reduction -------------------------------------------------------------- */
__global__ void k_fft_seg_nvalid(const uint64_t *__restrict__ valid, int64_t n_words,
                                 const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                 int32_t n_seg, int32_t n_det, int64_t *__restrict__ nvalid_out) {
    int32_t idx = (int32_t)blockIdx.x;
    int32_t s = idx / n_det;
    int32_t d = idx % n_det;
    if (s >= n_seg) return;

    int64_t a = j0_arr[s], b = j1_arr[s];
    int64_t len = b - a;
    int64_t loc = 0;
    if (!valid) {
        if (threadIdx.x == 0) nvalid_out[idx] = len;
        return;
    }
    /* 64-bit word popcount fast path (64x faster than bit-by-bit scan on 3.9M-sample segments) */
    const uint64_t *vrow = valid + (size_t)d * (size_t)n_words;
    int64_t w0 = a >> 6, w1 = (b - 1) >> 6;
    if (b > a) {
        if (w0 == w1) {
            if (threadIdx.x == 0) {
                uint64_t m0 = (~0ULL) << (a & 63);
                int rbits = (int)((b - 1) & 63);
                uint64_t m1 = (rbits == 63) ? ~0ULL : ((1ULL << (rbits + 1)) - 1ULL);
                loc = __popcll(vrow[w0] & m0 & m1);
            }
        } else {
            if (threadIdx.x == 0) {
                uint64_t m0 = (~0ULL) << (a & 63);
                int rbits = (int)((b - 1) & 63);
                uint64_t m1 = (rbits == 63) ? ~0ULL : ((1ULL << (rbits + 1)) - 1ULL);
                loc += __popcll(vrow[w0] & m0) + __popcll(vrow[w1] & m1);
            }
            for (int64_t w = w0 + 1 + threadIdx.x; w < w1; w += blockDim.x) {
                loc += __popcll(__ldg(vrow + w));
            }
        }
    }
    __shared__ int64_t sh[256];
    sh[threadIdx.x] = loc;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (threadIdx.x < off) sh[threadIdx.x] += sh[threadIdx.x + off];
        __syncthreads();
    }
    if (threadIdx.x == 0) nvalid_out[idx] = sh[0];
}

/* ---- 1-barrier warp-shuffle 64-bit popcount helper -------------------------------------------------------------- */
__device__ __forceinline__ int64_t dev_count_valid_block(const uint64_t *__restrict__ valid, int64_t n_words,
                                                         int32_t d, int64_t a, int64_t b) {
    int64_t loc = 0;
    if (!valid) {
        loc = (threadIdx.x == 0) ? ((b > a) ? (b - a) : 0) : 0;
    } else if (b > a) {
        const uint64_t *vrow = valid + (size_t)d * (size_t)n_words;
        int64_t w0 = a >> 6, w1 = (b - 1) >> 6;
        if (w0 == w1) {
            if (threadIdx.x == 0) {
                uint64_t m0 = (~0ULL) << (a & 63);
                int rbits = (int)((b - 1) & 63);
                uint64_t m1 = (rbits == 63) ? ~0ULL : ((1ULL << (rbits + 1)) - 1ULL);
                loc = __popcll(vrow[w0] & m0 & m1);
            }
        } else {
            if (threadIdx.x == 0) {
                uint64_t m0 = (~0ULL) << (a & 63);
                int rbits = (int)((b - 1) & 63);
                uint64_t m1 = (rbits == 63) ? ~0ULL : ((1ULL << (rbits + 1)) - 1ULL);
                loc += __popcll(vrow[w0] & m0) + __popcll(vrow[w1] & m1);
            }
            for (int64_t w = w0 + 1 + threadIdx.x; w < w1; w += blockDim.x) {
                loc += __popcll(__ldg(vrow + w));
            }
        }
    }
    unsigned mask = 0xFFFFFFFFu;
    for (int off = 16; off > 0; off >>= 1) loc += __shfl_down_sync(mask, loc, off);
    __shared__ int64_t sh_w[8];
    if ((threadIdx.x & 31) == 0) sh_w[threadIdx.x >> 5] = loc;
    __syncthreads();
    int64_t tot = 0;
    if (threadIdx.x == 0) {
        for (int i = 0; i < 8; i++) tot += sh_w[i];
        sh_w[0] = tot;
    }
    __syncthreads();
    return sh_w[0];
}

/* ---- fft_seg zero-sync norm kernel (runs on stream_xfer overlapped with cuFFT!) --------------------------------- */
__global__ void k_fft_seg_nvalid_sc(const uint64_t *__restrict__ valid, int64_t n_words,
                                    const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                    int32_t n_seg, int32_t n_det, int64_t min_valid,
                                    float *__restrict__ sc_out, uint8_t *__restrict__ act_out) {
    int32_t idx = (int32_t)blockIdx.x;
    int32_t s = idx / n_det;
    int32_t d = idx % n_det;
    if (s >= n_seg) return;
    int64_t nv = dev_count_valid_block(valid, n_words, d, j0_arr[s], j1_arr[s]);
    if (threadIdx.x == 0) {
        const int active = (nv >= min_valid) ? 1 : 0;
        sc_out[idx] = active ? (float)(2.0 / (double)nv) : 0.0f;
        act_out[idx] = active ? (uint8_t)1 : (uint8_t)0;
    }
}

/* ---- dib/h4 zero-sync fused norm kernel (O(len/64) fast path when gap-free, exact fp64 when gapped!) ------------ */
__global__ void k_dib_h4_norms_fused(const uint64_t *__restrict__ valid, int64_t n_words,
                                     const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                     const float *__restrict__ gh_full_arr,
                                     int32_t n_seg, int32_t n_det, int64_t Nf, int32_t is_h4,
                                     float *__restrict__ gb_out, float *__restrict__ gh_out,
                                     uint8_t *__restrict__ act_out) {
    int32_t idx = (int32_t)blockIdx.x;
    int32_t s = idx / n_det;
    int32_t d = idx % n_det;
    if (s >= n_seg) return;
    int64_t a = j0_arr[s], b = j1_arr[s];
    int64_t len = (b > a) ? (b - a) : 0;
    int64_t nv = dev_count_valid_block(valid, n_words, d, a, b);
    if (nv == 0) {
        if (threadIdx.x == 0) { gb_out[idx] = 0.0f; gh_out[idx] = 0.0f; act_out[idx] = 0; }
        return;
    }
    if (nv == len) {
        if (threadIdx.x == 0) {
            gb_out[idx] = (float)(2.0 / (double)len);
            gh_out[idx] = gh_full_arr[s];
            act_out[idx] = 1;
        }
        return;
    }
    /* Gapped segment: exact in-block fp64 Dirichlet sum */
    const double pi_over_N = M_PI / (double)Nf;
    double eh = 0.0;
    for (int64_t j = threadIdx.x; j < len; j += blockDim.x) {
        if (dev_bs_valid(valid, d, n_words, a + j)) {
            double jm = (double)(j % Nf);
            double s1 = sin(pi_over_N * jm);
            if (is_h4) {
                double s3 = sin(3.0 * pi_over_N * jm);
                double v = s3 + 3.0 * s1;
                eh += 0.2 * v * v;
            } else {
                eh += 2.0 * s1 * s1;
            }
        }
    }
    unsigned mask = 0xFFFFFFFFu;
    for (int off = 16; off > 0; off >>= 1) eh += __shfl_down_sync(mask, eh, off);
    __shared__ double sh_eh[8];
    if ((threadIdx.x & 31) == 0) sh_eh[threadIdx.x >> 5] = eh;
    __syncthreads();
    if (threadIdx.x == 0) {
        double tot = 0.0;
        for (int i = 0; i < 8; i++) tot += sh_eh[i];
        gb_out[idx] = (float)(2.0 / (double)nv);
        gh_out[idx] = (tot > 1.0e-12)
                          ? (float)(is_h4 ? (2.0 / (20.0 * tot)) : (2.0 / (2.0 * tot)))
                          : 0.0f;
        act_out[idx] = 1;
    }
}

/* ---- sc_a zero-sync gap-check & norm fill kernel (runs on stream_xfer overlapped with cuFFT!) ------------------- */
__global__ void k_sc_a_norms_check(const uint64_t *__restrict__ valid, int64_t n_words,
                                   const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                   const float *__restrict__ wb_full, const float *__restrict__ wh_full,
                                   int32_t n_seg, int32_t n_det, int32_t n_col, int64_t min_valid,
                                   float *__restrict__ wb_out, float *__restrict__ wh_out,
                                   uint8_t *__restrict__ act_out, int32_t *__restrict__ any_gap_out) {
    int32_t idx = (int32_t)blockIdx.x;
    int32_t s = idx / n_det;
    int32_t d = idx % n_det;
    if (s >= n_seg) return;
    int64_t a = j0_arr[s], b = j1_arr[s];
    int64_t len = (b > a) ? (b - a) : 0;
    int64_t nv = dev_count_valid_block(valid, n_words, d, a, b);
    const int active = (nv >= min_valid) ? 1 : 0;
    if (threadIdx.x == 0) {
        act_out[idx] = active ? (uint8_t)1 : (uint8_t)0;
        if (active && nv < len) atomicOr(any_gap_out, 1);
    }
    const size_t o_base = (size_t)idx * (size_t)n_col;
    const size_t f_base = (size_t)s * (size_t)n_col;
    for (int32_t c = threadIdx.x; c < n_col; c += blockDim.x) {
        wb_out[o_base + c] = active ? wb_full[f_base + c] : 0.0f;
        wh_out[o_base + c] = active ? wh_full[f_base + c] : 0.0f;
    }
}

/* ---- fp32 / centred-fp16 output store helper (prec.h R4: 2F - 4 in __half) -------------------------------------- */
template <typename OutT>
__device__ __forceinline__ void pow_store_out(OutT *dst, size_t idx, float val, float centre);

template <>
__device__ __forceinline__ void pow_store_out<float>(float *dst, size_t idx, float val, float) {
    dst[idx] = val;
}

template <>
__device__ __forceinline__ void pow_store_out<__half>(__half *dst, size_t idx, float val, float centre) {
    float c = val - centre;
    if (c > VN_GPU_FP16_MAX) c = VN_GPU_FP16_MAX;
    else if (c < VN_GPU_FP16_MIN) c = VN_GPU_FP16_MIN;
    dst[idx] = __float2half_rn(c);
}

/* ---- fft_seg: fused extract + multi-detector accumulate + replicate columns (zero 64-bit % Nf!) ----------------- */
template <typename OutT>
__global__ void k_fft_seg_extract(const cufftComplex *__restrict__ fft_buf,
                                  const int32_t *__restrict__ seg_task_idx, /* [batch_seg * n_det] or -1 */
                                  const float *__restrict__ seg_scale,      /* [batch_seg * n_det] */
                                  const int64_t *__restrict__ seg_kmod0,    /* [batch_seg]: ((k0 - pad_bins) % Nf + Nf) % Nf */
                                  const int32_t *__restrict__ seg_ids,      /* [batch_seg] */
                                  int32_t batch_seg, int32_t n_det, int32_t n_col,
                                  int64_t Nf, int64_t M, int32_t P_eff, int32_t log2P,
                                  int64_t row_len, int64_t stride, int32_t row_le_nf,
                                  float fp16_centre, OutT *__restrict__ out_data) {
    int32_t bs = (int32_t)blockIdx.y;
    int64_t i = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (bs >= batch_seg || i >= stride) return;

    int32_t s = seg_ids[bs];
    float acc = 0.0f;
    if (i < row_len) {
        int64_t km;
        if (row_le_nf) {
            km = seg_kmod0[bs] + i;
            if (km >= Nf) km -= Nf;
        } else {
            km = dev_wrap_bin(seg_kmod0[bs] + i, Nf);
        }
        int64_t p = (P_eff > 1) ? (km & (P_eff - 1)) : 0;
        int64_t q = (P_eff > 1) ? (km >> log2P) : km;
        for (int32_t d = 0; d < n_det; d++) {
            int32_t ti = seg_task_idx[bs * n_det + d];
            if (ti < 0) continue;
            float sc = seg_scale[bs * n_det + d];
            if (sc == 0.0f) continue;
            size_t off = (P_eff > 1)
                ? (((size_t)ti * (size_t)P_eff + (size_t)p) * (size_t)M + (size_t)q)
                : ((size_t)ti * (size_t)Nf + (size_t)km);
            cufftComplex z = __ldg(fft_buf + off);
            acc = fmaf(sc, fmaf(z.x, z.x, z.y * z.y), acc);
        }
    }
    for (int32_t c = 0; c < n_col; c++) {
        pow_store_out(out_data, ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)stride + (size_t)i, acc, fp16_centre);
    }
}

/* ---- dib / h4: multi-SM GPU per-(seg, det) gap-aware (e_bin, e_half) fp64 reduction ----------------------------- */
#define VN_POW_RED_CHUNKS 32

__global__ void k_dib_h4_norms_part(const uint64_t *__restrict__ valid, int64_t n_words,
                                    const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                    int32_t n_seg, int32_t n_det, int64_t Nf, int32_t is_h4,
                                    double *__restrict__ e_bin_out, double *__restrict__ e_half_out) {
    int32_t idx = (int32_t)blockIdx.y;
    int32_t chunk = (int32_t)blockIdx.x;
    int32_t s = idx / n_det;
    int32_t d = idx % n_det;
    if (s >= n_seg) return;

    int64_t a = j0_arr[s], b = j1_arr[s];
    int64_t len = b - a;

    /* Fast exact analytical path when !valid && len == Nf (exact by trig orthogonality for Nf >= 4) */
    if (!valid && len == Nf && Nf >= 4) {
        if (chunk == 0 && threadIdx.x == 0) {
            e_bin_out[idx] = (double)Nf;
            e_half_out[idx] = (double)Nf;
        }
        return;
    }

    int64_t stride_t = (int64_t)gridDim.x * (int64_t)blockDim.x;
    int64_t start_t = (int64_t)chunk * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const double pi_over_N = M_PI / (double)Nf;
    double eb = 0.0, eh = 0.0;
    for (int64_t j = start_t; j < len; j += stride_t) {
        if (!valid || dev_bs_valid(valid, d, n_words, a + j)) {
            eb += 1.0;
            double jm = (double)(j % Nf);
            double s1 = sin(pi_over_N * jm);
            if (is_h4) {
                double s3 = sin(3.0 * pi_over_N * jm);
                double v = s3 + 3.0 * s1;
                eh += 0.2 * v * v;
            } else {
                eh += 2.0 * s1 * s1;
            }
        }
    }
    __shared__ double sh_b[256], sh_h[256];
    sh_b[threadIdx.x] = eb;
    sh_h[threadIdx.x] = eh;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (threadIdx.x < off) {
            sh_b[threadIdx.x] += sh_b[threadIdx.x + off];
            sh_h[threadIdx.x] += sh_h[threadIdx.x + off];
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        atomicAdd(&e_bin_out[idx], sh_b[0]);
        atomicAdd(&e_half_out[idx], sh_h[0]);
    }
}

/* ---- dib / h4: fused extract (even & odd bins, zero 64-bit % Nf on fast path!) ---------------------------------- */
template <typename OutT>
__global__ void k_dib_h4_extract(const cufftComplex *__restrict__ fft_buf,
                                 const int32_t *__restrict__ seg_task_idx,
                                 const float *__restrict__ seg_gb,
                                 const float *__restrict__ seg_gh,
                                 const int64_t *__restrict__ seg_k_fft_lo,
                                 const int32_t *__restrict__ seg_ids,
                                 int32_t batch_seg, int32_t n_det, int32_t n_col,
                                 int64_t Nf, int64_t row_len, int64_t stride,
                                 int32_t pad_odd, int32_t is_h4, int32_t fast_wrap,
                                 float fp16_centre, OutT *__restrict__ out_data) {
    int32_t bs = (int32_t)blockIdx.y;
    int64_t j = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (bs >= batch_seg || j >= stride) return;

    int32_t s = seg_ids[bs];
    float acc = 0.0f;
    if (j < row_len) {
        int64_t pos = j + (int64_t)pad_odd;
        int is_odd = (int)(pos & 1);
        int64_t k0, k1 = 0, km1 = 0, k2 = 0;
        if (fast_wrap) {
            k0 = seg_k_fft_lo[bs] + (pos >> 1);
            if (k0 >= Nf) k0 -= Nf;
            if (is_odd) {
                k1 = (k0 + 1 < Nf) ? (k0 + 1) : 0;
                if (is_h4) {
                    km1 = (k0 > 0) ? (k0 - 1) : (Nf - 1);
                    k2  = (k1 + 1 < Nf) ? (k1 + 1) : 0;
                }
            }
        } else {
            int64_t k_base = seg_k_fft_lo[bs] + (pos >> 1);
            k0 = dev_wrap_bin(k_base, Nf);
            if (is_odd) {
                k1 = dev_wrap_bin(k_base + 1, Nf);
                if (is_h4) {
                    km1 = dev_wrap_bin(k_base - 1, Nf);
                    k2  = dev_wrap_bin(k_base + 2, Nf);
                }
            }
        }

        for (int32_t d = 0; d < n_det; d++) {
            int32_t ti = seg_task_idx[bs * n_det + d];
            if (ti < 0) continue;
            float g_val = is_odd ? seg_gh[bs * n_det + d] : seg_gb[bs * n_det + d];
            if (g_val == 0.0f) continue;
            const cufftComplex *row = fft_buf + (size_t)ti * (size_t)Nf;
            cufftComplex z0 = __ldg(row + k0);
            if (!is_odd) {
                acc = fmaf(g_val, fmaf(z0.x, z0.x, z0.y * z0.y), acc);
            } else {
                cufftComplex z1 = __ldg(row + k1);
                float ur, ui;
                if (is_h4) {
                    cufftComplex zm1 = __ldg(row + km1);
                    cufftComplex z2  = __ldg(row + k2);
                    ur = zm1.x + 3.0f * (z0.x - z1.x) - z2.x;
                    ui = zm1.y + 3.0f * (z0.y - z1.y) - z2.y;
                } else {
                    ur = z0.x - z1.x;
                    ui = z0.y - z1.y;
                }
                acc = fmaf(g_val, fmaf(ur, ur, ui * ui), acc);
            }
        }
    }
    for (int32_t c = 0; c < n_col; c++) {
        pow_store_out(out_data, ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)stride + (size_t)j, acc, fp16_centre);
    }
}

/* Exact closed-form sum_{j=0}^{len-1} cos(2 pi k j / Nf) in O(1), matching src/spectra/{dib_h4,sc_a}.c. */
static inline double pow_dirichlet_cos_sum(int64_t len, int64_t k, int64_t Nf) {
    if (len <= 0) return 0.0;
    int64_t km = k % Nf;
    if (km < 0) km += Nf;
    if (km == 0) return (double)len;
    int64_t rem = len % Nf;
    if (rem == 0) return 0.0;
    double half_th = M_PI * (double)km / (double)Nf;
    return (sin((double)rem * half_th) / sin(half_th)) * cos((double)(rem - 1) * half_th);
}

static void pow_sc_a_normalize_taps(int R, double *gr, double *gi, double *hr, double *hi,
                                    float *g_out, float *h_out) {
    double ng = gr[0] * gr[0] + gi[0] * gi[0];
    double nh = 0.0;
    for (int m = 1; m <= R; m++) ng += 2.0 * (gr[m] * gr[m] + gi[m] * gi[m]);
    for (int m = 0; m <= R; m++) nh += 2.0 * (hr[m] * hr[m] + hi[m] * hi[m]);
    double inv_ng = (ng > 0.0) ? (1.0 / sqrt(ng)) : 0.0;
    double inv_nh = (nh > 0.0) ? (1.0 / sqrt(nh)) : 0.0;
    for (int m = 0; m <= R; m++) {
        gr[m] *= inv_ng; gi[m] *= inv_ng;
        hr[m] *= inv_nh; hi[m] *= inv_nh;
    }
    double g0_abs = hypot(gr[0], gi[0]);
    if (g0_abs > 1.0e-15) {
        double pr = gr[0] / g0_abs, pi = -gi[0] / g0_abs;
        for (int m = 0; m <= R; m++) {
            double nr = gr[m] * pr - gi[m] * pi;
            double ni = gr[m] * pi + gi[m] * pr;
            gr[m] = nr; gi[m] = ni;
        }
        gi[0] = 0.0;
    }
    double h0_abs = hypot(hr[0], hi[0]);
    if (h0_abs > 1.0e-15) {
        double pr = hr[0] / h0_abs, pi = -hi[0] / h0_abs;
        for (int m = 0; m <= R; m++) {
            double nr = hr[m] * pr - hi[m] * pi;
            double ni = hr[m] * pi + hi[m] * pr;
            hr[m] = nr; hi[m] = ni;
        }
        hi[0] = 0.0;
    }
    for (int m = 0; m <= R; m++) {
        g_out[2 * m + 0] = (float)gr[m];
        g_out[2 * m + 1] = (float)gi[m];
        h_out[2 * m + 0] = (float)hr[m];
        h_out[2 * m + 1] = (float)hi[m];
    }
}

static void pow_sc_a_window_autocorr(int R, const float *g, const float *h, double *Ab, double *Ah) {
    for (int d = 0; d <= 2 * R; d++) {
        double sum = 0.0;
        for (int q = -R; q <= R - d; q++) {
            int p = q + d;
            int ap = p < 0 ? -p : p;
            int aq = q < 0 ? -q : q;
            sum += (double)g[2 * ap + 0] * (double)g[2 * aq + 0] +
                   (double)g[2 * ap + 1] * (double)g[2 * aq + 1];
        }
        Ab[d] = sum;
    }
    for (int d = 0; d <= 2 * R + 1; d++) {
        double sum = 0.0;
        for (int q = -R - 1; q <= R - d; q++) {
            int p = q + d;
            double pr, pi, qr, qi;
            if (p >= 0) { pr = (double)h[2 * p + 0]; pi = (double)h[2 * p + 1]; }
            else        { int idx = -1 - p; pr = -(double)h[2 * idx + 0]; pi = -(double)h[2 * idx + 1]; }
            if (q >= 0) { qr = (double)h[2 * q + 0]; qi = (double)h[2 * q + 1]; }
            else        { int idx = -1 - q; qr = -(double)h[2 * idx + 0]; qi = -(double)h[2 * idx + 1]; }
            sum += pr * qr + pi * qi;
        }
        Ah[d] = sum;
    }
}

/* Fast GPU chirp fill for FFT-based SC-A tap synthesis (2*n_nz rows of length Nf). */
__global__ void k_sc_a_fill_chirps(int64_t Nf, double dt, const double *__restrict__ col_fd_nz,
                                   int32_t n_nz, cufftComplex *__restrict__ buf) {
    int32_t ci = (int32_t)blockIdx.y;
    int64_t j = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (ci >= n_nz || j >= Nf) return;

    const double fd_c = col_fd_nz[ci];
    const double T_eff = (double)Nf * dt;
    const double yc = fd_c * T_eff * T_eff;
    float cr, ci_;
    if (fabs(yc) <= 1024.0) {
        float u = ((float)j - 0.5f * (float)Nf) / (float)Nf;
        float cyc = (float)(-0.5 * yc) * u * u;
        sincospif(2.0f * cyc, &ci_, &cr);
    } else {
        double tj = ((double)j - 0.5 * (double)Nf) * dt;
        double cyc = -0.5 * fd_c * tj * tj;
        cyc -= floor(cyc);
        sincospif(2.0f * (float)cyc, &ci_, &cr);
    }
    float hr, hi;
    sincospif(-(float)j / (float)Nf, &hi, &hr);
    size_t off_c = (size_t)(2 * ci + 0) * (size_t)Nf + (size_t)j;
    size_t off_h = (size_t)(2 * ci + 1) * (size_t)Nf + (size_t)j;
    buf[off_c] = make_float2(cr, ci_);
    buf[off_h] = make_float2(fmaf(cr, hr, -ci_ * hi), fmaf(cr, hi, ci_ * hr));
}

/* Extract the low/high R+1 FFT bins from the 2*n_nz transformed chirps into a tiny compact buffer. */
__global__ void k_sc_a_extract_chirp_bins(const cufftComplex *__restrict__ fft_buf, int64_t Nf,
                                          int32_t n_nz, int32_t Rmax, cufftComplex *__restrict__ out_gh) {
    int32_t ci = (int32_t)blockIdx.y;
    int32_t m = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    int32_t stride = Rmax + 1;
    if (ci >= n_nz || m >= stride) return;

    const cufftComplex *Ca = fft_buf + (size_t)(2 * ci + 0) * (size_t)Nf;
    const cufftComplex *Cb = fft_buf + (size_t)(2 * ci + 1) * (size_t)Nf;
    const float invN = 1.0f / (float)Nf;
    const float inv2N = 0.5f * invN;

    cufftComplex gv;
    if (m == 0) {
        gv = make_float2(Ca[0].x * invN, Ca[0].y * invN);
    } else {
        cufftComplex a1 = Ca[m], a2 = Ca[Nf - m];
        gv = make_float2((a1.x + a2.x) * inv2N, (a1.y + a2.y) * inv2N);
    }
    cufftComplex b1 = Cb[m], b2 = Cb[Nf - 1 - m];
    cufftComplex hv = make_float2((b1.x - b2.x) * inv2N, (b1.y - b2.y) * inv2N);

    out_gh[(size_t)(2 * ci + 0) * (size_t)stride + (size_t)m] = gv;
    out_gh[(size_t)(2 * ci + 1) * (size_t)stride + (size_t)m] = hv;
}

/* ---- sc_a: multi-SM GPU kernels building symmetric taps (g, h) per column (small-Nf fallback) ------------------- */
#define VN_SCA_GPU_MAXR 32

__global__ void k_sc_a_build_taps_accum(int64_t Nf, double dt, const double *__restrict__ col_fd,
                                        const int32_t *__restrict__ Rc, int32_t n_col, int32_t acc_stride,
                                        double *__restrict__ acc_buf) {
    int32_t c = (int32_t)blockIdx.y;
    int32_t chunk = (int32_t)blockIdx.x;
    if (c >= n_col) return;
    int32_t R = Rc[c];
    if (R > VN_SCA_GPU_MAXR) R = VN_SCA_GPU_MAXR;

    const double fd_c = col_fd[c];
    const double invN = 1.0 / (double)Nf;
    const double halfN = 0.5 * (double)Nf;
    const double two_pi_over_N = 2.0 * M_PI * invN;
    const double pi_over_N = M_PI * invN;

    double loc_gr[VN_SCA_GPU_MAXR + 1], loc_gi[VN_SCA_GPU_MAXR + 1];
    double loc_hr[VN_SCA_GPU_MAXR + 1], loc_hi[VN_SCA_GPU_MAXR + 1];
    for (int m = 0; m <= R; m++) {
        loc_gr[m] = 0.0; loc_gi[m] = 0.0;
        loc_hr[m] = 0.0; loc_hi[m] = 0.0;
    }

    int64_t stride_t = (int64_t)gridDim.x * (int64_t)blockDim.x;
    int64_t start_t = (int64_t)chunk * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    for (int64_t j = start_t; j < Nf; j += stride_t) {
        double tj = ((double)j - halfN) * dt;
        double cyc = -0.5 * fd_c * tj * tj;
        cyc -= floor(cyc);
        double ang = 2.0 * M_PI * cyc;
        double cr, ci;
        sincos(ang, &ci, &cr);

        double th = two_pi_over_N * (double)j;
        double c1 = cos(th), two_c1 = 2.0 * c1;
        double cm_prev = 1.0, cm_cur = c1;

        loc_gr[0] += cr;
        loc_gi[0] += ci;

        double sh0 = sin(pi_over_N * (double)j);
        double sh_prev = -sh0, sh_cur = sh0;
        loc_hr[0] += ci * sh_cur;
        loc_hi[0] -= cr * sh_cur;

        for (int m = 1; m <= R; m++) {
            double cm = (m == 1) ? cm_cur : (two_c1 * cm_cur - cm_prev);
            if (m > 1) { cm_prev = cm_cur; cm_cur = cm; }
            loc_gr[m] += cr * cm;
            loc_gi[m] += ci * cm;

            double sh_next = two_c1 * sh_cur - sh_prev;
            sh_prev = sh_cur;
            sh_cur = sh_next;
            loc_hr[m] += ci * sh_cur;
            loc_hi[m] -= cr * sh_cur;
        }
    }

    __shared__ double sh_buf[256];
    double *dst_c = acc_buf + (size_t)c * (size_t)acc_stride * 4u;
    for (int m = 0; m <= R; m++) {
        double vals[4] = {loc_gr[m], loc_gi[m], loc_hr[m], loc_hi[m]};
        for (int k = 0; k < 4; k++) {
            sh_buf[threadIdx.x] = vals[k];
            __syncthreads();
            for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
                if (threadIdx.x < off) sh_buf[threadIdx.x] += sh_buf[threadIdx.x + off];
                __syncthreads();
            }
            if (threadIdx.x == 0) atomicAdd(&dst_c[k * acc_stride + m], sh_buf[0]);
            __syncthreads();
        }
    }
}

__global__ void k_sc_a_build_taps_fin(int64_t Nf, const int32_t *__restrict__ Rc, int32_t n_col,
                                      int32_t acc_stride, int32_t tap_stride2,
                                      const double *__restrict__ acc_buf,
                                      float *__restrict__ gt_out, float *__restrict__ ht_out) {
    int32_t c = (int32_t)blockIdx.x * (int32_t)blockDim.x + (int32_t)threadIdx.x;
    if (c >= n_col) return;
    int32_t R = Rc[c];
    if (R > VN_SCA_GPU_MAXR) R = VN_SCA_GPU_MAXR;
    const double invN = 1.0 / (double)Nf;
    const double *src = acc_buf + (size_t)c * (size_t)acc_stride * 4u;
    double gr[VN_SCA_GPU_MAXR + 1], gi[VN_SCA_GPU_MAXR + 1], hr[VN_SCA_GPU_MAXR + 1], hi[VN_SCA_GPU_MAXR + 1];
    for (int m = 0; m <= R; m++) {
        gr[m] = src[0 * acc_stride + m] * invN;
        gi[m] = src[1 * acc_stride + m] * invN;
        hr[m] = src[2 * acc_stride + m] * invN;
        hi[m] = src[3 * acc_stride + m] * invN;
    }
    double ng = gr[0] * gr[0] + gi[0] * gi[0];
    double nh = 0.0;
    for (int m = 1; m <= R; m++) ng += 2.0 * (gr[m] * gr[m] + gi[m] * gi[m]);
    for (int m = 0; m <= R; m++) nh += 2.0 * (hr[m] * hr[m] + hi[m] * hi[m]);
    double inv_ng = (ng > 0.0) ? (1.0 / sqrt(ng)) : 0.0;
    double inv_nh = (nh > 0.0) ? (1.0 / sqrt(nh)) : 0.0;
    for (int m = 0; m <= R; m++) {
        gr[m] *= inv_ng; gi[m] *= inv_ng;
        hr[m] *= inv_nh; hi[m] *= inv_nh;
    }
    double g0_abs = hypot(gr[0], gi[0]);
    if (g0_abs > 1.0e-15) {
        double pr = gr[0] / g0_abs, pi = -gi[0] / g0_abs;
        for (int m = 0; m <= R; m++) {
            double nr = gr[m] * pr - gi[m] * pi;
            double ni = gr[m] * pi + gi[m] * pr;
            gr[m] = nr; gi[m] = ni;
        }
        gi[0] = 0.0;
    }
    double h0_abs = hypot(hr[0], hi[0]);
    if (h0_abs > 1.0e-15) {
        double pr = hr[0] / h0_abs, pi = -hi[0] / h0_abs;
        for (int m = 0; m <= R; m++) {
            double nr = hr[m] * pr - hi[m] * pi;
            double ni = hr[m] * pi + hi[m] * pr;
            hr[m] = nr; hi[m] = ni;
        }
        hi[0] = 0.0;
    }
    float *gc = gt_out + (size_t)c * (size_t)tap_stride2;
    float *hc = ht_out + (size_t)c * (size_t)tap_stride2;
    for (int m = 0; m <= R; m++) {
        gc[2 * m + 0] = (float)gr[m];
        gc[2 * m + 1] = (float)gi[m];
        hc[2 * m + 0] = (float)hr[m];
        hc[2 * m + 1] = (float)hi[m];
    }
}

/* ---- sc_a: multi-SM GPU per-(seg, det, col) gap-aware (wb, wh) normalization reduction -------------------------- */
__global__ void k_sc_a_norms_part(const uint64_t *__restrict__ valid, int64_t n_words,
                                  const int64_t *__restrict__ j0_arr, const int64_t *__restrict__ j1_arr,
                                  const float *__restrict__ gt, const float *__restrict__ ht,
                                  const int32_t *__restrict__ Rc, int32_t tap_stride2,
                                  int32_t n_seg, int32_t n_det, int32_t n_col, int64_t Nf,
                                  double *__restrict__ eb_acc, double *__restrict__ eh_acc,
                                  int32_t *__restrict__ det_valid_acc) {
    int32_t blk = (int32_t)blockIdx.x;
    int32_t chunk = (int32_t)blockIdx.y;
    int32_t c = blk % n_col;
    int32_t sd = blk / n_col;
    int32_t d = sd % n_det;
    int32_t s = sd / n_det;
    if (s >= n_seg) return;

    const int32_t R = Rc[c];
    int64_t a = j0_arr[s], b = j1_arr[s];
    int64_t len = b - a;
    size_t oidx = ((size_t)s * (size_t)n_det + (size_t)d) * (size_t)n_col + (size_t)c;

    /* Fast exact Parseval path when !valid && len == Nf && Nf > 2*R + 1 */
    if (!valid && len == Nf && Nf > 2 * (int64_t)R + 1) {
        if (chunk == 0 && threadIdx.x == 0) {
            eb_acc[oidx] = (double)Nf;
            eh_acc[oidx] = (double)Nf;
            if (c == 0) det_valid_acc[(size_t)s * (size_t)n_det + (size_t)d] = (int32_t)len;
        }
        return;
    }

    const float *gc = gt + (size_t)c * (size_t)tap_stride2;
    const float *hc = ht + (size_t)c * (size_t)tap_stride2;

    __shared__ double s_gr[VN_SCA_GPU_MAXR + 1], s_gi[VN_SCA_GPU_MAXR + 1];
    __shared__ double s_hr[VN_SCA_GPU_MAXR + 1], s_hi[VN_SCA_GPU_MAXR + 1];
    if (threadIdx.x <= R) {
        s_gr[threadIdx.x] = (double)gc[2 * threadIdx.x + 0];
        s_gi[threadIdx.x] = (double)gc[2 * threadIdx.x + 1];
        s_hr[threadIdx.x] = (double)hc[2 * threadIdx.x + 0];
        s_hi[threadIdx.x] = (double)hc[2 * threadIdx.x + 1];
    }
    __syncthreads();

    int64_t stride_t = (int64_t)gridDim.y * (int64_t)blockDim.x;
    int64_t start_t = (int64_t)chunk * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const double two_pi_over_N = 2.0 * M_PI / (double)Nf;
    const double pi_over_N = M_PI / (double)Nf;

    double eb = 0.0, eh = 0.0;
    int32_t nv = 0;
    for (int64_t j = start_t; j < len; j += stride_t) {
        if (!valid || dev_bs_valid(valid, d, n_words, a + j)) {
            nv++;
            int64_t jm = j % Nf;
            double th = two_pi_over_N * (double)jm;
            double c1 = cos(th), two_c1 = 2.0 * c1;
            double cm_prev = 1.0, cm_cur = c1;
            double wbr = s_gr[0], wbi = s_gi[0];

            double sh0 = sin(pi_over_N * (double)jm);
            double sh_prev = -sh0, sh_cur = sh0;
            double whr = 2.0 * s_hr[0] * sh_cur;
            double whi = 2.0 * s_hi[0] * sh_cur;

            for (int m = 1; m <= R; m++) {
                double cm = (m == 1) ? cm_cur : (two_c1 * cm_cur - cm_prev);
                if (m > 1) { cm_prev = cm_cur; cm_cur = cm; }
                wbr += 2.0 * s_gr[m] * cm;
                wbi += 2.0 * s_gi[m] * cm;

                double sh_next = two_c1 * sh_cur - sh_prev;
                sh_prev = sh_cur;
                sh_cur = sh_next;
                whr += 2.0 * s_hr[m] * sh_cur;
                whi += 2.0 * s_hi[m] * sh_cur;
            }
            eb += (double)(float)(wbr * wbr + wbi * wbi);
            eh += (double)(float)(whr * whr + whi * whi);
        }
    }

    __shared__ double sh_b[256], sh_h[256];
    __shared__ int32_t sh_nv[256];
    sh_b[threadIdx.x] = eb;
    sh_h[threadIdx.x] = eh;
    sh_nv[threadIdx.x] = nv;
    __syncthreads();
    for (int off = blockDim.x >> 1; off > 0; off >>= 1) {
        if (threadIdx.x < off) {
            sh_b[threadIdx.x] += sh_b[threadIdx.x + off];
            sh_h[threadIdx.x] += sh_h[threadIdx.x + off];
            sh_nv[threadIdx.x] += sh_nv[threadIdx.x + off];
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        atomicAdd(&eb_acc[oidx], sh_b[0]);
        atomicAdd(&eh_acc[oidx], sh_h[0]);
        if (c == 0) atomicAdd(&det_valid_acc[(size_t)s * (size_t)n_det + (size_t)d], sh_nv[0]);
    }
}

__global__ void k_sc_a_norms_fin(const double *__restrict__ eb_acc, const double *__restrict__ eh_acc,
                                 const uint8_t *__restrict__ act_in, int32_t n_col,
                                 size_t n_tot, float *__restrict__ wb_out, float *__restrict__ wh_out) {
    size_t i = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    if (i >= n_tot) return;
    if (!act_in[i / (size_t)n_col]) {
        wb_out[i] = 0.0f;
        wh_out[i] = 0.0f;
        return;
    }
    double eb = eb_acc[i], eh = eh_acc[i];
    wb_out[i] = (eb > 1.0e-12) ? (float)(2.0 / eb) : 0.0f;
    wh_out[i] = (eh > 1.0e-12) ? (float)(2.0 / eh) : 0.0f;
}

/* ---- sc_a: fused symmetric spectral chirp filter + multi-detector extraction ------------------------------------ */
template <typename OutT>
__global__ void k_sc_a_extract(const cufftComplex *__restrict__ fft_buf,
                               const int32_t *__restrict__ seg_task_idx, /* [batch_seg * n_det] */
                               const int64_t *__restrict__ seg_k_fft_lo, /* [batch_seg] */
                               const int32_t *__restrict__ seg_ids,      /* [batch_seg] */
                               const float *__restrict__ gt, const float *__restrict__ ht,
                               const int32_t *__restrict__ Rc, int32_t tap_stride2,
                               const float *__restrict__ wb_all, const float *__restrict__ wh_all,
                               int32_t batch_seg, int32_t n_det, int32_t n_col,
                               int64_t Nf, int64_t row_len, int64_t stride, int32_t pad_odd,
                               int32_t fast_wrap, float fp16_centre, OutT *__restrict__ out_data) {
    int32_t bc = (int32_t)blockIdx.y;
    int32_t bs = bc / n_col;
    int32_t c  = bc % n_col;
    int64_t p  = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int64_t n_pairs = (row_len + (int64_t)pad_odd + 1) / 2;
    int64_t s_pairs = (stride + (int64_t)pad_odd + 1) / 2;
    if (bs >= batch_seg || p >= s_pairs) return;

    int32_t s = seg_ids[bs];
    OutT *dst = out_data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)stride;
    int64_t j_even = 2 * p - (int64_t)pad_odd;
    int64_t j_odd  = j_even + 1;

    if (p >= n_pairs) {
        if (j_even >= 0 && j_even < stride) pow_store_out(dst, (size_t)j_even, 0.0f, fp16_centre);
        if (j_odd  >= 0 && j_odd  < stride) pow_store_out(dst, (size_t)j_odd,  0.0f, fp16_centre);
        return;
    }

    const int32_t R = Rc[c];
    const float *gc = gt + (size_t)c * (size_t)tap_stride2;
    const float *hc = ht + (size_t)c * (size_t)tap_stride2;

    float g0 = gc[0], h0 = hc[0];
    int64_t k_base = seg_k_fft_lo[bs] + p;
    int64_t k0 = fast_wrap ? ((k_base >= Nf) ? (k_base - Nf) : k_base) : dev_wrap_bin(k_base, Nf);
    int64_t k1 = fast_wrap ? ((k0 + 1 < Nf) ? (k0 + 1) : 0) : dev_wrap_bin(k_base + 1, Nf);
    float acc_b = 0.0f, acc_h = 0.0f;

    for (int32_t d = 0; d < n_det; d++) {
        int32_t ti = seg_task_idx[bs * n_det + d];
        if (ti < 0) continue;
        size_t nidx = ((size_t)s * (size_t)n_det + (size_t)d) * (size_t)n_col + (size_t)c;
        float wb_v = wb_all[nidx], wh_v = wh_all[nidx];
        if (wb_v == 0.0f && wh_v == 0.0f) continue;
        const cufftComplex *row = fft_buf + (size_t)ti * (size_t)Nf;

        cufftComplex z0 = __ldg(row + k0);
        cufftComplex z1 = __ldg(row + k1);
        float zr = g0 * z0.x, zi = g0 * z0.y;
        float yr = h0 * (z0.x - z1.x), yi = h0 * (z0.y - z1.y);
        float cr = z1.x, ci = z1.y;

        for (int32_t m = 1; m <= R; m++) {
            int64_t km = fast_wrap ? ((k0 - m < 0) ? (k0 - m + Nf) : (k0 - m)) : dev_wrap_bin(k_base - m, Nf);
            cufftComplex zm = __ldg(row + km);
            float sr = zm.x + cr, si = zm.y + ci;
            float gmr = gc[2 * m + 0], gmi = gc[2 * m + 1];
            zr = fmaf(gmr, sr, fmaf(-gmi, si, zr));
            zi = fmaf(gmr, si, fmaf( gmi, sr, zi));

            int64_t kp = fast_wrap ? ((k0 + 1 + m >= Nf) ? (k0 + 1 + m - Nf) : (k0 + 1 + m)) : dev_wrap_bin(k_base + 1 + m, Nf);
            cufftComplex zp = __ldg(row + kp);
            cr = zp.x; ci = zp.y;
            float dr = zm.x - cr, di = zm.y - ci;
            float hmr = hc[2 * m + 0], hmi = hc[2 * m + 1];
            yr = fmaf(hmr, dr, fmaf(-hmi, di, yr));
            yi = fmaf(hmr, di, fmaf( hmi, dr, yi));
        }

        acc_b = fmaf(wb_v, fmaf(zr, zr, zi * zi), acc_b);
        acc_h = fmaf(wh_v, fmaf(yr, yr, yi * yi), acc_h);
    }

    if (j_even >= 0 && j_even < row_len) pow_store_out(dst, (size_t)j_even, acc_b, fp16_centre);
    else if (j_even >= row_len && j_even < stride) pow_store_out(dst, (size_t)j_even, 0.0f, fp16_centre);
    if (j_odd >= 0 && j_odd < row_len) pow_store_out(dst, (size_t)j_odd, acc_h, fp16_centre);
    else if (j_odd >= row_len && j_odd < stride) pow_store_out(dst, (size_t)j_odd, 0.0f, fp16_centre);
}

/* ---- helper: get GPU bandseries inputs & output buffer (fp32 or centred fp16) ----------------------------------- */
static vn_status pow_bind_io(const vn_bandseries *bs, const vn_gpu_spec_geom *g, vn_segspectra *out,
                             int use_fp16, float fp16_centre,
                             void **d_re_out, void **d_im_out, void **d_valid_out, void **d_out_out,
                             size_t *out_elems_out, int64_t *n_words_out) {
    size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    int64_t n_words = (bs->n_samp + 63) / 64;
    size_t v_bytes = bs->valid ? (sizeof(uint64_t) * (size_t)bs->n_det * (size_t)n_words) : 0;
    size_t out_elems = (size_t)g->n_seg * (size_t)g->n_col * (size_t)g->stride;
    size_t out_bytes = sizeof(float) * out_elems;

    vn_status st;
    if ((st = vn_gpu_res_get_ro(bs->re, re_bytes, d_re_out)) != VN_OK) return st;
    if ((st = vn_gpu_res_get_ro(bs->im, re_bytes, d_im_out)) != VN_OK) return st;
    *d_valid_out = NULL;
    if (bs->valid) {
        if ((st = vn_gpu_res_get_ro(bs->valid, v_bytes, d_valid_out)) != VN_OK) return st;
    }
    out->centred = use_fp16 ? 1 : 0;
    if (use_fp16) {
        if ((st = vn_gpu_res_alloc_out_fp16(out->data, out_elems, fp16_centre, d_out_out)) != VN_OK) return st;
    } else {
        if ((st = vn_gpu_res_alloc_out(out->data, out_bytes, d_out_out)) != VN_OK) return st;
    }
    *out_elems_out = out_elems;
    *n_words_out = n_words;
    return VN_OK;
}

static vn_status pow_finish_out(vn_segspectra *out, void *d_out, size_t out_elems,
                                int use_fp16, float fp16_centre, cudaStream_t stream) {
    if (use_fp16) {
        if (!vn_gpu_is_resident_mode()) {
            vn_status st = vn_gpu_res_dequant_to_host(out->data, d_out, out_elems, fp16_centre);
            if (st != VN_OK) return st;
        } else {
            cudaError_t ce = cudaStreamSynchronize(stream);
            if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_spectra_pow/fp16_sync", (int)ce, VN_EINTERNAL);
        }
        vn_gpu_res_commit_out_fp16(out->data, out_elems, fp16_centre, d_out, !vn_gpu_is_resident_mode());
        return VN_OK;
    }
    size_t out_bytes = out_elems * sizeof(float);
    if (!vn_gpu_is_resident_mode()) {
        cudaError_t ce = cudaMemcpyAsync(out->data, d_out, out_bytes, cudaMemcpyDeviceToHost, stream);
        if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_spectra_pow/d2h", (int)ce, VN_EINTERNAL);
    }
    {
        cudaError_t ce = cudaStreamSynchronize(stream);
        if (ce != cudaSuccess) return vn_gpu_report_cuda_err("gpu_spectra_pow/out_sync", (int)ce, VN_EINTERNAL);
    }
    vn_gpu_res_commit_out(out->data, out_bytes, d_out, !vn_gpu_is_resident_mode());
    return VN_OK;
}

/* ---- public entry 1: vn_gpu_spec_fft_seg (zero-sync async nvalid on stream_xfer + single pinned H2D!) ----------- */
extern "C" vn_status vn_gpu_spec_fft_seg(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                         const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    if (!spec || !bs || !g || !out) return VN_EINVAL;
    if (spec->emit != VN_EMIT_POWER) return VN_ENOTIMPL; /* W3 complex fft_seg: clean CPU fallback */
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    cudaStream_t xfer   = (cudaStream_t)vn_gpu_stream_xfer();

    const int32_t n_seg = g->n_seg, n_col = g->n_col, n_det = bs->n_det;
    const int32_t n_sd  = n_seg * n_det;
    const int64_t Nf = g->Nf;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;

    const int use_fp16 = vn_gpu_should_use_fp16_spectra(spec);
    const float fp16_centre = VN_GPU_FP16_CENTRE;
    void *d_re = NULL, *d_im = NULL, *d_valid = NULL, *d_out = NULL;
    size_t out_elems = 0;
    int64_t n_words = 0;
    if ((st = pow_bind_io(bs, g, out, use_fp16, fp16_centre, &d_re, &d_im, &d_valid, &d_out, &out_elems, &n_words)) != VN_OK) return st;

    /* Batch segments within 256 MiB FFT slab */
    size_t per_seg_fft = (size_t)n_det * (size_t)Nf * sizeof(cufftComplex);
    /* Keep d_fft L2-resident (8 MiB on tight cards; 64 MiB on >= 12 GiB GPUs to eliminate hundreds of tiny launches). */
    size_t used = vn_gpu_vram_used(), budget = vn_gpu_vram_budget();
    const char *slab_env = getenv("VERNIER_GPU_SLAB_MB");
    size_t slab_cap = (budget >= (12ULL << 30) || (slab_env && *slab_env)) ? vn_gpu_slab_cap_high() : (8ULL << 20);
    size_t rem = (budget > used + (64ULL << 20)) ? (budget - used - (64ULL << 20)) : (64ULL << 20);
    if (slab_cap > rem / 2) slab_cap = rem / 2;
    if (slab_cap < per_seg_fft) slab_cap = per_seg_fft;
    int32_t max_bseg = (int32_t)(slab_cap / per_seg_fft);
    if (max_bseg < 1) max_bseg = 1;
    if (max_bseg > n_seg) max_bseg = n_seg;
    if ((int64_t)max_bseg * (int64_t)n_det > 65535LL) max_bseg = 65535 / n_det;
    if (max_bseg < 1) max_bseg = 1;

    const double invNf = 1.0 / (double)Nf;
    const uint64_t invNf_u64 = pow_frac_to_u64(invNf);
    const int32_t row_le_nf = (row_len <= Nf) ? 1 : 0;
    int64_t max_seg_len = 0;
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t l = g->j1[s] - g->j0[s];
        if (l > max_seg_len) max_seg_len = l;
    }
    int32_t P_eff = 1, log2P = 0;
    for (int32_t lp = 4; lp >= 1; lp--) {
        int32_t cand = 1 << lp;
        if ((Nf % cand) == 0 && max_seg_len <= (Nf / cand) && (Nf / cand) >= 64) {
            P_eff = cand;
            log2P = lp;
            break;
        }
    }
    const int64_t M = Nf >> log2P;

    /* Single-slab async zero-sync path: pack j0|j1|tasks|ti|k0|id in ONE pinned staging block! */
    const size_t j_b   = ((size_t)n_seg * sizeof(int64_t) + 15u) & ~15u;
    const size_t sc_b  = ((size_t)n_sd * sizeof(float) + 15u) & ~15u;
    const size_t act_b = ((size_t)n_sd * sizeof(uint8_t) + 15u) & ~15u;
    const size_t tsk_b = ((size_t)max_bseg * (size_t)n_det * sizeof(vn_pow_task_t) + 15u) & ~15u;
    const size_t ti_b  = ((size_t)max_bseg * (size_t)n_det * sizeof(int32_t) + 15u) & ~15u;
    const size_t k0_b  = ((size_t)max_bseg * sizeof(int64_t) + 15u) & ~15u;
    const size_t id_b  = ((size_t)max_bseg * sizeof(int32_t) + 15u) & ~15u;
    const size_t nv_pkg_b = 2u * j_b + sc_b + act_b + 64u;
    const size_t batch_pkg_b = tsk_b + ti_b + k0_b + id_b + 64u;

    void *d_fft = NULL, *d_nv_pkg = NULL, *d_batch_pkg = NULL;
    if ((st = vn_gpu_scratch_get(0, (size_t)max_bseg * per_seg_fft, &d_fft)) != VN_OK ||
        (st = vn_gpu_scratch_get(1, nv_pkg_b, &d_nv_pkg)) != VN_OK ||
        (st = vn_gpu_scratch_get(2, batch_pkg_b, &d_batch_pkg)) != VN_OK) {
        return st;
    }

    size_t stg_need = 2u * j_b + batch_pkg_b + act_b + 64u;
    uint8_t *stg = (uint8_t *)vn_gpu_staging_get(stg_need);
    int own_stg = 0;
    if (!stg) { stg = (uint8_t *)malloc(stg_need); own_stg = 1; }
    if (!stg) return VN_ENOMEM;

    int64_t *h_j0 = (int64_t *)stg;
    int64_t *h_j1 = (int64_t *)(stg + j_b);
    uint8_t *h_batch = stg + 2u * j_b;
    uint8_t *h_act   = h_batch + batch_pkg_b;
    memcpy(h_j0, g->j0, (size_t)n_seg * sizeof(int64_t));
    memcpy(h_j1, g->j1, (size_t)n_seg * sizeof(int64_t));

    int64_t *d_j0  = (int64_t *)d_nv_pkg;
    int64_t *d_j1  = (int64_t *)((char *)d_nv_pkg + j_b);
    float   *d_sc  = (float *)((char *)d_nv_pkg + 2u * j_b);
    uint8_t *d_act = (uint8_t *)((char *)d_nv_pkg + 2u * j_b + sc_b);

    static cudaEvent_t s_ev_fft_nv = NULL, s_ev_fft_go = NULL;
    if (!s_ev_fft_nv) cudaEventCreateWithFlags(&s_ev_fft_nv, cudaEventDisableTiming);
    if (!s_ev_fft_go) cudaEventCreateWithFlags(&s_ev_fft_go, cudaEventDisableTiming);

    /* Ensure stream_xfer waits for any pending async prep writes to d_valid on stream_compute! */
    cudaEventRecord(s_ev_fft_go, stream);
    cudaStreamWaitEvent(xfer, s_ev_fft_go, 0);
    /* Launch nvalid + scale on stream_xfer CONCURRENTLY with prep + cuFFT on stream_compute! */
    const int64_t min_valid = vn_x_min_valid_samples(spec, g->n_seg_samp);
    cudaMemcpyAsync(d_nv_pkg, stg, 2u * j_b, cudaMemcpyHostToDevice, xfer);
    k_fft_seg_nvalid_sc<<<(unsigned)n_sd, 256, 0, xfer>>>(
        (const uint64_t *)d_valid, n_words, d_j0, d_j1, n_seg, n_det, min_valid, d_sc, d_act);
    cudaEventRecord(s_ev_fft_nv, xfer);
    cudaMemcpyAsync(h_act, d_act, (size_t)n_sd * sizeof(uint8_t), cudaMemcpyDeviceToHost, xfer);

    for (int32_t s0 = 0; s0 < n_seg; s0 += max_bseg) {
        int32_t bseg = (s0 + max_bseg <= n_seg) ? max_bseg : (n_seg - s0);
        int32_t n_tasks = bseg * n_det;

        vn_pow_task_t *h_tasks = (vn_pow_task_t *)h_batch;
        int32_t *h_ti = (int32_t *)(h_batch + tsk_b);
        int64_t *h_k0 = (int64_t *)(h_batch + tsk_b + ti_b);
        int32_t *h_id = (int32_t *)(h_batch + tsk_b + ti_b + k0_b);

        for (int32_t bi = 0; bi < bseg; bi++) {
            int32_t s = s0 + bi;
            int64_t km0 = (out->k0[s] - (int64_t)g->pad_bins) % Nf;
            if (km0 < 0) km0 += Nf;
            h_k0[bi] = km0;
            h_id[bi] = s;
            for (int32_t d = 0; d < n_det; d++) {
                int32_t ti = bi * n_det + d;
                h_ti[ti] = ti;
                h_tasks[ti].seg = s;
                h_tasks[ti].det = d;
                h_tasks[ti].j0 = g->j0[s];
                h_tasks[ti].len = g->j1[s] - g->j0[s];
                h_tasks[ti].u_fft = g->u_fft[s];
                h_tasks[ti].step_f = (float)(-g->u_fft[s] * invNf);
                h_tasks[ti]._pad = 0;
            }
        }

        cudaMemcpyAsync(d_batch_pkg, h_batch, tsk_b + ti_b + k0_b + id_b, cudaMemcpyHostToDevice, stream);
        const vn_pow_task_t *d_tasks = (const vn_pow_task_t *)d_batch_pkg;
        const int32_t *d_ti = (const int32_t *)((const char *)d_batch_pkg + tsk_b);
        const int64_t *d_k0 = (const int64_t *)((const char *)d_batch_pkg + tsk_b + ti_b);
        const int32_t *d_id = (const int32_t *)((const char *)d_batch_pkg + tsk_b + ti_b + k0_b);

        if (P_eff > 1) {
            dim3 g1((unsigned)((M + 255) / 256), (unsigned)n_tasks);
            k_pow_prep_pruned<<<g1, 256, 0, stream>>>(
                (const float *)d_re, (const float *)d_im, bs->stride, bs->n_chan,
                d_tasks, n_tasks, M, P_eff, invNf_u64, (cufftComplex *)d_fft);
        } else {
            dim3 g1((unsigned)((Nf + 255) / 256), (unsigned)n_tasks);
            k_pow_prep_fft<<<g1, 256, 0, stream>>>(
                (const float *)d_re, (const float *)d_im, bs->stride, bs->n_chan,
                d_tasks, n_tasks, Nf, (cufftComplex *)d_fft);
        }

        cufftHandle plan;
        if ((st = vn_gpu_cufft_plan_get(M, n_tasks * P_eff, CUFFT_FORWARD, &plan)) != VN_OK) break;
        cufftResult cr_ex = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
        if (cr_ex != CUFFT_SUCCESS) {
            st = vn_gpu_report_cufft_err("gpu_spectra_pow/fft_seg_cufftExecC2C", (int)cr_ex);
            break;
        }

        if (s0 == 0) cudaStreamWaitEvent(stream, s_ev_fft_nv, 0);
        dim3 g2((unsigned)((g->stride + 255) / 256), (unsigned)bseg);
        if (use_fp16) {
            k_fft_seg_extract<__half><<<g2, 256, 0, stream>>>(
                (const cufftComplex *)d_fft, d_ti, d_sc + (size_t)s0 * (size_t)n_det, d_k0, d_id,
                bseg, n_det, n_col, Nf, M, P_eff, log2P, row_len, g->stride, row_le_nf, fp16_centre, (__half *)d_out);
        } else {
            k_fft_seg_extract<float><<<g2, 256, 0, stream>>>(
                (const cufftComplex *)d_fft, d_ti, d_sc + (size_t)s0 * (size_t)n_det, d_k0, d_id,
                bseg, n_det, n_col, Nf, M, P_eff, log2P, row_len, g->stride, row_le_nf, 0.0f, (float *)d_out);
        }
        if (s0 + max_bseg < n_seg) cudaStreamSynchronize(stream);
    }

    if (st == VN_OK) {
        cudaError_t ce = cudaGetLastError();
        if (ce != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_spectra_pow/kernel", (int)ce, VN_EINTERNAL);
    }
    {
        cudaError_t ce = cudaStreamSynchronize(xfer);
        if (ce != cudaSuccess && st == VN_OK) st = vn_gpu_report_cuda_err("gpu_spectra_pow/xfer_sync", (int)ce, VN_EINTERNAL);
    }
    if (st == VN_OK) st = pow_finish_out(out, d_out, out_elems, use_fp16, fp16_centre, stream);
    else cudaStreamSynchronize(stream);
    uint64_t total_ffts = 0;
    if (st == VN_OK) {
        for (int32_t s = 0; s < n_seg; s++) {
            int any = 0;
            for (int32_t d = 0; d < n_det; d++) {
                if (h_act[s * n_det + d]) { any = 1; total_ffts++; }
            }
            out->seg_active[s] = (uint8_t)any;
        }
    }
    if (own_stg) free(stg);
    if (st == VN_OK && total_ffts > 0) st = vn_count_fft(cnt, Nf, total_ffts);
    return st;
}

/* ---- public entry 2: vn_gpu_spec_dib_h4 (zero-sync async norms on stream_xfer + single pinned H2D!) ------------- */
extern "C" vn_status vn_gpu_spec_dib_h4(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                        const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    if (!spec || !bs || !g || !out) return VN_EINVAL;
    const int32_t is_h4 = (spec->kind == VN_SPEC_H4) ? 1 : 0;
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    cudaStream_t xfer   = (cudaStream_t)vn_gpu_stream_xfer();

    const int32_t n_seg = g->n_seg, n_col = g->n_col, n_det = bs->n_det;
    const int32_t n_sd  = n_seg * n_det;
    const int64_t Nf = g->Nf;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int32_t pad_odd = (int32_t)(g->pad_bins & 1);
    const int64_t n_p = (row_len + (int64_t)pad_odd + 1) / 2;
    const int32_t fast_wrap = (n_p <= Nf && Nf >= 4) ? 1 : 0;

    const int use_fp16 = vn_gpu_should_use_fp16_spectra(spec);
    const float fp16_centre = VN_GPU_FP16_CENTRE;
    void *d_re = NULL, *d_im = NULL, *d_valid = NULL, *d_out = NULL;
    size_t out_elems = 0;
    int64_t n_words = 0;
    if ((st = pow_bind_io(bs, g, out, use_fp16, fp16_centre, &d_re, &d_im, &d_valid, &d_out, &out_elems, &n_words)) != VN_OK) return st;

    size_t per_seg_fft = (size_t)n_det * (size_t)Nf * sizeof(cufftComplex);
    size_t slab_cap = 256ULL << 20;
    size_t used = vn_gpu_vram_used(), budget = vn_gpu_vram_budget();
    size_t rem = (budget > used + (64ULL << 20)) ? (budget - used - (64ULL << 20)) : (64ULL << 20);
    if (slab_cap > rem / 2) slab_cap = rem / 2;
    if (slab_cap < per_seg_fft) slab_cap = per_seg_fft;
    int32_t max_bseg = (int32_t)(slab_cap / per_seg_fft);
    if (max_bseg < 1) max_bseg = 1;
    if (max_bseg > n_seg) max_bseg = n_seg;
    if ((int64_t)max_bseg * (int64_t)n_det > 65535LL) max_bseg = 65535 / n_det;
    if (max_bseg < 1) max_bseg = 1;

    const size_t j_b    = ((size_t)n_seg * sizeof(int64_t) + 15u) & ~15u;
    const size_t ghf_b  = ((size_t)n_seg * sizeof(float) + 15u) & ~15u;
    const size_t g_b    = ((size_t)n_sd * sizeof(float) + 15u) & ~15u;
    const size_t act_b  = ((size_t)n_sd * sizeof(uint8_t) + 15u) & ~15u;
    const size_t tsk_b  = ((size_t)max_bseg * (size_t)n_det * sizeof(vn_pow_task_t) + 15u) & ~15u;
    const size_t ti_b   = ((size_t)max_bseg * (size_t)n_det * sizeof(int32_t) + 15u) & ~15u;
    const size_t kl_b   = ((size_t)max_bseg * sizeof(int64_t) + 15u) & ~15u;
    const size_t id_b   = ((size_t)max_bseg * sizeof(int32_t) + 15u) & ~15u;
    const size_t nv_pkg_b    = 2u * j_b + ghf_b + 2u * g_b + act_b + 64u;
    const size_t batch_pkg_b = tsk_b + ti_b + kl_b + id_b + 64u;

    void *d_fft = NULL, *d_nv_pkg = NULL, *d_batch_pkg = NULL;
    if ((st = vn_gpu_scratch_get(0, (size_t)max_bseg * per_seg_fft, &d_fft)) != VN_OK ||
        (st = vn_gpu_scratch_get(1, nv_pkg_b, &d_nv_pkg)) != VN_OK ||
        (st = vn_gpu_scratch_get(2, batch_pkg_b, &d_batch_pkg)) != VN_OK) {
        return st;
    }

    size_t stg_need = 2u * j_b + ghf_b + batch_pkg_b + act_b + 64u;
    uint8_t *stg = (uint8_t *)vn_gpu_staging_get(stg_need);
    int own_stg = 0;
    if (!stg) { stg = (uint8_t *)malloc(stg_need); own_stg = 1; }
    if (!stg) return VN_ENOMEM;

    int64_t *h_j0  = (int64_t *)stg;
    int64_t *h_j1  = (int64_t *)(stg + j_b);
    float   *h_ghf = (float *)(stg + 2u * j_b);
    uint8_t *h_batch = stg + 2u * j_b + ghf_b;
    uint8_t *h_act   = h_batch + batch_pkg_b;

    for (int32_t s = 0; s < n_seg; s++) {
        h_j0[s] = g->j0[s];
        h_j1[s] = g->j1[s];
        int64_t len = g->j1[s] - g->j0[s];
        double eh_full = 0.0;
        if (len > 0) {
            if (is_h4) {
                eh_full = (double)len
                          - 0.3 * pow_dirichlet_cos_sum(len, 1, Nf)
                          - 0.6 * pow_dirichlet_cos_sum(len, 2, Nf)
                          - 0.1 * pow_dirichlet_cos_sum(len, 3, Nf);
            } else {
                eh_full = (double)len - pow_dirichlet_cos_sum(len, 1, Nf);
            }
        }
        h_ghf[s] = (eh_full > 1.0e-12)
                       ? (float)(is_h4 ? (2.0 / (20.0 * eh_full)) : (2.0 / (2.0 * eh_full)))
                       : 0.0f;
    }

    int64_t *d_j0  = (int64_t *)d_nv_pkg;
    int64_t *d_j1  = (int64_t *)((char *)d_nv_pkg + j_b);
    float   *d_ghf = (float *)((char *)d_nv_pkg + 2u * j_b);
    float   *d_gb  = (float *)((char *)d_nv_pkg + 2u * j_b + ghf_b);
    float   *d_gh  = (float *)((char *)d_nv_pkg + 2u * j_b + ghf_b + g_b);
    uint8_t *d_act = (uint8_t *)((char *)d_nv_pkg + 2u * j_b + ghf_b + 2u * g_b);

    static cudaEvent_t s_ev_dib_nv = NULL, s_ev_dib_go = NULL;
    if (!s_ev_dib_nv) cudaEventCreateWithFlags(&s_ev_dib_nv, cudaEventDisableTiming);
    if (!s_ev_dib_go) cudaEventCreateWithFlags(&s_ev_dib_go, cudaEventDisableTiming);

    cudaEventRecord(s_ev_dib_go, stream);
    cudaStreamWaitEvent(xfer, s_ev_dib_go, 0);
    cudaMemcpyAsync(d_nv_pkg, stg, 2u * j_b + ghf_b, cudaMemcpyHostToDevice, xfer);
    k_dib_h4_norms_fused<<<(unsigned)n_sd, 256, 0, xfer>>>(
        (const uint64_t *)d_valid, n_words, d_j0, d_j1, d_ghf, n_seg, n_det, Nf, is_h4, d_gb, d_gh, d_act);
    cudaEventRecord(s_ev_dib_nv, xfer);
    cudaMemcpyAsync(h_act, d_act, (size_t)n_sd * sizeof(uint8_t), cudaMemcpyDeviceToHost, xfer);

    const double invNf = 1.0 / (double)Nf;
    for (int32_t s0 = 0; s0 < n_seg; s0 += max_bseg) {
        int32_t bseg = (s0 + max_bseg <= n_seg) ? max_bseg : (n_seg - s0);
        int32_t n_tasks = bseg * n_det;

        vn_pow_task_t *h_tasks = (vn_pow_task_t *)h_batch;
        int32_t *h_ti = (int32_t *)(h_batch + tsk_b);
        int64_t *h_kl = (int64_t *)(h_batch + tsk_b + ti_b);
        int32_t *h_id = (int32_t *)(h_batch + tsk_b + ti_b + kl_b);

        for (int32_t bi = 0; bi < bseg; bi++) {
            int32_t s = s0 + bi;
            int64_t carry = (g->u_fft[s] >= 0.5) ? 1 : 0;
            int64_t k_fft_0 = (out->k0[s] - carry) / 2;
            int64_t kl = k_fft_0 - (int64_t)g->pad_bins / 2 - (int64_t)pad_odd;
            if (fast_wrap) { kl %= Nf; if (kl < 0) kl += Nf; }
            h_kl[bi] = kl;
            h_id[bi] = s;
            for (int32_t d = 0; d < n_det; d++) {
                int32_t ti = bi * n_det + d;
                h_ti[ti] = ti;
                h_tasks[ti].seg = s;
                h_tasks[ti].det = d;
                h_tasks[ti].j0 = g->j0[s];
                h_tasks[ti].len = g->j1[s] - g->j0[s];
                h_tasks[ti].u_fft = g->u_fft[s];
                h_tasks[ti].step_f = (float)(-g->u_fft[s] * invNf);
                h_tasks[ti]._pad = 0;
            }
        }

        cudaMemcpyAsync(d_batch_pkg, h_batch, tsk_b + ti_b + kl_b + id_b, cudaMemcpyHostToDevice, stream);
        const vn_pow_task_t *d_tasks = (const vn_pow_task_t *)d_batch_pkg;
        const int32_t *d_ti = (const int32_t *)((const char *)d_batch_pkg + tsk_b);
        const int64_t *d_kl = (const int64_t *)((const char *)d_batch_pkg + tsk_b + ti_b);
        const int32_t *d_id = (const int32_t *)((const char *)d_batch_pkg + tsk_b + ti_b + kl_b);

        dim3 g1((unsigned)((Nf + 255) / 256), (unsigned)n_tasks);
        k_pow_prep_fft<<<g1, 256, 0, stream>>>(
            (const float *)d_re, (const float *)d_im, bs->stride, bs->n_chan,
            d_tasks, n_tasks, Nf, (cufftComplex *)d_fft);

        cufftHandle plan;
        if ((st = vn_gpu_cufft_plan_get(Nf, n_tasks, CUFFT_FORWARD, &plan)) != VN_OK) break;
        cufftResult cr_ex = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
        if (cr_ex != CUFFT_SUCCESS) {
            st = vn_gpu_report_cufft_err("gpu_spectra_pow/cufftExecC2C", (int)cr_ex);
            break;
        }

        if (s0 == 0) cudaStreamWaitEvent(stream, s_ev_dib_nv, 0);
        dim3 g2((unsigned)((g->stride + 255) / 256), (unsigned)bseg);
        if (use_fp16) {
            k_dib_h4_extract<__half><<<g2, 256, 0, stream>>>(
                (const cufftComplex *)d_fft, d_ti, d_gb + (size_t)s0 * (size_t)n_det,
                d_gh + (size_t)s0 * (size_t)n_det, d_kl, d_id,
                bseg, n_det, n_col, Nf, row_len, g->stride, pad_odd, is_h4, fast_wrap, fp16_centre, (__half *)d_out);
        } else {
            k_dib_h4_extract<float><<<g2, 256, 0, stream>>>(
                (const cufftComplex *)d_fft, d_ti, d_gb + (size_t)s0 * (size_t)n_det,
                d_gh + (size_t)s0 * (size_t)n_det, d_kl, d_id,
                bseg, n_det, n_col, Nf, row_len, g->stride, pad_odd, is_h4, fast_wrap, 0.0f, (float *)d_out);
        }
        if (s0 + max_bseg < n_seg) cudaStreamSynchronize(stream);
    }

    if (st == VN_OK) {
        cudaError_t ce = cudaGetLastError();
        if (ce != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_spectra_pow/kernel", (int)ce, VN_EINTERNAL);
    }
    {
        cudaError_t ce = cudaStreamSynchronize(xfer);
        if (ce != cudaSuccess && st == VN_OK) st = vn_gpu_report_cuda_err("gpu_spectra_pow/xfer_sync", (int)ce, VN_EINTERNAL);
    }
    if (st == VN_OK) st = pow_finish_out(out, d_out, out_elems, use_fp16, fp16_centre, stream);
    else cudaStreamSynchronize(stream);
    uint64_t total_ffts = 0, total_taps = 0;
    if (st == VN_OK) {
        for (int32_t s = 0; s < n_seg; s++) {
            int any = 0;
            for (int32_t d = 0; d < n_det; d++) {
                if (h_act[s * n_det + d]) {
                    any = 1;
                    total_ffts++;
                    total_taps += (uint64_t)n_p * (uint64_t)(is_h4 ? 4 : 2);
                }
            }
            out->seg_active[s] = (uint8_t)any;
        }
    }
    if (own_stg) free(stg);
    if (st == VN_OK && total_ffts > 0) st = vn_count_fft(cnt, Nf, total_ffts);
    if (st == VN_OK) vn_count(cnt, VN_U_SC_TAP, total_taps);
    return st;
}

/* ---- 8-entry host-side sc_a tap + window-autocorrelation cache (zero persistent VRAM!) -------------------------- */
typedef struct {
    int valid;
    int64_t Nf;
    double dt;
    int32_t n_col;
    int32_t Rmax;
    uint64_t sig;
    float *h_gt;
    float *h_ht;
    double *h_Ab; /* [n_col * (2*Rmax + 2)] */
    double *h_Ah; /* [n_col * (2*Rmax + 2)] */
} vn_sca_tap_cache_t;

static vn_sca_tap_cache_t g_sca_cache[8];
static int g_sca_cache_next = 0;

static uint64_t sca_hash_geom(const double *col_fd, const int32_t *Rc, int32_t n_col) {
    uint64_t h = 14695981039346656037ULL;
    for (int32_t c = 0; c < n_col; c++) {
        uint64_t bits = 0;
        memcpy(&bits, &col_fd[c], sizeof bits);
        h = (h ^ bits) * 1099511628211ULL;
        h = (h ^ (uint64_t)(uint32_t)Rc[c]) * 1099511628211ULL;
    }
    return h;
}

/* ==== Antenna 'f' (spec->antenna == VN_ANT_F): CUDA port of sc_a_fast_f (src/spectra/sc_a.c) ===============
 * Same algorithm as the CPU path, per segment s:
 *   1. per-sample antenna matrix M_j = sum_{X valid} (a~_X, b~_X)(a~_X, b~_X)^T and its cosine harmonics
 *      c_0 = sum_j M_j, c_k = 2 sum_j M_j cos(2 pi k j / Nf), k = 1..2Rmax+1 (k_scf_harm: fp32 per thread, fp64 block
 *      and chunk sums; the chunks are summed on the host in a fixed order, so the result is deterministic);
 *   2. host: principal axes (u1, u2) of c_0, scales s_i = (lambda_i / len)^(-1/2), channel 2 dropped when
 *      lambda_2 <= 1e-10 lambda_1, rotated harmonic sums h11 / h22 / h12 and per column the 2x2 inverse-covariance
 *      weights of the bin and half-bin outputs (bit-identical fp64 formulas to the CPU path; taps / Ab / Ah from the
 *      cuda_sc_a host tap cache);
 *   3. k_scf_prep: the two rotated, scaled channels y_i[j] = sum_{X valid} (c_i0 a~_X + c_i1 b~_X) z_X[j] with the
 *      sub-bin ramp and the mod-Nf fold, one batched cuFFT over (segment, channel);
 *   4. k_scf_extract: bin / half-bin chirp filters of both channels and 2 F^H E^-1 F = p|F1|^2 + q|F2|^2 + r Re(F1 F2*).
 * Inactive segments (no detector data) give zero rows and seg_active = 0, as on the CPU. fp32 output only. */
#define VN_SCF_CHUNKS 16

__global__ void k_scf_harm(const float *__restrict__ w, int64_t bs_stride,
                           const uint64_t *__restrict__ valid, int64_t n_words, int32_t n_det,
                           const int64_t *__restrict__ j0s, const int64_t *__restrict__ j1s,
                           int64_t Nf, int32_t n_harm, double *__restrict__ part) {
    const int32_t chunk = (int32_t)blockIdx.x, k = (int32_t)blockIdx.y, s = (int32_t)blockIdx.z;
    const int64_t a = j0s[s], len = j1s[s] - a;
    const float fNf = (float)Nf;
    float sA = 0.0f, sB = 0.0f, sC = 0.0f;
    for (int64_t j = (int64_t)chunk * blockDim.x + threadIdx.x; j < len; j += (int64_t)VN_SCF_CHUNKS * blockDim.x) {
        float qA = 0.0f, qB = 0.0f, qC = 0.0f;
        for (int32_t d = 0; d < n_det; d++) {
            if (!dev_bs_valid(valid, d, n_words, a + j)) continue;
            const float x = __ldg(w + ((size_t)d * 2 + 0) * (size_t)bs_stride + (size_t)(a + j));
            const float y = __ldg(w + ((size_t)d * 2 + 1) * (size_t)bs_stride + (size_t)(a + j));
            qA = fmaf(x, x, qA); qB = fmaf(y, y, qB); qC = fmaf(x, y, qC);
        }
        float cs = 1.0f;
        if (k > 0) {
            const int64_t m = ((int64_t)k * (j % Nf)) % Nf;
            cs = cospif(__fdiv_rn((float)(2 * m), fNf));
        }
        sA = fmaf(qA, cs, sA); sB = fmaf(qB, cs, sB); sC = fmaf(qC, cs, sC);
    }
    __shared__ double red[3][256];
    red[0][threadIdx.x] = (double)sA; red[1][threadIdx.x] = (double)sB; red[2][threadIdx.x] = (double)sC;
    __syncthreads();
    for (int o = (int)blockDim.x / 2; o > 0; o >>= 1) {
        if ((int)threadIdx.x < o) {
            red[0][threadIdx.x] += red[0][threadIdx.x + o];
            red[1][threadIdx.x] += red[1][threadIdx.x + o];
            red[2][threadIdx.x] += red[2][threadIdx.x + o];
        }
        __syncthreads();
    }
    if (threadIdx.x == 0) {
        double *p = part + (((size_t)s * (size_t)n_harm + (size_t)k) * VN_SCF_CHUNKS + (size_t)chunk) * 3u;
        p[0] = red[0][0]; p[1] = red[1][0]; p[2] = red[2][0];
    }
}

/* task.det = channel (0, 1); coef[s][4] = (c10, c11, c20, c21) */
__global__ void k_scf_prep(const float *__restrict__ bs_re, const float *__restrict__ bs_im, int64_t bs_stride,
                           const float *__restrict__ w, const uint64_t *__restrict__ valid, int64_t n_words,
                           int32_t n_det, const vn_pow_task_t *__restrict__ tasks, const float *__restrict__ coef,
                           int32_t n_tasks, int64_t Nf, cufftComplex *__restrict__ fft_buf) {
    const int32_t t = (int32_t)blockIdx.y;
    const int64_t r = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (t >= n_tasks || r >= Nf) return;
    const vn_pow_task_t T = tasks[t];
    if (r >= T.len) {
        fft_buf[(size_t)t * (size_t)Nf + (size_t)r] = make_float2(0.0f, 0.0f);
        return;
    }
    const float c0 = coef[(size_t)T.seg * 4u + 2u * (size_t)T.det + 0u];
    const float c1 = coef[(size_t)T.seg * 4u + 2u * (size_t)T.det + 1u];
    float sr = 0.0f, si = 0.0f;
    for (int64_t j = r; j < T.len; j += Nf) {
        const int64_t pos = T.j0 + j;
        float yr = 0.0f, yi = 0.0f;
        for (int32_t d = 0; d < n_det; d++) {
            if (!dev_bs_valid(valid, d, n_words, pos)) continue;
            const float g = c0 * __ldg(w + ((size_t)d * 2 + 0) * (size_t)bs_stride + (size_t)pos) +
                            c1 * __ldg(w + ((size_t)d * 2 + 1) * (size_t)bs_stride + (size_t)pos);
            yr = fmaf(g, __ldg(bs_re + (size_t)d * (size_t)bs_stride + (size_t)pos), yr);
            yi = fmaf(g, __ldg(bs_im + (size_t)d * (size_t)bs_stride + (size_t)pos), yi);
        }
        if (T.u_fft == 0.0) {
            sr += yr; si += yi;
        } else {
            float rr, ri;
            sincospif(2.0f * (T.step_f * (float)j), &ri, &rr);
            sr = fmaf(yr, rr, fmaf(-yi, ri, sr));
            si = fmaf(yr, ri, fmaf( yi, rr, si));
        }
    }
    fft_buf[(size_t)t * (size_t)Nf + (size_t)r] = make_float2(sr, si);
}

__device__ __forceinline__ void scf_dev_filt(const cufftComplex *__restrict__ row, int64_t k0, int64_t k1,
                                             int64_t k_base, int64_t Nf, int32_t fast_wrap, int32_t R,
                                             const float *__restrict__ gc, const float *__restrict__ hc,
                                             float *zr_o, float *zi_o, float *yr_o, float *yi_o) {
    cufftComplex z0 = __ldg(row + k0);
    cufftComplex z1 = __ldg(row + k1);
    float zr = gc[0] * z0.x, zi = gc[0] * z0.y;
    float yr = hc[0] * (z0.x - z1.x), yi = hc[0] * (z0.y - z1.y);
    float cr = z1.x, ci = z1.y;
    for (int32_t m = 1; m <= R; m++) {
        int64_t km = fast_wrap ? ((k0 - m < 0) ? (k0 - m + Nf) : (k0 - m)) : dev_wrap_bin(k_base - m, Nf);
        cufftComplex zm = __ldg(row + km);
        float sr = zm.x + cr, si = zm.y + ci;
        float gmr = gc[2 * m + 0], gmi = gc[2 * m + 1];
        zr = fmaf(gmr, sr, fmaf(-gmi, si, zr));
        zi = fmaf(gmr, si, fmaf( gmi, sr, zi));
        int64_t kp = fast_wrap ? ((k0 + 1 + m >= Nf) ? (k0 + 1 + m - Nf) : (k0 + 1 + m)) : dev_wrap_bin(k_base + 1 + m, Nf);
        cufftComplex zp = __ldg(row + kp);
        cr = zp.x; ci = zp.y;
        float dr = zm.x - cr, di = zm.y - ci;
        float hmr = hc[2 * m + 0], hmi = hc[2 * m + 1];
        yr = fmaf(hmr, dr, fmaf(-hmi, di, yr));
        yi = fmaf(hmr, di, fmaf( hmi, dr, yi));
    }
    *zr_o = zr; *zi_o = zi; *yr_o = yr; *yi_o = yi;
}

/* fft_buf rows (2 bi, 2 bi + 1) = channels 1, 2 of batch segment bi; wts[s][c][6] = (pb, qb, rb, ph, qh, rh) */
__global__ void k_scf_extract(const cufftComplex *__restrict__ fft_buf, const int64_t *__restrict__ seg_k_fft_lo,
                              const int32_t *__restrict__ seg_ids, const float *__restrict__ gt,
                              const float *__restrict__ ht, const int32_t *__restrict__ Rc, int32_t tap_stride2,
                              const float *__restrict__ wts, int32_t batch_seg, int32_t n_col, int64_t Nf,
                              int64_t row_len, int64_t stride, int32_t pad_odd, int32_t fast_wrap,
                              float *__restrict__ out_data) {
    const int32_t bc = (int32_t)blockIdx.y;
    const int32_t bi = bc / n_col, c = bc % n_col;
    const int64_t p = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    const int64_t n_pairs = (row_len + (int64_t)pad_odd + 1) / 2;
    const int64_t s_pairs = (stride + (int64_t)pad_odd + 1) / 2;
    if (bi >= batch_seg || p >= s_pairs) return;
    const int32_t s = seg_ids[bi];
    float *dst = out_data + ((size_t)s * (size_t)n_col + (size_t)c) * (size_t)stride;
    const int64_t j_even = 2 * p - (int64_t)pad_odd, j_odd = j_even + 1;
    float vb = 0.0f, vh = 0.0f;
    if (p < n_pairs) {
        const float *W = wts + ((size_t)s * (size_t)n_col + (size_t)c) * 6u;
        const float pb = W[0], qb = W[1], rb = W[2], ph = W[3], qh = W[4], rh = W[5];
        if (pb != 0.0f || ph != 0.0f) {
            const int32_t R = Rc[c];
            const float *gc = gt + (size_t)c * (size_t)tap_stride2;
            const float *hc = ht + (size_t)c * (size_t)tap_stride2;
            const int64_t k_base = seg_k_fft_lo[bi] + p;
            const int64_t k0 = fast_wrap ? ((k_base >= Nf) ? (k_base - Nf) : k_base) : dev_wrap_bin(k_base, Nf);
            const int64_t k1 = fast_wrap ? ((k0 + 1 < Nf) ? (k0 + 1) : 0) : dev_wrap_bin(k_base + 1, Nf);
            float zr1, zi1, yr1, yi1, zr2 = 0.0f, zi2 = 0.0f, yr2 = 0.0f, yi2 = 0.0f;
            scf_dev_filt(fft_buf + (size_t)(2 * bi) * (size_t)Nf, k0, k1, k_base, Nf, fast_wrap, R, gc, hc,
                         &zr1, &zi1, &yr1, &yi1);
            if (qb != 0.0f || qh != 0.0f || rb != 0.0f || rh != 0.0f)
                scf_dev_filt(fft_buf + (size_t)(2 * bi + 1) * (size_t)Nf, k0, k1, k_base, Nf, fast_wrap, R, gc, hc,
                             &zr2, &zi2, &yr2, &yi2);
            vb = pb * (zr1 * zr1 + zi1 * zi1) + qb * (zr2 * zr2 + zi2 * zi2) + rb * (zr1 * zr2 + zi1 * zi2);
            vh = ph * (yr1 * yr1 + yi1 * yi1) + qh * (yr2 * yr2 + yi2 * yi2) + rh * (yr1 * yr2 + yi1 * yi2);
        }
    }
    if (j_even >= 0 && j_even < stride) dst[j_even] = (j_even < row_len) ? vb : 0.0f;
    if (j_odd  >= 0 && j_odd  < stride) dst[j_odd]  = (j_odd  < row_len) ? vh : 0.0f;
}

/* 2x2 inverse-covariance weights, identical to scf_weights (src/spectra/sc_a.c) */
static void scf_host_weights(double e11, double e22, double e12, int two, float *p, float *q, float *r) {
    if (!two) {
        *p = (e11 > 1e-300) ? (float)(2.0 / e11) : 0.0f;
        *q = 0.0f; *r = 0.0f;
        return;
    }
    double det = e11 * e22 - e12 * e12;
    if (!(det > 1e-300 * (e11 * e22 + 1e-300))) {
        *p = (e11 > 1e-300) ? (float)(2.0 / e11) : 0.0f;
        *q = 0.0f; *r = 0.0f;
        return;
    }
    *p = (float)(2.0 * e22 / det);
    *q = (float)(2.0 * e11 / det);
    *r = (float)(-4.0 * e12 / det);
}

static vn_status scf_run(const vn_spectra_spec *spec, const vn_bandseries *bs, const vn_gpu_spec_geom *g,
                         vn_segspectra *out, vn_counters *cnt, const int32_t *h_Rc, int32_t Rmax,
                         const vn_sca_tap_cache_t *ce, uint64_t taps_per_pair_sum,
                         const void *d_re, const void *d_im, const void *d_valid, void *d_out, size_t out_elems,
                         int64_t n_words) {
    (void)spec;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    const int32_t n_seg = g->n_seg, n_col = g->n_col, n_det = bs->n_det;
    const int64_t Nf = g->Nf;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int32_t pad_odd = (int32_t)(g->pad_bins & 1);
    const int64_t n_pairs = (row_len + (int64_t)pad_odd + 1) / 2;
    const int64_t s_pairs = (g->stride + (int64_t)pad_odd + 1) / 2;
    const int32_t fast_wrap = (n_pairs <= Nf && Rmax + 2 < Nf) ? 1 : 0;
    const int32_t KH = 2 * Rmax + 1, n_harm = KH + 1;
    const int32_t tap_stride2 = (Rmax + 1) * 2;
    const int32_t ac_stride = 2 * Rmax + 2;
    const size_t tap_bytes = (size_t)n_col * (size_t)tap_stride2 * sizeof(float);
    vn_status st = VN_OK;

    void *d_w = NULL;
    const size_t w_bytes = sizeof(float) * (size_t)n_det * 2u * (size_t)bs->stride;
    if ((st = vn_gpu_res_get_ro(bs->weight, w_bytes, &d_w)) != VN_OK) return st;

    /* batch size (2 channel FFTs per segment), same slab rule as the per-detector path */
    size_t per_seg_fft = 2u * (size_t)Nf * sizeof(cufftComplex);
    size_t used = vn_gpu_vram_used(), budget = vn_gpu_vram_budget();
    size_t slab_cap = (budget >= (12ULL << 30)) ? (64ULL << 20) : (8ULL << 20);
    size_t rem = (budget > used + (64ULL << 20)) ? (budget - used - (64ULL << 20)) : (64ULL << 20);
    if (slab_cap > rem / 2) slab_cap = rem / 2;
    if (slab_cap < per_seg_fft) slab_cap = per_seg_fft;
    int32_t max_bseg = (int32_t)(slab_cap / per_seg_fft);
    if (max_bseg < 1) max_bseg = 1;
    if (max_bseg > n_seg) max_bseg = n_seg;
    if ((int64_t)max_bseg * 2 > 65535LL) max_bseg = 65535 / 2;
    if ((int64_t)max_bseg * (int64_t)n_col > 65535LL) max_bseg = 65535 / n_col;
    if (max_bseg < 1) max_bseg = 1;

    /* device package: Rc | gt | ht | j0 | j1 | coef [n_seg][4] | wts [n_seg][n_col][6] | tasks | kl | ids */
    const size_t rc_b = ((size_t)n_col * sizeof(int32_t) + 15u) & ~15u;
    const size_t tap_al = (tap_bytes + 15u) & ~15u;
    const size_t j_b = ((size_t)n_seg * sizeof(int64_t) + 15u) & ~15u;
    const size_t coef_b = ((size_t)n_seg * 4u * sizeof(float) + 15u) & ~15u;
    const size_t wts_b = ((size_t)n_seg * (size_t)n_col * 6u * sizeof(float) + 15u) & ~15u;
    const size_t tsk_b = ((size_t)max_bseg * 2u * sizeof(vn_pow_task_t) + 15u) & ~15u;
    const size_t kl_b = ((size_t)max_bseg * sizeof(int64_t) + 15u) & ~15u;
    const size_t id_b = ((size_t)max_bseg * sizeof(int32_t) + 15u) & ~15u;
    const size_t head_b = rc_b + 2u * tap_al + 2u * j_b;
    const size_t pkg_b = head_b + coef_b + wts_b + tsk_b + kl_b + id_b + 64u;
    const size_t part_n = (size_t)n_seg * (size_t)n_harm * VN_SCF_CHUNKS * 3u;
    void *d_pkg = NULL, *d_part = NULL, *d_fft = NULL;
    if ((st = vn_gpu_scratch_get(1, pkg_b, &d_pkg)) != VN_OK ||
        (st = vn_gpu_scratch_get(2, part_n * sizeof(double), &d_part)) != VN_OK ||
        (st = vn_gpu_scratch_get(0, (size_t)max_bseg * per_seg_fft, &d_fft)) != VN_OK) return st;
    char *dp = (char *)d_pkg;
    int32_t *d_Rc = (int32_t *)dp; dp += rc_b;
    float *d_gt = (float *)dp; dp += tap_al;
    float *d_ht = (float *)dp; dp += tap_al;
    int64_t *d_j0 = (int64_t *)dp; dp += j_b;
    int64_t *d_j1 = (int64_t *)dp; dp += j_b;
    float *d_coef = (float *)dp; dp += coef_b;
    float *d_wts = (float *)dp; dp += wts_b;
    vn_pow_task_t *d_tasks = (vn_pow_task_t *)dp; dp += tsk_b;
    int64_t *d_kl = (int64_t *)dp; dp += kl_b;
    int32_t *d_id = (int32_t *)dp;

    uint8_t *h = (uint8_t *)malloc(pkg_b + part_n * sizeof(double) + (size_t)n_seg);
    if (!h) return VN_ENOMEM;
    double *h_part = (double *)(h + pkg_b);
    uint8_t *h_act = h + pkg_b + part_n * sizeof(double);
    {
        uint8_t *hp = h;
        memcpy(hp, h_Rc, (size_t)n_col * sizeof(int32_t)); hp += rc_b;
        memcpy(hp, ce->h_gt, tap_bytes); hp += tap_al;
        memcpy(hp, ce->h_ht, tap_bytes); hp += tap_al;
        memcpy(hp, g->j0, (size_t)n_seg * sizeof(int64_t)); hp += j_b;
        memcpy(hp, g->j1, (size_t)n_seg * sizeof(int64_t));
    }
    cudaMemcpyAsync(d_pkg, h, head_b, cudaMemcpyHostToDevice, stream);

    /* 1. harmonic sums of the antenna matrix */
    {
        dim3 gh((unsigned)VN_SCF_CHUNKS, (unsigned)n_harm, (unsigned)n_seg);
        k_scf_harm<<<gh, 256, 0, stream>>>((const float *)d_w, bs->stride, (const uint64_t *)d_valid, n_words, n_det,
                                           d_j0, d_j1, Nf, n_harm, (double *)d_part);
        cudaMemcpyAsync(h_part, d_part, part_n * sizeof(double), cudaMemcpyDeviceToHost, stream);
        cudaError_t ce1 = cudaStreamSynchronize(stream);
        if (ce1 != cudaSuccess) {
            free(h);
            return vn_gpu_report_cuda_err("gpu_spectra_pow/scf_harm", (int)ce1, VN_EINTERNAL);
        }
    }

    /* 2. host: rotation, scales, per-column inverse-covariance weights (fp64, as sc_a_fast_f) */
    float *h_coef = (float *)(h + head_b);
    float *h_wts = (float *)(h + head_b + coef_b);
    int n_two = 0, n_act = 0;
    for (int32_t s = 0; s < n_seg; s++) {
        double cA[2 * VN_SCA_GPU_MAXR + 2], cB[2 * VN_SCA_GPU_MAXR + 2], cC[2 * VN_SCA_GPU_MAXR + 2];
        for (int32_t k = 0; k < n_harm; k++) {
            double a = 0.0, b = 0.0, c = 0.0;
            const double *pp = h_part + ((size_t)s * (size_t)n_harm + (size_t)k) * VN_SCF_CHUNKS * 3u;
            for (int ch = 0; ch < VN_SCF_CHUNKS; ch++) { a += pp[3 * ch]; b += pp[3 * ch + 1]; c += pp[3 * ch + 2]; }
            const double f = (k == 0) ? 1.0 : 2.0;
            cA[k] = f * a; cB[k] = f * b; cC[k] = f * c;
        }
        float *cf = h_coef + (size_t)s * 4u;
        float *ws = h_wts + (size_t)s * (size_t)n_col * 6u;
        const double SA = cA[0], SB = cB[0], SC = cC[0];
        const int64_t len = g->j1[s] - g->j0[s];
        if (!(SA + SB > 0.0)) {
            h_act[s] = 0;
            cf[0] = cf[1] = cf[2] = cf[3] = 0.0f;
            memset(ws, 0, sizeof(float) * (size_t)n_col * 6u);
            continue;
        }
        h_act[s] = 1;
        n_act++;
        const double th = 0.5 * atan2(2.0 * SC, SA - SB);
        const double u10 = cos(th), u11 = sin(th), u20 = -u11, u21 = u10;
        const double l1 = u10 * u10 * SA + u11 * u11 * SB + 2.0 * u10 * u11 * SC;
        const double l2 = u20 * u20 * SA + u21 * u21 * SB + 2.0 * u20 * u21 * SC;
        const int two = (l2 > 1e-10 * l1);
        n_two += two;
        const double s1 = sqrt((double)len / l1), s2 = two ? sqrt((double)len / l2) : 0.0;
        cf[0] = (float)(s1 * u10); cf[1] = (float)(s1 * u11); cf[2] = (float)(s2 * u20); cf[3] = (float)(s2 * u21);
        double h11[2 * VN_SCA_GPU_MAXR + 2], h22[2 * VN_SCA_GPU_MAXR + 2], h12[2 * VN_SCA_GPU_MAXR + 2];
        for (int32_t k = 0; k < n_harm; k++) {
            h11[k] = s1 * s1 * (u10 * u10 * cA[k] + u11 * u11 * cB[k] + 2.0 * u10 * u11 * cC[k]);
            h22[k] = s2 * s2 * (u20 * u20 * cA[k] + u21 * u21 * cB[k] + 2.0 * u20 * u21 * cC[k]);
            h12[k] = s1 * s2 * (u10 * u20 * cA[k] + u11 * u21 * cB[k] + (u10 * u21 + u11 * u20) * cC[k]);
        }
        for (int32_t c = 0; c < n_col; c++) {
            const int R = h_Rc[c];
            const double *Ab = ce->h_Ab + (size_t)c * (size_t)ac_stride, *Ah = ce->h_Ah + (size_t)c * (size_t)ac_stride;
            double b11 = 0.0, b22 = 0.0, b12 = 0.0, e11 = 0.0, e22 = 0.0, e12 = 0.0;
            for (int k = 0; k <= 2 * R; k++) { b11 += Ab[k] * h11[k]; b22 += Ab[k] * h22[k]; b12 += Ab[k] * h12[k]; }
            for (int k = 0; k <= 2 * R + 1; k++) { e11 += Ah[k] * h11[k]; e22 += Ah[k] * h22[k]; e12 += Ah[k] * h12[k]; }
            float *W = ws + (size_t)c * 6u;
            scf_host_weights(b11, b22, b12, two, &W[0], &W[1], &W[2]);
            scf_host_weights(e11, e22, e12, two, &W[3], &W[4], &W[5]);
        }
    }
    cudaMemcpyAsync(d_coef, h_coef, coef_b + wts_b, cudaMemcpyHostToDevice, stream);

    /* 3-4. channels, cuFFT, filters (batches of segments) */
    const double invNf = 1.0 / (double)Nf;
    vn_pow_task_t *h_tasks = (vn_pow_task_t *)(h + head_b + coef_b + wts_b);
    int64_t *h_kl = (int64_t *)(h + head_b + coef_b + wts_b + tsk_b);
    int32_t *h_id = (int32_t *)(h + head_b + coef_b + wts_b + tsk_b + kl_b);
    for (int32_t s0 = 0; s0 < n_seg && st == VN_OK; s0 += max_bseg) {
        const int32_t bseg = (s0 + max_bseg <= n_seg) ? max_bseg : (n_seg - s0);
        const int32_t n_tasks = 2 * bseg;
        if (s0 > 0) cudaStreamSynchronize(stream);   /* host task arrays are reused */
        for (int32_t bi = 0; bi < bseg; bi++) {
            const int32_t s = s0 + bi;
            const int64_t carry = (g->u_fft[s] >= 0.5) ? 1 : 0;
            int64_t kl = (out->k0[s] - carry) / 2 - (int64_t)g->pad_bins / 2 - (int64_t)pad_odd;
            if (fast_wrap) { kl %= Nf; if (kl < 0) kl += Nf; }
            h_kl[bi] = kl;
            h_id[bi] = s;
            for (int32_t chn = 0; chn < 2; chn++) {
                vn_pow_task_t *T = &h_tasks[2 * bi + chn];
                T->seg = s; T->det = chn;
                T->j0 = g->j0[s]; T->len = g->j1[s] - g->j0[s];
                T->u_fft = g->u_fft[s]; T->step_f = (float)(-g->u_fft[s] * invNf); T->_pad = 0;
            }
        }
        cudaMemcpyAsync(d_tasks, h_tasks, tsk_b + kl_b + id_b, cudaMemcpyHostToDevice, stream);
        dim3 g1((unsigned)((Nf + 255) / 256), (unsigned)n_tasks);
        k_scf_prep<<<g1, 256, 0, stream>>>((const float *)d_re, (const float *)d_im, bs->stride, (const float *)d_w,
                                           (const uint64_t *)d_valid, n_words, n_det, d_tasks, d_coef, n_tasks, Nf,
                                           (cufftComplex *)d_fft);
        cufftHandle plan;
        if ((st = vn_gpu_cufft_plan_get(Nf, n_tasks, CUFFT_FORWARD, &plan)) != VN_OK) break;
        cufftResult cr = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
        if (cr != CUFFT_SUCCESS) { st = vn_gpu_report_cufft_err("gpu_spectra_pow/scf_cufftExecC2C", (int)cr); break; }
        dim3 g2((unsigned)((s_pairs + 255) / 256), (unsigned)(bseg * n_col));
        k_scf_extract<<<g2, 256, 0, stream>>>((const cufftComplex *)d_fft, d_kl, d_id, d_gt, d_ht, d_Rc, tap_stride2,
                                              d_wts, bseg, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap,
                                              (float *)d_out);
    }
    if (st == VN_OK) {
        cudaError_t e = cudaGetLastError();
        if (e != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_spectra_pow/scf_kernel", (int)e, VN_EINTERNAL);
    }
    if (st == VN_OK) st = pow_finish_out(out, d_out, out_elems, 0, 0.0f, stream);
    else cudaStreamSynchronize(stream);
    if (st == VN_OK) {
        uint64_t total_ffts = 0, total_taps = 0;
        for (int32_t s = 0; s < n_seg; s++) {
            out->seg_active[s] = h_act[s];
        }
        /* counters as sc_a_fast_f: n_ch FFTs and n_ch x n_pairs x sum(4R + 3) taps per active segment */
        for (int32_t s = 0; s < n_seg; s++) {
            if (!h_act[s]) continue;
            const float *cf = h_coef + (size_t)s * 4u;
            const uint64_t n_ch = (cf[2] != 0.0f || cf[3] != 0.0f) ? 2u : 1u;
            total_ffts += n_ch;
            total_taps += n_ch * (uint64_t)n_pairs * taps_per_pair_sum;
        }
        (void)n_two; (void)n_act;
        if (total_ffts > 0) st = vn_count_fft(cnt, Nf, total_ffts);
        if (st == VN_OK) vn_count(cnt, VN_U_SC_TAP, total_taps);
    }
    free(h);
    return st;
}

/* ---- public entry 3: vn_gpu_spec_sc_a (host tap cache + zero-sync async norms on stream_xfer!) ------------------ */
extern "C" vn_status vn_gpu_spec_sc_a(const vn_spectra_spec *spec, const vn_bandseries *bs,
                                      const vn_gpu_spec_geom *g, vn_segspectra *out, vn_counters *cnt) {
    if (!spec || !bs || !g || !out) return VN_EINVAL;
    const int ant_f = (spec->antenna == VN_ANT_F);   /* 4-dof F-statistic channels (scf_run) */
    if (ant_f && (!bs->weight || bs->merged || bs->n_chan != 1)) return VN_EINVAL;   /* as sc_a_fast_f */
    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    cudaStream_t xfer   = (cudaStream_t)vn_gpu_stream_xfer();

    const int32_t n_seg = g->n_seg, n_col = g->n_col, n_det = bs->n_det;
    const int32_t n_sd  = n_seg * n_det;
    const int64_t Nf = g->Nf;
    const double T_eff = (double)Nf * bs->dt;
    const int64_t row_len = (int64_t)g->n_bins + 2 * (int64_t)g->pad_bins;
    const int32_t pad_odd = (int32_t)(g->pad_bins & 1);
    const int64_t n_pairs = (row_len + (int64_t)pad_odd + 1) / 2;
    const int64_t s_pairs = (g->stride + (int64_t)pad_odd + 1) / 2;

    int32_t h_Rc_stk[64];
    int32_t *h_Rc = (n_col <= 64) ? h_Rc_stk : (int32_t *)malloc(sizeof(int32_t) * (size_t)n_col);
    if (!h_Rc) return VN_ENOMEM;
    int32_t Rmax = 0;
    uint64_t taps_per_pair_sum = 0;
    for (int32_t c = 0; c < n_col; c++) {
        int32_t R;
        if (spec->sc_R > 0) {
            R = spec->sc_R;
        } else {
            /* same rule as vn__sc_a_auto_R (src/spectra/spectra_internal.h; de-chirp-centre column) */
            double yc = out->col_fd[c] * T_eff * T_eff;
            if (fabs(yc) < 1.0e-12) R = (int32_t)ceil(0.5 * fabs(g->col_dfd * T_eff * T_eff)) + 1;
            else {
                R = (int32_t)ceil(0.5 * fabs(yc)) + 1;
                if (R < 1) R = 1;
            }
        }
        if (R > VN_SCA_GPU_MAXR) { if (h_Rc != h_Rc_stk) free(h_Rc); return VN_ENOTIMPL; }
        h_Rc[c] = R;
        if (R > Rmax) Rmax = R;
        taps_per_pair_sum += (uint64_t)(4 * R + 3);
    }
    const int32_t fast_wrap = (n_pairs <= Nf && Rmax + 2 < Nf) ? 1 : 0;

    const int use_fp16 = ant_f ? 0 : vn_gpu_should_use_fp16_spectra(spec);   /* antenna 'f': f32 only */
    const float fp16_centre = VN_GPU_FP16_CENTRE;
    void *d_re = NULL, *d_im = NULL, *d_valid = NULL, *d_out = NULL;
    size_t out_elems = 0;
    int64_t n_words = 0;
    if ((st = pow_bind_io(bs, g, out, use_fp16, fp16_centre, &d_re, &d_im, &d_valid, &d_out, &out_elems, &n_words)) != VN_OK) {
        if (h_Rc != h_Rc_stk) free(h_Rc);
        return st;
    }

    const int32_t tap_stride2 = (Rmax + 1) * 2;
    const int32_t acc_stride  = Rmax + 1;
    const int32_t ac_stride   = 2 * Rmax + 2;
    const size_t tap_bytes    = (size_t)n_col * (size_t)tap_stride2 * sizeof(float);
    const size_t tap_al       = (tap_bytes + 15u) & ~15u;
    const size_t rc_bytes     = ((size_t)n_col * sizeof(int32_t) + 15u) & ~15u;

    /* Look up (or build once) pure-geometry (gt, ht, Ab, Ah) taps in 8-entry host cache */
    uint64_t geom_sig = sca_hash_geom(out->col_fd, h_Rc, n_col);
    vn_sca_tap_cache_t *ce = NULL;
    for (int i = 0; i < 8; i++) {
        if (g_sca_cache[i].valid && g_sca_cache[i].Nf == Nf && g_sca_cache[i].dt == bs->dt &&
            g_sca_cache[i].n_col == n_col && g_sca_cache[i].Rmax == Rmax && g_sca_cache[i].sig == geom_sig) {
            ce = &g_sca_cache[i];
            break;
        }
    }
    if (!ce) {
        int slot = g_sca_cache_next;
        g_sca_cache_next = (g_sca_cache_next + 1) & 7;
        ce = &g_sca_cache[slot];
        free(ce->h_gt); free(ce->h_ht); free(ce->h_Ab); free(ce->h_Ah);
        memset(ce, 0, sizeof *ce);
        ce->h_gt = (float *)calloc((size_t)n_col * (size_t)tap_stride2, sizeof(float));
        ce->h_ht = (float *)calloc((size_t)n_col * (size_t)tap_stride2, sizeof(float));
        ce->h_Ab = (double *)calloc((size_t)n_col * (size_t)ac_stride, sizeof(double));
        ce->h_Ah = (double *)calloc((size_t)n_col * (size_t)ac_stride, sizeof(double));
        if (!ce->h_gt || !ce->h_ht || !ce->h_Ab || !ce->h_Ah) {
            free(ce->h_gt); free(ce->h_ht); free(ce->h_Ab); free(ce->h_Ah);
            memset(ce, 0, sizeof *ce);
            if (h_Rc != h_Rc_stk) free(h_Rc);
            return VN_ENOMEM;
        }

        int use_fft_taps = (Nf >= 32 && Rmax < Nf / 2);
        if (use_fft_taps) {
            int32_t *nz_col = (int32_t *)malloc(sizeof(int32_t) * (size_t)n_col);
            double *nz_fd = (double *)malloc(sizeof(double) * (size_t)n_col);
            if (!nz_col || !nz_fd) {
                free(nz_col); free(nz_fd);
                if (h_Rc != h_Rc_stk) free(h_Rc);
                return VN_ENOMEM;
            }
            int32_t n_nz = 0;
            for (int32_t c = 0; c < n_col; c++) {
                if (fabs(out->col_fd[c]) == 0.0) {
                    double gr[VN_SCA_GPU_MAXR + 1] = {0}, gi[VN_SCA_GPU_MAXR + 1] = {0};
                    double hr[VN_SCA_GPU_MAXR + 1] = {0}, hi[VN_SCA_GPU_MAXR + 1] = {0};
                    int R = h_Rc[c];
                    gr[0] = 1.0;
                    for (int m = 0; m <= R; m++) {
                        double ang = M_PI * (double)(2 * m + 1) / (2.0 * (double)Nf);
                        hr[m] = cos(ang) / sin(ang);
                    }
                    pow_sc_a_normalize_taps(R, gr, gi, hr, hi,
                                            ce->h_gt + (size_t)c * (size_t)tap_stride2,
                                            ce->h_ht + (size_t)c * (size_t)tap_stride2);
                } else {
                    nz_col[n_nz] = c;
                    nz_fd[n_nz] = out->col_fd[c];
                    n_nz++;
                }
            }
            if (n_nz > 0) {
                size_t chirp_bytes = (size_t)(2 * n_nz) * (size_t)Nf * sizeof(cufftComplex);
                size_t gh_bytes = (size_t)(2 * n_nz) * (size_t)acc_stride * sizeof(cufftComplex);
                void *d_cbuf = NULL, *d_gh = NULL, *d_cfd = NULL;
                if ((st = vn_gpu_scratch_get(0, chirp_bytes, &d_cbuf)) != VN_OK ||
                    (st = vn_gpu_scratch_get(1, gh_bytes, &d_gh)) != VN_OK ||
                    (st = vn_gpu_scratch_get(4, (size_t)n_nz * sizeof(double), &d_cfd)) != VN_OK) {
                    free(nz_col); free(nz_fd);
                    if (h_Rc != h_Rc_stk) free(h_Rc);
                    return st;
                }
                cudaMemcpyAsync(d_cfd, nz_fd, (size_t)n_nz * sizeof(double), cudaMemcpyHostToDevice, stream);
                dim3 gc((unsigned)((Nf + 255) / 256), (unsigned)n_nz);
                k_sc_a_fill_chirps<<<gc, 256, 0, stream>>>(Nf, bs->dt, (const double *)d_cfd, n_nz, (cufftComplex *)d_cbuf);
                cufftHandle cplan;
                st = vn_gpu_cufft_plan_get(Nf, 2 * n_nz, CUFFT_FORWARD, &cplan);
                cufftResult cr_c = (st == VN_OK)
                    ? cufftExecC2C(cplan, (cufftComplex *)d_cbuf, (cufftComplex *)d_cbuf, CUFFT_FORWARD)
                    : CUFFT_SUCCESS;
                if (st != VN_OK || cr_c != CUFFT_SUCCESS) {
                    free(nz_col); free(nz_fd);
                    if (h_Rc != h_Rc_stk) free(h_Rc);
                    return (st != VN_OK) ? st : vn_gpu_report_cufft_err("gpu_spectra_pow/sc_a_chirp_cufftExecC2C", (int)cr_c);
                }
                dim3 ge((unsigned)((acc_stride + 63) / 64), (unsigned)n_nz);
                k_sc_a_extract_chirp_bins<<<ge, 64, 0, stream>>>(
                    (const cufftComplex *)d_cbuf, Nf, n_nz, Rmax, (cufftComplex *)d_gh);
                cufftComplex *h_gh = (cufftComplex *)malloc(gh_bytes);
                if (!h_gh) {
                    free(nz_col); free(nz_fd);
                    if (h_Rc != h_Rc_stk) free(h_Rc);
                    return VN_ENOMEM;
                }
                cudaMemcpyAsync(h_gh, d_gh, gh_bytes, cudaMemcpyDeviceToHost, stream);
                cudaError_t ce_gh = cudaStreamSynchronize(stream);
                if (ce_gh != cudaSuccess) {
                    free(h_gh); free(nz_col); free(nz_fd);
                    if (h_Rc != h_Rc_stk) free(h_Rc);
                    return vn_gpu_report_cuda_err("gpu_spectra_pow/sc_a_gh_sync", (int)ce_gh, VN_EINTERNAL);
                }
                for (int32_t i = 0; i < n_nz; i++) {
                    int32_t c = nz_col[i];
                    int R = h_Rc[c];
                    double gr[VN_SCA_GPU_MAXR + 1], gi[VN_SCA_GPU_MAXR + 1];
                    double hr[VN_SCA_GPU_MAXR + 1], hi[VN_SCA_GPU_MAXR + 1];
                    const cufftComplex *gv = h_gh + (size_t)(2 * i + 0) * (size_t)acc_stride;
                    const cufftComplex *hv = h_gh + (size_t)(2 * i + 1) * (size_t)acc_stride;
                    for (int m = 0; m <= R; m++) {
                        gr[m] = (double)gv[m].x; gi[m] = (double)gv[m].y;
                        hr[m] = (double)hv[m].x; hi[m] = (double)hv[m].y;
                    }
                    pow_sc_a_normalize_taps(R, gr, gi, hr, hi,
                                            ce->h_gt + (size_t)c * (size_t)tap_stride2,
                                            ce->h_ht + (size_t)c * (size_t)tap_stride2);
                }
                free(h_gh);
            }
            free(nz_col); free(nz_fd);
        } else {
            size_t cfd_b = ((size_t)n_col * sizeof(double) + 15u) & ~15u;
            size_t tacc_b = ((size_t)n_col * (size_t)acc_stride * 4u * sizeof(double) + 15u) & ~15u;
            void *d_t = NULL;
            if ((st = vn_gpu_scratch_get(4, cfd_b + rc_bytes + 2u * tap_al + tacc_b + 64u, &d_t)) != VN_OK) {
                if (h_Rc != h_Rc_stk) free(h_Rc);
                return st;
            }
            char *tp = (char *)d_t;
            double *d_cfd = (double *)tp; tp += cfd_b;
            int32_t *d_Rc_t = (int32_t *)tp; tp += rc_bytes;
            float *d_gt_t = (float *)tp; tp += tap_al;
            float *d_ht_t = (float *)tp; tp += tap_al;
            double *d_tacc = (double *)tp;
            cudaMemcpyAsync(d_cfd, out->col_fd, (size_t)n_col * sizeof(double), cudaMemcpyHostToDevice, stream);
            cudaMemcpyAsync(d_Rc_t, h_Rc, (size_t)n_col * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
            cudaMemsetAsync(d_tacc, 0, tacc_b, stream);
            dim3 g_ta((unsigned)VN_POW_RED_CHUNKS, (unsigned)n_col);
            k_sc_a_build_taps_accum<<<g_ta, 256, 0, stream>>>(
                Nf, bs->dt, d_cfd, d_Rc_t, n_col, acc_stride, d_tacc);
            k_sc_a_build_taps_fin<<<(unsigned)((n_col + 63) / 64), 64, 0, stream>>>(
                Nf, d_Rc_t, n_col, acc_stride, tap_stride2, d_tacc, d_gt_t, d_ht_t);
            cudaMemcpyAsync(ce->h_gt, d_gt_t, tap_bytes, cudaMemcpyDeviceToHost, stream);
            cudaMemcpyAsync(ce->h_ht, d_ht_t, tap_bytes, cudaMemcpyDeviceToHost, stream);
            cudaError_t ce_rc = cudaStreamSynchronize(stream);
            if (ce_rc != cudaSuccess) {
                if (h_Rc != h_Rc_stk) free(h_Rc);
                return vn_gpu_report_cuda_err("gpu_spectra_pow/sc_a_taps_sync", (int)ce_rc, VN_EINTERNAL);
            }
        }
        for (int32_t c = 0; c < n_col; c++) {
            pow_sc_a_window_autocorr(h_Rc[c], ce->h_gt + (size_t)c * (size_t)tap_stride2,
                                     ce->h_ht + (size_t)c * (size_t)tap_stride2,
                                     ce->h_Ab + (size_t)c * (size_t)ac_stride,
                                     ce->h_Ah + (size_t)c * (size_t)ac_stride);
        }
        ce->Nf = Nf; ce->dt = bs->dt; ce->n_col = n_col; ce->Rmax = Rmax; ce->sig = geom_sig; ce->valid = 1;
    }
    if (ant_f) {
        st = scf_run(spec, bs, g, out, cnt, h_Rc, Rmax, ce, taps_per_pair_sum, d_re, d_im, d_valid, d_out, out_elems,
                     n_words);
        if (h_Rc != h_Rc_stk) free(h_Rc);
        return st;
    }

    size_t per_seg_fft = (size_t)n_det * (size_t)Nf * sizeof(cufftComplex);
    /* Keep d_fft L2-resident (8 MiB on tight cards; 64 MiB on >= 12 GiB GPUs to eliminate hundreds of tiny launches). */
    size_t used = vn_gpu_vram_used(), budget = vn_gpu_vram_budget();
    size_t slab_cap = (budget >= (12ULL << 30)) ? (64ULL << 20) : (8ULL << 20);
    size_t rem = (budget > used + (64ULL << 20)) ? (budget - used - (64ULL << 20)) : (64ULL << 20);
    if (slab_cap > rem / 2) slab_cap = rem / 2;
    if (slab_cap < per_seg_fft) slab_cap = per_seg_fft;
    int32_t max_bseg = (int32_t)(slab_cap / per_seg_fft);
    if (max_bseg < 1) max_bseg = 1;
    if (max_bseg > n_seg) max_bseg = n_seg;
    if ((int64_t)max_bseg * (int64_t)n_det > 65535LL) max_bseg = 65535 / n_det;
    if (max_bseg < 1) max_bseg = 1;

    const size_t j_b     = ((size_t)n_seg * sizeof(int64_t) + 15u) & ~15u;
    if ((int64_t)max_bseg * (int64_t)n_col > 65535LL) max_bseg = 65535 / n_col;
    if (max_bseg < 1) max_bseg = 1;
    const size_t wf_b    = ((size_t)n_seg * (size_t)n_col * sizeof(float) + 15u) & ~15u;
    const size_t norm_n  = (size_t)n_sd * (size_t)n_col;
    const size_t norm_b  = (norm_n * sizeof(float) + 15u) & ~15u;
    const size_t act_b   = ((size_t)n_sd * sizeof(uint8_t) + 15u) & ~15u;
    const size_t tsk_b   = ((size_t)max_bseg * (size_t)n_det * sizeof(vn_pow_task_t) + 15u) & ~15u;
    const size_t ti_b    = ((size_t)max_bseg * (size_t)n_det * sizeof(int32_t) + 15u) & ~15u;
    const size_t kl_b    = ((size_t)max_bseg * sizeof(int64_t) + 15u) & ~15u;
    const size_t id_b    = ((size_t)max_bseg * sizeof(int32_t) + 15u) & ~15u;

    const size_t xfer_h2d_b  = rc_bytes + 2u * tap_al + 2u * j_b + 2u * wf_b;
    const size_t xfer_pkg_b  = xfer_h2d_b + 2u * norm_b + act_b + 32u;
    const size_t batch_pkg_b = tsk_b + ti_b + kl_b + id_b + 64u;

    void *d_fft = NULL, *d_xfer_pkg = NULL, *d_batch_pkg = NULL;
    if ((st = vn_gpu_scratch_get(0, (size_t)max_bseg * per_seg_fft, &d_fft)) != VN_OK ||
        (st = vn_gpu_scratch_get(1, xfer_pkg_b, &d_xfer_pkg)) != VN_OK ||
        (st = vn_gpu_scratch_get(2, batch_pkg_b, &d_batch_pkg)) != VN_OK) {
        if (h_Rc != h_Rc_stk) free(h_Rc);
        return st;
    }

    size_t stg_need = xfer_h2d_b + batch_pkg_b + act_b + 32u;
    uint8_t *stg = (uint8_t *)vn_gpu_staging_get(stg_need);
    int own_stg = 0;
    if (!stg) { stg = (uint8_t *)malloc(stg_need); own_stg = 1; }
    if (!stg) { if (h_Rc != h_Rc_stk) free(h_Rc); return VN_ENOMEM; }

    uint8_t *hp = stg;
    int32_t *h_Rc_p = (int32_t *)hp; hp += rc_bytes;
    float   *h_gt_p = (float *)hp;   hp += tap_al;
    float   *h_ht_p = (float *)hp;   hp += tap_al;
    int64_t *h_j0_p = (int64_t *)hp; hp += j_b;
    int64_t *h_j1_p = (int64_t *)hp; hp += j_b;
    float   *h_wbf  = (float *)hp;   hp += wf_b;
    float   *h_whf  = (float *)hp;   hp += wf_b;
    uint8_t *h_batch = hp;           hp += batch_pkg_b;
    uint8_t *h_act   = hp;           hp += act_b;
    int32_t *h_gap_p = (int32_t *)hp;

    memcpy(h_Rc_p, h_Rc, (size_t)n_col * sizeof(int32_t));
    memcpy(h_gt_p, ce->h_gt, tap_bytes);
    memcpy(h_ht_p, ce->h_ht, tap_bytes);
    memcpy(h_j0_p, g->j0, (size_t)n_seg * sizeof(int64_t));
    memcpy(h_j1_p, g->j1, (size_t)n_seg * sizeof(int64_t));

    /* O(R) closed-form gap-free (wb, wh) on host */
    for (int32_t s = 0; s < n_seg; s++) {
        int64_t len = g->j1[s] - g->j0[s];
        double dc[2 * VN_SCA_GPU_MAXR + 2];
        int max_d = 2 * Rmax + 1;
        for (int d = 1; d <= max_d; d++) dc[d] = pow_dirichlet_cos_sum(len, d, Nf);
        for (int32_t c = 0; c < n_col; c++) {
            int R = h_Rc[c];
            const double *Ab = ce->h_Ab + (size_t)c * (size_t)ac_stride;
            const double *Ah = ce->h_Ah + (size_t)c * (size_t)ac_stride;
            double eb = Ab[0] * (double)len;
            for (int d = 1; d <= 2 * R; d++) eb += 2.0 * Ab[d] * dc[d];
            double eh = Ah[0] * (double)len;
            for (int d = 1; d <= 2 * R + 1; d++) eh += 2.0 * Ah[d] * dc[d];
            h_wbf[(size_t)s * (size_t)n_col + (size_t)c] = (eb > 1.0e-12) ? (float)(2.0 / eb) : 0.0f;
            h_whf[(size_t)s * (size_t)n_col + (size_t)c] = (eh > 1.0e-12) ? (float)(2.0 / eh) : 0.0f;
        }
    }

    char *dp = (char *)d_xfer_pkg;
    int32_t *d_Rc  = (int32_t *)dp; dp += rc_bytes;
    float   *d_gt  = (float *)dp;   dp += tap_al;
    float   *d_ht  = (float *)dp;   dp += tap_al;
    int64_t *d_j0  = (int64_t *)dp; dp += j_b;
    int64_t *d_j1  = (int64_t *)dp; dp += j_b;
    float   *d_wbf = (float *)dp;   dp += wf_b;
    float   *d_whf = (float *)dp;   dp += wf_b;
    float   *d_wb  = (float *)dp;   dp += norm_b;
    float   *d_wh  = (float *)dp;   dp += norm_b;
    uint8_t *d_act = (uint8_t *)dp; dp += act_b;
    int32_t *d_gap = (int32_t *)dp;

    static cudaEvent_t s_ev_sca_nv = NULL, s_ev_sca_go = NULL;
    if (!s_ev_sca_nv) cudaEventCreateWithFlags(&s_ev_sca_nv, cudaEventDisableTiming);
    if (!s_ev_sca_go) cudaEventCreateWithFlags(&s_ev_sca_go, cudaEventDisableTiming);

    const int64_t min_valid = vn_x_min_valid_samples(spec, g->n_seg_samp);
    cudaEventRecord(s_ev_sca_go, stream);
    cudaStreamWaitEvent(xfer, s_ev_sca_go, 0);
    cudaMemcpyAsync(d_xfer_pkg, stg, xfer_h2d_b, cudaMemcpyHostToDevice, xfer);
    /* d_gap follows d_act (padded to act_b); both come back in one D2H below, so clear the pad bytes too (one memset). */
    cudaMemsetAsync(d_act, 0, act_b + sizeof(int32_t), xfer);
    k_sc_a_norms_check<<<(unsigned)n_sd, 256, 0, xfer>>>(
        (const uint64_t *)d_valid, n_words, d_j0, d_j1, d_wbf, d_whf,
        n_seg, n_det, n_col, min_valid, d_wb, d_wh, d_act, d_gap);
    cudaEventRecord(s_ev_sca_nv, xfer);
    cudaMemcpyAsync(h_act, d_act, act_b + sizeof(int32_t), cudaMemcpyDeviceToHost, xfer);

    const double invNf = 1.0 / (double)Nf;
    for (int32_t s0 = 0; s0 < n_seg; s0 += max_bseg) {
        int32_t bseg = (s0 + max_bseg <= n_seg) ? max_bseg : (n_seg - s0);
        int32_t n_tasks = bseg * n_det;

        vn_pow_task_t *h_tasks = (vn_pow_task_t *)h_batch;
        int32_t *h_ti = (int32_t *)(h_batch + tsk_b);
        int64_t *h_kl = (int64_t *)(h_batch + tsk_b + ti_b);
        int32_t *h_id = (int32_t *)(h_batch + tsk_b + ti_b + kl_b);

        for (int32_t bi = 0; bi < bseg; bi++) {
            int32_t s = s0 + bi;
            int64_t carry = (g->u_fft[s] >= 0.5) ? 1 : 0;
            int64_t k_fft_0 = (out->k0[s] - carry) / 2;
            int64_t kl = k_fft_0 - (int64_t)g->pad_bins / 2 - (int64_t)pad_odd;
            if (fast_wrap) { kl %= Nf; if (kl < 0) kl += Nf; }
            h_kl[bi] = kl;
            h_id[bi] = s;
            for (int32_t d = 0; d < n_det; d++) {
                int32_t ti = bi * n_det + d;
                h_ti[ti] = ti;
                h_tasks[ti].seg = s;
                h_tasks[ti].det = d;
                h_tasks[ti].j0 = g->j0[s];
                h_tasks[ti].len = g->j1[s] - g->j0[s];
                h_tasks[ti].u_fft = g->u_fft[s];
                h_tasks[ti].step_f = (float)(-g->u_fft[s] * invNf);
                h_tasks[ti]._pad = 0;
            }
        }

        cudaMemcpyAsync(d_batch_pkg, h_batch, tsk_b + ti_b + kl_b + id_b, cudaMemcpyHostToDevice, stream);
        const vn_pow_task_t *d_tasks = (const vn_pow_task_t *)d_batch_pkg;
        const int32_t *d_ti = (const int32_t *)((const char *)d_batch_pkg + tsk_b);
        const int64_t *d_kl = (const int64_t *)((const char *)d_batch_pkg + tsk_b + ti_b);
        const int32_t *d_id = (const int32_t *)((const char *)d_batch_pkg + tsk_b + ti_b + kl_b);

        dim3 g1((unsigned)((Nf + 255) / 256), (unsigned)n_tasks);
        k_pow_prep_fft<<<g1, 256, 0, stream>>>(
            (const float *)d_re, (const float *)d_im, bs->stride, bs->n_chan,
            d_tasks, n_tasks, Nf, (cufftComplex *)d_fft);

        cufftHandle plan;
        if ((st = vn_gpu_cufft_plan_get(Nf, n_tasks, CUFFT_FORWARD, &plan)) != VN_OK) break;
        cufftResult cr_ex = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
        if (cr_ex != CUFFT_SUCCESS) {
            st = vn_gpu_report_cufft_err("gpu_spectra_pow/cufftExecC2C", (int)cr_ex);
            break;
        }

        if (s0 == 0) cudaStreamWaitEvent(stream, s_ev_sca_nv, 0);
        dim3 g2((unsigned)((s_pairs + 255) / 256), (unsigned)(bseg * n_col));
        if (use_fp16) {
            k_sc_a_extract<__half><<<g2, 256, 0, stream>>>(
                (const cufftComplex *)d_fft, d_ti, d_kl, d_id,
                d_gt, d_ht, d_Rc, tap_stride2, d_wb, d_wh,
                bseg, n_det, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap, fp16_centre, (__half *)d_out);
        } else {
            k_sc_a_extract<float><<<g2, 256, 0, stream>>>(
                (const cufftComplex *)d_fft, d_ti, d_kl, d_id,
                d_gt, d_ht, d_Rc, tap_stride2, d_wb, d_wh,
                bseg, n_det, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap, 0.0f, (float *)d_out);
        }
        if (s0 + max_bseg < n_seg) cudaStreamSynchronize(stream);
    }

    {
        cudaError_t ce = cudaStreamSynchronize(xfer);
        if (ce != cudaSuccess && st == VN_OK) st = vn_gpu_report_cuda_err("gpu_spectra_pow/xfer_sync", (int)ce, VN_EINTERNAL);
    }

    /* Rare gapped fallback: recompute exact gap-aware (wb, wh) & re-extract! */
    if (st == VN_OK && *h_gap_p != 0) {
        size_t norm_db = (norm_n * sizeof(double) + 15u) & ~15u;
        size_t dv_b = ((size_t)n_sd * sizeof(int32_t) + 15u) & ~15u;
        void *d_gap_acc = NULL;
        if ((st = vn_gpu_scratch_get(5, 2u * norm_db + dv_b + 64u, &d_gap_acc)) == VN_OK) {
            double  *d_eb_acc = (double *)d_gap_acc;
            double  *d_eh_acc = (double *)((char *)d_gap_acc + norm_db);
            int32_t *d_dv     = (int32_t *)((char *)d_gap_acc + 2u * norm_db);
            cudaMemsetAsync(d_eb_acc, 0, 2u * norm_db + dv_b, stream);
            dim3 g_na((unsigned)(n_seg * n_det * n_col), (unsigned)VN_POW_RED_CHUNKS);
            k_sc_a_norms_part<<<g_na, 256, 0, stream>>>(
                (const uint64_t *)d_valid, n_words, d_j0, d_j1, d_gt, d_ht, d_Rc, tap_stride2,
                n_seg, n_det, n_col, Nf, d_eb_acc, d_eh_acc, d_dv);
            k_sc_a_norms_fin<<<(unsigned)((norm_n + 255) / 256), 256, 0, stream>>>(
                d_eb_acc, d_eh_acc, d_act, n_col, norm_n, d_wb, d_wh);
            if (max_bseg >= n_seg) {
                /* d_fft still holds all segments! Just re-run k_sc_a_extract! */
                const int32_t *d_ti = (const int32_t *)((const char *)d_batch_pkg + tsk_b);
                const int64_t *d_kl = (const int64_t *)((const char *)d_batch_pkg + tsk_b + ti_b);
                const int32_t *d_id = (const int32_t *)((const char *)d_batch_pkg + tsk_b + ti_b + kl_b);
                dim3 g2((unsigned)((s_pairs + 255) / 256), (unsigned)(n_seg * n_col));
                if (use_fp16) {
                    k_sc_a_extract<__half><<<g2, 256, 0, stream>>>(
                        (const cufftComplex *)d_fft, d_ti, d_kl, d_id,
                        d_gt, d_ht, d_Rc, tap_stride2, d_wb, d_wh,
                        n_seg, n_det, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap, fp16_centre, (__half *)d_out);
                } else {
                    k_sc_a_extract<float><<<g2, 256, 0, stream>>>(
                        (const cufftComplex *)d_fft, d_ti, d_kl, d_id,
                        d_gt, d_ht, d_Rc, tap_stride2, d_wb, d_wh,
                        n_seg, n_det, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap, 0.0f, (float *)d_out);
                }
            } else {
                for (int32_t s0 = 0; s0 < n_seg; s0 += max_bseg) {
                    int32_t bseg = (s0 + max_bseg <= n_seg) ? max_bseg : (n_seg - s0);
                    int32_t n_tasks = bseg * n_det;
                    vn_pow_task_t *h_tasks = (vn_pow_task_t *)h_batch;
                    int32_t *h_ti = (int32_t *)(h_batch + tsk_b);
                    int64_t *h_kl = (int64_t *)(h_batch + tsk_b + ti_b);
                    int32_t *h_id = (int32_t *)(h_batch + tsk_b + ti_b + kl_b);
                    for (int32_t bi = 0; bi < bseg; bi++) {
                        int32_t s = s0 + bi;
                        int64_t carry = (g->u_fft[s] >= 0.5) ? 1 : 0;
                        int64_t kl = (out->k0[s] - carry) / 2 - (int64_t)g->pad_bins / 2 - (int64_t)pad_odd;
                        if (fast_wrap) { kl %= Nf; if (kl < 0) kl += Nf; }
                        h_kl[bi] = kl; h_id[bi] = s;
                        for (int32_t d = 0; d < n_det; d++) {
                            int32_t ti = bi * n_det + d;
                            h_ti[ti] = ti;
                            h_tasks[ti].seg = s; h_tasks[ti].det = d;
                            h_tasks[ti].j0 = g->j0[s]; h_tasks[ti].len = g->j1[s] - g->j0[s];
                            h_tasks[ti].u_fft = g->u_fft[s]; h_tasks[ti].step_f = (float)(-g->u_fft[s] * invNf);
                            h_tasks[ti]._pad = 0;
                        }
                    }
                    cudaMemcpyAsync(d_batch_pkg, h_batch, tsk_b + ti_b + kl_b + id_b, cudaMemcpyHostToDevice, stream);
                    dim3 g1((unsigned)((Nf + 255) / 256), (unsigned)n_tasks);
                    k_pow_prep_fft<<<g1, 256, 0, stream>>>(
                        (const float *)d_re, (const float *)d_im, bs->stride, bs->n_chan,
                        (const vn_pow_task_t *)d_batch_pkg, n_tasks, Nf, (cufftComplex *)d_fft);
                    cufftHandle plan;
                    if ((st = vn_gpu_cufft_plan_get(Nf, n_tasks, CUFFT_FORWARD, &plan)) != VN_OK) break;
                    cufftResult cr_ex = cufftExecC2C(plan, (cufftComplex *)d_fft, (cufftComplex *)d_fft, CUFFT_FORWARD);
                    if (cr_ex != CUFFT_SUCCESS) {
                        st = vn_gpu_report_cufft_err("gpu_spectra_pow/sc_a_cufftExecC2C", (int)cr_ex);
                        break;
                    }
                    dim3 g2((unsigned)((s_pairs + 255) / 256), (unsigned)(bseg * n_col));
                    if (use_fp16) {
                        k_sc_a_extract<__half><<<g2, 256, 0, stream>>>(
                            (const cufftComplex *)d_fft,
                            (const int32_t *)((const char *)d_batch_pkg + tsk_b),
                            (const int64_t *)((const char *)d_batch_pkg + tsk_b + ti_b),
                            (const int32_t *)((const char *)d_batch_pkg + tsk_b + ti_b + kl_b),
                            d_gt, d_ht, d_Rc, tap_stride2, d_wb, d_wh,
                            bseg, n_det, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap, fp16_centre, (__half *)d_out);
                    } else {
                        k_sc_a_extract<float><<<g2, 256, 0, stream>>>(
                            (const cufftComplex *)d_fft,
                            (const int32_t *)((const char *)d_batch_pkg + tsk_b),
                            (const int64_t *)((const char *)d_batch_pkg + tsk_b + ti_b),
                            (const int32_t *)((const char *)d_batch_pkg + tsk_b + ti_b + kl_b),
                            d_gt, d_ht, d_Rc, tap_stride2, d_wb, d_wh,
                            bseg, n_det, n_col, Nf, row_len, g->stride, pad_odd, fast_wrap, 0.0f, (float *)d_out);
                    }
                    if (s0 + max_bseg < n_seg) cudaStreamSynchronize(stream);
                }
            }
        }
    }

    if (st == VN_OK) {
        cudaError_t ce = cudaGetLastError();
        if (ce != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_spectra_pow/kernel", (int)ce, VN_EINTERNAL);
    }
    if (st == VN_OK) st = pow_finish_out(out, d_out, out_elems, use_fp16, fp16_centre, stream);
    else cudaStreamSynchronize(stream);
    uint64_t total_ffts = 0, total_taps = 0;
    if (st == VN_OK) {
        for (int32_t s = 0; s < n_seg; s++) {
            int32_t act_d = 0;
            for (int32_t d = 0; d < n_det; d++) {
                if (h_act[s * n_det + d]) { act_d++; total_ffts++; }
            }
            out->seg_active[s] = (act_d > 0) ? (uint8_t)1 : (uint8_t)0;
            if (act_d > 0) total_taps += (uint64_t)act_d * (uint64_t)n_pairs * taps_per_pair_sum;
        }
    }
    if (own_stg) free(stg);
    if (h_Rc != h_Rc_stk) free(h_Rc);
    if (st == VN_OK && total_ffts > 0) st = vn_count_fft(cnt, Nf, total_ffts);
    if (st == VN_OK) vn_count(cnt, VN_U_SC_TAP, total_taps);
    return st;
}
