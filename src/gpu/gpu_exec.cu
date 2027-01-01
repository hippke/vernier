/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_exec.cu -- Whole-tile and multi-tile GPU executor.
 *
 * Architecture:
 *  - Separate executor module invoked when every stage of a plan has a CUDA implementation;
 *    zero modifications to G1's scaffold files (uses local shim for 2-stream pinned staging,
 *    persistent timing/WLS caches, and CUDA-event transfer telemetry).
 *  - Whole-tile device residency: band series uploaded/generated once per tile, then
 *    spectra -> combine -> select -> children stay on device across stages (no host round-trips
 *    except compact survivors), with immediate VRAM eviction of stage-local spectra after
 *    last_stage and of bandseries after its last consumer.
 *  - 2-stream double-buffered pipelining: overlaps tile (t+1)'s pinned SFT/bandseries H2D DMA
 *    on stream_xfer with tile t's WLS + spectra + combine + select compute on stream_compute.
 *  - Multi-tile batching for small tiles: packs B in [2..8] small tiles into a single coalesced
 *    pinned DMA wave and executes prep -> spectra -> combine back-to-back across the wave with
 *    zero inter-tile teardown/reallocation.
 *  - Dynamic VRAM budget compliance + tile sizing estimator (`vn_gpu_plan_tile_vram_est`).
 *  - Device-independent stage orchestration lives ONCE in src/exec/exec.c (`vn_x_run_tile_stages`);
 *    this file supplies GPU prep/pipelining and `vn_x_dev_ops` callbacks.
 */
#include <cuda_runtime.h>
#include <cufft.h>

#include <float.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "gpu_exec.h"
#include "gpu_internal.h"
#include "gpu_cufft_cache.h"
#include "../prep/mask_fill.h"

extern "C" {
#include "../exec/exec_internal.h"
#include "../prep/prep_internal.h"
#include "../bank/bank_internal.h"
}

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define G2B_PAD          40
#define G2B_BLK          64
#define G2B_SINC_REF_H   32
#define G2B_LP_ATTEN_DB  90.0
#define G2B_FMAX12       0.25
#define G2B_FMAX16       0.30
#define G2B_SUPPORT_BINS 8
#define G2B_MAX_PIN_SLOT (128ULL << 20) /* 128 MiB per pinned slot on <= 12 GiB cards (<= 16 GB RLIMIT_AS) */
#define G2B_MAX_BATCH    8
#define G2B_MAX_PBATCH   (1 << 20)

static inline size_t g2b_max_pin_slot(void) {
    size_t b = vn_gpu_vram_budget();
    if (b >= (12ULL << 30)) return 512ULL << 20;
    return G2B_MAX_PIN_SLOT;
}
static inline size_t g2b_max_ext_bytes(void) {
    return (vn_gpu_vram_budget() >= (12ULL << 30)) ? (2ULL << 30) : (384ULL << 20);
}
static inline size_t g2b_max_fft_slab(void) {
    return (vn_gpu_vram_budget() >= (12ULL << 30)) ? (512ULL << 20) : (192ULL << 20);
}

static inline double g2b_now_ns(void) { return vn_x_now_ns(); }

static double g2b_cpu_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static int64_t g2b_nice_size(int64_t x) {
    static const int r[4] = {1, 3, 5, 9};
    int64_t best = INT64_MAX;
    for (int i = 0; i < 4; i++) {
        int64_t n = r[i];
        while (n < x) n *= 2;
        if (n < best) best = n;
    }
    return best;
}

/* =================================================================================================================
 * 1. Self-contained Pipelined WLS Kernels & GPU Out-of-Box Helper
 * ================================================================================================================= */
typedef struct {
    const double *delay;
    const double *ddelay;
    int64_t n;
    double t0_gps;
    double dt;
} g2b_timing_t;

typedef struct {
    int32_t det;
    double f_lo, f_hi;
    double t_lo, t_hi;
} g2b_mask_t;

__device__ __forceinline__ double g2b_frac_prod(double a, double b) {
    double p = a * b;
    double e = fma(a, b, -p);
    double f = p - floor(p);
    return f + e;
}

__device__ __forceinline__ double g2b_track_phase(double fc, double fd, double fdd, double t) {
    double c = g2b_frac_prod(fc, t) + g2b_frac_prod(0.5 * fd * t, t) + g2b_frac_prod(fdd * t * t / 6.0, t);
    return c - floor(c);
}

__device__ __forceinline__ double g2b_timing_delay(const g2b_timing_t &tt, double t) {
    const double h = tt.dt;
    const double x = (t - tt.t0_gps) / h;
    int64_t i = (int64_t)floor(x);
    if (i < 0) i = 0;
    if (i > tt.n - 2) i = tt.n - 2;
    const double u = x - (double)i, u2 = u * u, u3 = u2 * u;
    const double d0 = tt.delay[i], d1 = tt.delay[i + 1];
    const double m0 = tt.ddelay[i] * h, m1 = tt.ddelay[i + 1] * h;
    return (2.0 * u3 - 3.0 * u2 + 1.0) * d0 + (u3 - 2.0 * u2 + u) * m0 +
           (-2.0 * u3 + 3.0 * u2) * d1 + (u3 - u2) * m1;
}

__device__ __forceinline__ double g2b_timing_det_time(const g2b_timing_t &tt, double tau) {
    double d = g2b_timing_delay(tt, tau);
    double t = tau - d;
    #pragma unroll
    for (int it = 0; it < 4; it++) {
        d = g2b_timing_delay(tt, t);
        t = tau - d;
    }
    return t;
}

__device__ __forceinline__ int32_t g2b_sft_upper(const double *__restrict__ ts, int64_t n_sft,
                                                 double t_det) {
    int64_t a = 0, b = n_sft;
    while (a < b) {
        int64_t m = (a + b) >> 1;
        if (ts[m] <= t_det) a = m + 1;
        else b = m;
    }
    return (int32_t)a;
}

__device__ __forceinline__ int32_t g2b_sft_index(const double *__restrict__ ts, int64_t n_sft, double T,
                                                 double t_det) {
    int64_t i = (int64_t)g2b_sft_upper(ts, n_sft, t_det) - 1;
    if (i < 0 || t_det >= ts[i] + T) return -1;
    return (int32_t)i;
}

__device__ __forceinline__ float2 g2b_wls_interp_n0u(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                                     int32_t al, int64_t n0, float u, int32_t ntap,
                                                     const float *__restrict__ wls) {
    if (n0 < -G2B_PAD + G2B_SINC_REF_H || n0 > n_fft + G2B_PAD - G2B_SINC_REF_H - 1) {
        return make_float2(0.0f, 0.0f);
    }
    const int W = ntap >> 1;
    float qf = u * (float)VN_WLS_QT;
    int q = (int)qf;
    if (q < 0) q = 0;
    if (q >= VN_WLS_QT) q = VN_WLS_QT - 1;
    float nu = qf - (float)q;
    float om = 1.0f - nu;
    const float *k0 = wls + (size_t)q * VN_WLS_MAXTAP;
    const float *k1 = k0 + VN_WLS_MAXTAP;
    const float2 *src = ext + (size_t)al * (size_t)n_ext + (size_t)(G2B_PAD + n0 - W + 1);

    float sr = 0.0f, si = 0.0f;
    if (ntap == 12) {
        #pragma unroll
        for (int m = 0; m < 12; m++) {
            float km = fmaf(nu, k1[m], om * k0[m]);
            float2 v = __ldg(src + m);
            sr = fmaf(v.x, km, sr);
            si = fmaf(v.y, km, si);
        }
    } else {
        #pragma unroll
        for (int m = 0; m < 16; m++) {
            float km = fmaf(nu, k1[m], om * k0[m]);
            float2 v = __ldg(src + m);
            sr = fmaf(v.x, km, sr);
            si = fmaf(v.y, km, si);
        }
    }
    return make_float2(sr, si);
}

__device__ __forceinline__ float2 g2b_wls_interp(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                                 int32_t al, double x, int32_t ntap,
                                                 const float *__restrict__ wls) {
    double fl = floor(x);
    return g2b_wls_interp_n0u(ext, n_fft, n_ext, al, (int64_t)fl, (float)(x - fl), ntap, wls);
}

__global__ void k_g2b_sft_ingress(const float2 *__restrict__ raw, int32_t n_read,
                                  const int32_t *__restrict__ rlo, const int64_t *__restrict__ k_c,
                                  const float *__restrict__ scale_f, const double *__restrict__ t_start,
                                  const g2b_mask_t *__restrict__ masks, int32_t n_masks, int32_t det_X,
                                  int32_t n_sft, int32_t n_half, int64_t n_fft, int64_t n_ext, double T,
                                  cufftComplex *__restrict__ ext_buf, int32_t fill, uint64_t fill_seed) {
    int32_t al = (int32_t)blockIdx.y;
    int64_t idx = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (al >= n_sft || idx >= n_fft) return;

    int64_t dk = (idx <= (int64_t)n_half) ? idx : (idx - n_fft);
    cufftComplex out_v = make_float2(0.0f, 0.0f);
    if (dk >= -(int64_t)n_half && dk <= (int64_t)n_half) {
        int masked = 0;
        if (n_masks > 0) {
            int64_t k = k_c[al] + dk;
            double fk = (double)k / T;
            double ts = t_start[al];
            for (int32_t m = 0; m < n_masks; m++) {
                const g2b_mask_t lm = masks[m];
                if (lm.det != det_X || fk < lm.f_lo || fk > lm.f_hi) continue;
                if (lm.t_lo == 0.0 && lm.t_hi == 0.0) { masked = 1; break; }
                if (ts < lm.t_hi && ts + T > lm.t_lo) { masked = 1; break; }
            }
        }
        if (!masked) {
            int64_t j = dk + (int64_t)n_half - (int64_t)rlo[al];
            float2 bin = __ldg(raw + (size_t)al * (size_t)n_read + (size_t)j);
            float sc = scale_f[al];
            out_v.x = bin.x * sc;
            out_v.y = bin.y * sc;
        } else if (fill) { /* prep.mask_fill = "noise" (same values as the CPU prep, mask_fill.h) */
            vn_mf_value(fill_seed, det_X, t_start[al], k_c[al] + dk, 1.0 / sqrt((double)n_fft), &out_v.x, &out_v.y);
        }
    }
    ext_buf[(size_t)al * (size_t)n_ext + (size_t)(G2B_PAD + idx)] = out_v;
}

__global__ void k_g2b_extend_halos(const double *__restrict__ t_start, const int64_t *__restrict__ k_c,
                                   int32_t n_sft, int64_t n_fft, int64_t n_ext, double T,
                                   float2 *__restrict__ ext) {
    int32_t al = (int32_t)blockIdx.x;
    int32_t h = (int32_t)threadIdx.x;
    if (al >= n_sft || h >= 2 * G2B_PAD) return;

    int side = (h < G2B_PAD) ? 0 : 1;
    int64_t idx = (side == 0) ? (int64_t)h : (G2B_PAD + n_fft + (int64_t)(h - G2B_PAD));
    float2 v = make_float2(0.0f, 0.0f);
    int32_t be = (side == 0) ? (al - 1) : (al + 1);
    if (be >= 0 && be < n_sft && fabs(fabs(t_start[be] - t_start[al]) - T) < 1.0e-6) {
        int64_t m = idx - G2B_PAD;
        int64_t mb = (side == 0) ? (m + n_fft) : (m - n_fft);
        int64_t dk_m = ((k_c[be] - k_c[al]) * m) % n_fft;
        float cr, ci;
        sincospif(2.0f * (float)((double)dk_m / (double)n_fft), &ci, &cr);
        float2 yb = ext[(size_t)be * (size_t)n_ext + (size_t)(G2B_PAD + mb)];
        v.x = fmaf(yb.x, cr, -yb.y * ci);
        v.y = fmaf(yb.x, ci,  yb.y * cr);
    }
    ext[(size_t)al * (size_t)n_ext + (size_t)idx] = v;
}

__global__ void k_g2b_wls_fused_d1(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                   const double *__restrict__ t_start, const int64_t *__restrict__ k_c,
                                   const float *__restrict__ aw, const float *__restrict__ bw,
                                   int32_t n_sft, double T, double fsd,
                                   g2b_timing_t tt, const float *__restrict__ wls, int32_t ntap,
                                   double t0, double dt, double tref, double fc, double fd, double fdd,
                                   float gain, int64_t n_samp, int64_t stride,
                                   int32_t merged, int32_t det_X,
                                   float *__restrict__ xr, float *__restrict__ xi,
                                   float *__restrict__ wrow, uint64_t *__restrict__ vb) {
    const int tid = (int)threadIdx.x;
    const int sub = tid >> 6;
    const int lane64 = tid & 63;
    const int64_t w0 = (int64_t)blockIdx.x * 4;
    const int64_t j_base = w0 * G2B_BLK;
    const int64_t j = j_base + tid;

    __shared__ double sh_tq[9], sh_te[9];
    __shared__ int32_t sh_fast[4], sh_a0[4];
    __shared__ int64_t sh_n0_blk[4];
    __shared__ float sh_dx0[4], sh_c1x[4], sh_c2x[4];
    __shared__ float sh_th0[4], sh_c1p[4], sh_c2p[4];
    __shared__ uint32_t sh_mask[8];

    if (tid < 9) {
        double tqk = t0 + (double)(j_base + (int64_t)tid * 32) * dt;
        sh_tq[tid] = tqk;
        sh_te[tid] = g2b_timing_det_time(tt, tqk);
    }
    __syncthreads();

    if (tid < 4) {
        int64_t j0s = j_base + (int64_t)tid * G2B_BLK;
        int64_t j1s = (j0s + G2B_BLK < n_samp) ? (j0s + G2B_BLK) : n_samp;
        int64_t nb = (j1s > j0s) ? (j1s - j0s) : 0;
        double te0 = sh_te[2 * tid + 0];
        double te1 = sh_te[2 * tid + 1];
        double te2 = sh_te[2 * tid + 2];
        int32_t u0 = (nb > 0) ? g2b_sft_upper(t_start, n_sft, te0) : 0;
        int32_t a0 = (nb > 0 && u0 > 0 && te0 < t_start[u0 - 1] + T) ? (u0 - 1) : -1;
        double tend_det = te0 + (te2 - te0) * (double)(nb - 1) / (double)G2B_BLK;
        int32_t fast = 0;
        if (a0 >= 0 && nb == G2B_BLK && te2 < t_start[a0] + T &&
            g2b_sft_index(t_start, n_sft, T, tend_det) == a0) {
            fast = 1;
        } else if (nb > 0 && a0 < 0 && te0 <= te1 && te1 <= te2 &&
                   (u0 >= n_sft || te2 + 1.0e-3 < t_start[u0]) &&
                   (u0 <= 0 || te0 - 1.0e-3 >= t_start[u0 - 1] + T)) {
            fast = 2; /* entire 64-sample sub-block lies strictly inside an SFT gap */
        }
        sh_fast[tid] = fast;
        sh_a0[tid] = a0;
        if (fast == 1) {
            const double tsa = t_start[a0];
            const double fa = (double)k_c[a0] / T;
            double th[3];
            #pragma unroll
            for (int k = 0; k < 3; k++) {
                double v = g2b_frac_prod(fa, sh_te[2 * tid + k] - tsa) -
                           g2b_track_phase(fc, fd, fdd, sh_tq[2 * tid + k] - tref);
                th[k] = v - floor(v);
            }
            th[1] -= nearbyint(th[1] - th[0]);
            th[2] -= nearbyint(th[2] - th[1]);
            const double h2 = 0.5 * (double)G2B_BLK;
            const double c2t = (te2 - 2.0 * te1 + te0) / (2.0 * h2 * h2);
            const double c1t = (te1 - te0) / h2 - c2t * h2;
            const double c2p = (th[2] - 2.0 * th[1] + th[0]) / (2.0 * h2 * h2);
            const double c1p = (th[1] - th[0]) / h2 - c2p * h2;

            double x0 = (te0 - tsa) * fsd;
            int64_t n0_blk = (int64_t)floor(x0);
            sh_n0_blk[tid] = n0_blk;
            sh_dx0[tid] = (float)(x0 - (double)n0_blk);
            sh_c1x[tid] = (float)(c1t * fsd);
            sh_c2x[tid] = (float)(c2t * fsd);
            sh_th0[tid] = (float)th[0];
            sh_c1p[tid] = (float)(c1p - nearbyint(c1p));
            sh_c2p[tid] = (float)(c2p - nearbyint(c2p));
        }
    }
    __syncthreads();

    int32_t al = -1;
    float sr = 0.0f, si = 0.0f;
    float a = 0.0f, b = 0.0f;

    if (j < n_samp) {
        const int32_t fmode = sh_fast[sub];
        if (fmode == 1) {
            al = sh_a0[sub];
            float jf = (float)lane64;
            float dx = fmaf(fmaf(sh_c2x[sub], jf, sh_c1x[sub]), jf, sh_dx0[sub]);
            float dfl = floorf(dx);
            int64_t n0 = sh_n0_blk[sub] + (int64_t)(int32_t)dfl;
            float u = dx - dfl;
            float2 v = g2b_wls_interp_n0u(ext, n_fft, n_ext, al, n0, u, ntap, wls);
            float th = fmaf(fmaf(sh_c2p[sub], jf, sh_c1p[sub]), jf, sh_th0[sub]);
            float pr, pi_;
            sincospif(2.0f * th, &pi_, &pr);
            sr = gain * fmaf(v.x, pr, -v.y * pi_);
            si = gain * fmaf(v.x, pi_,  v.y * pr);
        } else if (fmode == 0) {
            double tau = t0 + (double)j * dt;
            double tdet = g2b_timing_det_time(tt, tau);
            al = g2b_sft_index(t_start, n_sft, T, tdet);
            if (al >= 0) {
                double tsa = t_start[al];
                double x = (tdet - tsa) * fsd;
                float2 v = g2b_wls_interp(ext, n_fft, n_ext, al, x, ntap, wls);
                double ph = g2b_frac_prod((double)k_c[al] / T, tdet - tsa) - g2b_track_phase(fc, fd, fdd, tau - tref);
                ph -= floor(ph);
                float pr, pi_;
                sincospif(2.0f * (float)ph, &pi_, &pr);
                sr = gain * fmaf(v.x, pr, -v.y * pi_);
                si = gain * fmaf(v.x, pi_,  v.y * pr);
            }
        }
        if (al >= 0) {
            a = aw[al];
            b = bw[al];
        }
        if (!merged) {
            xr[j] = sr;
            xi[j] = si;
            wrow[j] = a;
            wrow[stride + j] = b;
        } else if (det_X == 0) {
            xr[j] = a * sr;
            xi[j] = a * si;
            xr[stride + j] = b * sr;
            xi[stride + j] = b * si;
            wrow[j] = a * a;
            wrow[stride + j] = b * b;
            wrow[2 * stride + j] = a * b;
        } else if (al >= 0) {
            xr[j] += a * sr;
            xi[j] += a * si;
            xr[stride + j] += b * sr;
            xi[stride + j] += b * si;
            wrow[j] += a * a;
            wrow[stride + j] += b * b;
            wrow[2 * stride + j] += a * b;
        }
    } else if (j < stride && (!merged || det_X == 0)) {
        xr[j] = 0.0f;
        xi[j] = 0.0f;
        wrow[j] = 0.0f;
        wrow[stride + j] = 0.0f;
        if (merged) {
            xr[stride + j] = 0.0f;
            xi[stride + j] = 0.0f;
            wrow[2 * stride + j] = 0.0f;
        }
    }

    unsigned wm = __ballot_sync(0xFFFFFFFFu, (j < n_samp && al >= 0));
    if ((tid & 31) == 0) sh_mask[tid >> 5] = wm;
    __syncthreads();
    if (tid < 4) {
        int64_t wt = w0 + tid;
        int64_t n_words = (n_samp + 63) >> 6;
        if (wt < n_words) {
            uint64_t word = ((uint64_t)sh_mask[2 * tid + 1] << 32) | (uint64_t)sh_mask[2 * tid + 0];
            if (!merged || det_X == 0) vb[wt] = word;
            else vb[wt] |= word;
        }
    }
}

/* SFT-chunked variant of k_g2b_wls_fused_d1: processes output samples j in [j_lo, j_hi) whose SFT index
 * falls in [s0, s1), reading local chunk d_ext indexed by (al_glob - halo_s0) and accumulating into
 * pre-zeroed output buffers (100% bit-identical to full k_g2b_wls_fused_d1 with <= 96 MiB d_ext!). */
__global__ void k_g2b_wls_fused_d1_chunk(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                         const double *__restrict__ t_start_glob, int32_t n_sft_glob,
                                         int32_t s0, int32_t s1, int32_t halo_s0,
                                         const int64_t *__restrict__ k_c_loc,
                                         const float *__restrict__ aw_loc, const float *__restrict__ bw_loc,
                                         double T, double fsd,
                                         g2b_timing_t tt, const float *__restrict__ wls, int32_t ntap,
                                         double t0, double dt, double tref, double fc, double fd, double fdd,
                                         float gain, int64_t j_lo, int64_t j_hi, int64_t n_samp, int64_t stride,
                                         int32_t merged, int32_t det_X,
                                         float *__restrict__ xr, float *__restrict__ xi,
                                         float *__restrict__ wrow, uint64_t *__restrict__ vb) {
    const int tid = (int)threadIdx.x;
    const int sub = tid >> 6;
    const int lane64 = tid & 63;
    const int64_t w0 = (j_lo >> 6) + (int64_t)blockIdx.x * 4;
    const int64_t j_base = w0 * G2B_BLK;
    const int64_t j = j_base + tid;
    if (j_base >= j_hi) return;

    __shared__ double sh_tq[9], sh_te[9];
    __shared__ int32_t sh_fast[4], sh_a0[4];
    __shared__ int64_t sh_n0_blk[4];
    __shared__ float sh_dx0[4], sh_c1x[4], sh_c2x[4];
    __shared__ float sh_th0[4], sh_c1p[4], sh_c2p[4];
    __shared__ uint32_t sh_mask[8];

    if (tid < 9) {
        double tqk = t0 + (double)(j_base + (int64_t)tid * 32) * dt;
        sh_tq[tid] = tqk;
        sh_te[tid] = g2b_timing_det_time(tt, tqk);
    }
    __syncthreads();

    if (tid < 4) {
        int64_t j0s = j_base + (int64_t)tid * G2B_BLK;
        int64_t j1s = (j0s + G2B_BLK < n_samp) ? (j0s + G2B_BLK) : n_samp;
        int64_t nb = (j1s > j0s) ? (j1s - j0s) : 0;
        double te0 = sh_te[2 * tid + 0];
        double te1 = sh_te[2 * tid + 1];
        double te2 = sh_te[2 * tid + 2];
        int32_t u0 = (nb > 0) ? g2b_sft_upper(t_start_glob, n_sft_glob, te0) : 0;
        int32_t a0 = (nb > 0 && u0 > 0 && te0 < t_start_glob[u0 - 1] + T) ? (u0 - 1) : -1;
        double tend_det = te0 + (te2 - te0) * (double)(nb - 1) / (double)G2B_BLK;
        int32_t fast = 0;
        if (a0 >= s0 && a0 < s1 && nb == G2B_BLK && te2 < t_start_glob[a0] + T &&
            g2b_sft_index(t_start_glob, n_sft_glob, T, tend_det) == a0) {
            fast = 1;
        } else if (nb > 0 && a0 < 0 && te0 <= te1 && te1 <= te2 &&
                   (u0 >= n_sft_glob || te2 + 1.0e-3 < t_start_glob[u0]) &&
                   (u0 <= 0 || te0 - 1.0e-3 >= t_start_glob[u0 - 1] + T)) {
            fast = 2; /* entire 64-sample sub-block lies strictly inside an SFT gap */
        }
        sh_fast[tid] = fast;
        sh_a0[tid] = a0;
        if (fast == 1) {
            const double tsa = t_start_glob[a0];
            const int32_t al_loc = a0 - halo_s0;
            const double fa = (double)k_c_loc[al_loc] / T;
            double th[3];
            #pragma unroll
            for (int k = 0; k < 3; k++) {
                double v = g2b_frac_prod(fa, sh_te[2 * tid + k] - tsa) -
                           g2b_track_phase(fc, fd, fdd, sh_tq[2 * tid + k] - tref);
                th[k] = v - floor(v);
            }
            th[1] -= nearbyint(th[1] - th[0]);
            th[2] -= nearbyint(th[2] - th[1]);
            const double h2 = 0.5 * (double)G2B_BLK;
            const double c2t = (te2 - 2.0 * te1 + te0) / (2.0 * h2 * h2);
            const double c1t = (te1 - te0) / h2 - c2t * h2;
            const double c2p = (th[2] - 2.0 * th[1] + th[0]) / (2.0 * h2 * h2);
            const double c1p = (th[1] - th[0]) / h2 - c2p * h2;

            double x0 = (te0 - tsa) * fsd;
            int64_t n0_blk = (int64_t)floor(x0);
            sh_n0_blk[tid] = n0_blk;
            sh_dx0[tid] = (float)(x0 - (double)n0_blk);
            sh_c1x[tid] = (float)(c1t * fsd);
            sh_c2x[tid] = (float)(c2t * fsd);
            sh_th0[tid] = (float)th[0];
            sh_c1p[tid] = (float)(c1p - nearbyint(c1p));
            sh_c2p[tid] = (float)(c2p - nearbyint(c2p));
        }
    }
    __syncthreads();

    int32_t al_g = -1;
    int owned = 0;
    float sr = 0.0f, si = 0.0f;
    float a = 0.0f, b = 0.0f;

    if (j < n_samp && j < j_hi) {
        const int32_t fmode = sh_fast[sub];
        if (fmode == 1) {
            al_g = sh_a0[sub];
            int32_t al_loc = al_g - halo_s0;
            owned = 1;
            float jf = (float)lane64;
            float dx = fmaf(fmaf(sh_c2x[sub], jf, sh_c1x[sub]), jf, sh_dx0[sub]);
            float dfl = floorf(dx);
            int64_t n0 = sh_n0_blk[sub] + (int64_t)(int32_t)dfl;
            float u = dx - dfl;
            float2 v = g2b_wls_interp_n0u(ext, n_fft, n_ext, al_loc, n0, u, ntap, wls);
            float th = fmaf(fmaf(sh_c2p[sub], jf, sh_c1p[sub]), jf, sh_th0[sub]);
            float pr, pi_;
            sincospif(2.0f * th, &pi_, &pr);
            sr = gain * fmaf(v.x, pr, -v.y * pi_);
            si = gain * fmaf(v.x, pi_,  v.y * pr);
            a = aw_loc[al_loc];
            b = bw_loc[al_loc];
        } else if (fmode == 0) {
            double tau = t0 + (double)j * dt;
            double tdet = g2b_timing_det_time(tt, tau);
            al_g = g2b_sft_index(t_start_glob, n_sft_glob, T, tdet);
            if (al_g >= s0 && al_g < s1) {
                int32_t al_loc = al_g - halo_s0;
                owned = 1;
                double tsa = t_start_glob[al_g];
                double x = (tdet - tsa) * fsd;
                float2 v = g2b_wls_interp(ext, n_fft, n_ext, al_loc, x, ntap, wls);
                double ph = g2b_frac_prod((double)k_c_loc[al_loc] / T, tdet - tsa) -
                            g2b_track_phase(fc, fd, fdd, tau - tref);
                ph -= floor(ph);
                float pr, pi_;
                sincospif(2.0f * (float)ph, &pi_, &pr);
                sr = gain * fmaf(v.x, pr, -v.y * pi_);
                si = gain * fmaf(v.x, pi_,  v.y * pr);
                a = aw_loc[al_loc];
                b = bw_loc[al_loc];
            }
        }
        if (owned) {
            if (!merged) {
                xr[j] = sr;
                xi[j] = si;
                wrow[j] = a;
                wrow[stride + j] = b;
            } else {
                xr[j] += a * sr;
                xi[j] += a * si;
                xr[stride + j] += b * sr;
                xi[stride + j] += b * si;
                wrow[j] += a * a;
                wrow[stride + j] += b * b;
                wrow[2 * stride + j] += a * b;
            }
        }
    }
    (void)det_X;

    unsigned wm = __ballot_sync(0xFFFFFFFFu, (owned != 0));
    if ((tid & 31) == 0) sh_mask[tid >> 5] = wm;
    __syncthreads();
    if (tid < 4) {
        int64_t wt = w0 + tid;
        int64_t n_words = (n_samp + 63) >> 6;
        if (wt < n_words) {
            uint64_t word = ((uint64_t)sh_mask[2 * tid + 1] << 32) | (uint64_t)sh_mask[2 * tid + 0];
            if (word) vb[wt] |= word;
        }
    }
}

/* =================================================================================================================
 * 1b. GPU-Resident Source-Frame SSB Injection (W2)
 * ================================================================================================================= */
__global__ void k_g2b_popcount_valid(const uint64_t *__restrict__ valid, int32_t n_det, int64_t n_words,
                                     unsigned long long *__restrict__ counts) {
    int32_t det = (int32_t)blockIdx.y;
    if (det >= n_det) return;
    int64_t idx = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    int64_t stride = (int64_t)gridDim.x * (int64_t)blockDim.x;
    unsigned long long c = 0ULL;
    const uint64_t *vb = valid + (size_t)det * (size_t)n_words;
    for (int64_t w = idx; w < n_words; w += stride) {
        c += (unsigned long long)__popcll(vb[w]);
    }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) c += __shfl_down_sync(0xFFFFFFFFu, c, off);
    __shared__ unsigned long long sh[8];
    int lane = (int)(threadIdx.x & 31), warp = (int)(threadIdx.x >> 5);
    if (lane == 0) sh[warp] = c;
    __syncthreads();
    if (threadIdx.x == 0) {
        unsigned long long s = 0ULL;
        for (int w = 0; w < 8; w++) s += sh[w];
        if (s) atomicAdd(&counts[det], s);
    }
}

__global__ void k_g2b_inject_bandseries(float *__restrict__ bs_re, float *__restrict__ bs_im,
                                        const float *__restrict__ bs_w, const uint64_t *__restrict__ valid,
                                        int32_t n_det, int32_t merged, int64_t n_samp, int64_t stride,
                                        int64_t n_words, double t0_rel, double dt, double df, double dfd, double dfdd,
                                        double Car, double Cai, double Cbr, double Cbi) {
    int64_t j = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (j >= n_samp) return;
    if (merged && valid && !((valid[j >> 6] >> (j & 63)) & 1ULL)) return;
    double t = t0_rel + (double)j * dt;
    double cyc = g2b_frac_prod(df, t) + g2b_frac_prod(0.5 * dfd * t, t) + g2b_frac_prod(dfdd * t * t / 6.0, t);
    double ph = 2.0 * M_PI * (cyc - floor(cyc));
    double pr, pi_;
    sincos(ph, &pi_, &pr);
    double er_a = Car * pr - Cai * pi_, ei_a = Car * pi_ + Cai * pr;
    double er_b = Cbr * pr - Cbi * pi_, ei_b = Cbr * pi_ + Cbi * pr;
    if (merged) {
        float w0 = bs_w[j], w1 = bs_w[stride + j], w2 = bs_w[2 * stride + j];
        bs_re[j]          += (float)(w0 * er_a + w2 * er_b);
        bs_im[j]          += (float)(w0 * ei_a + w2 * ei_b);
        bs_re[stride + j] += (float)(w2 * er_a + w1 * er_b);
        bs_im[stride + j] += (float)(w2 * ei_a + w1 * ei_b);
    } else {
        for (int32_t X = 0; X < n_det; X++) {
            if (valid && !((valid[(int64_t)X * n_words + (j >> 6)] >> (j & 63)) & 1ULL)) continue;
            float wa = bs_w[(int64_t)(2 * X) * stride + j];
            float wb = bs_w[(int64_t)(2 * X + 1) * stride + j];
            bs_re[(int64_t)X * stride + j] += (float)(wa * er_a + wb * er_b);
            bs_im[(int64_t)X * stride + j] += (float)(wa * ei_a + wb * ei_b);
        }
    }
}

static vn_status g2b_inject_bandseries_gpu(vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                           const vn_x_injection *inj, int32_t n_inj) {
    if (!bs || !inj || n_inj <= 0 || bs->n_samp <= 0 || !(bs->dt > 0.0) || !bs->re || !bs->im || !bs->weight)
        return VN_OK;
    if (vn_x_injection_extended(inj, n_inj)) {   /* test-only fddd / phase-table injections: CPU injector only */
        vn_x_set_error("GPU injector: fddd / phase-table injections are CPU-only (use the CPU backend)");
        return VN_ENOTIMPL;
    }
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    const int64_t n_samp = bs->n_samp, stride = bs->stride, n_words = (n_samp + 63) / 64;
    const size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)stride;
    const size_t w_rows   = bs->merged ? 3u : (size_t)bs->n_det * 2u;
    const size_t w_bytes  = sizeof(float) * w_rows * (size_t)stride;
    const size_t v_bytes  = bs->valid ? (sizeof(uint64_t) * (size_t)bs->n_det * (size_t)n_words) : 0;

    void *d_re = NULL, *d_im = NULL, *d_w = NULL, *d_v = NULL;
    vn_status st = VN_OK;
    if ((st = vn_gpu_res_get_ro(bs->re, re_bytes, &d_re)) != VN_OK ||
        (st = vn_gpu_res_get_ro(bs->im, re_bytes, &d_im)) != VN_OK ||
        (st = vn_gpu_res_get_ro(bs->weight, w_bytes, &d_w)) != VN_OK) {
        return st;
    }
    if (bs->valid && (st = vn_gpu_res_get_ro(bs->valid, v_bytes, &d_v)) != VN_OK) return st;

    unsigned long long h_cnt[VN_MAX_DET] = {0};
    if (!bs->merged && d_v && bs->n_det > 0 && n_words > 0) {
        void *d_cnt = NULL;
        if ((st = vn_gpu_scratch_get(2, VN_MAX_DET * sizeof(unsigned long long), &d_cnt)) != VN_OK) return st;
        cudaMemsetAsync(d_cnt, 0, VN_MAX_DET * sizeof(unsigned long long), stream);
        int32_t nb = (int32_t)((n_words + 1023) / 1024);
        if (nb > 256) nb = 256;
        if (nb < 1) nb = 1;
        dim3 grd((unsigned)nb, (unsigned)bs->n_det);
        k_g2b_popcount_valid<<<grd, 256, 0, stream>>>((const uint64_t *)d_v, bs->n_det, n_words,
                                                      (unsigned long long *)d_cnt);
        cudaError_t ce_pc = cudaMemcpyAsync(h_cnt, d_cnt, (size_t)bs->n_det * sizeof(unsigned long long),
                                            cudaMemcpyDeviceToHost, stream);
        if (ce_pc == cudaSuccess) ce_pc = cudaStreamSynchronize(stream);
        if (ce_pc != cudaSuccess) {
            return vn_gpu_report_cuda_err("gpu_exec/popcount_d2h", (int)ce_pc, VN_EINTERNAL);
        }
    }

    double mean_inv_sn = 0.0, w_tot = 0.0;
    for (int X = 0; X < p->n_det && X < VN_MAX_DET; X++) {
        if (bs->scale[X] > 0.0 && p->T_sft > 0.0) {
            double wt = 1.0;
            if (!bs->merged && bs->valid && X < bs->n_det && h_cnt[X] > 0) wt = (double)h_cnt[X];
            mean_inv_sn += wt * 0.5 * p->T_sft * bs->scale[X] * bs->scale[X];
            w_tot += wt;
        }
    }
    mean_inv_sn = w_tot > 0.0 ? (mean_inv_sn / w_tot) : 1.0;
    const double gamma = sqrt(0.5 * bs->dt * mean_inv_sn);
    const double fd_tr = (p->prep.dechirp == VN_DECHIRP_TILE_CENTRE) ? geom->fd_c : 0.0;
    const double fdd_tr = (p->prep.dechirp == VN_DECHIRP_TILE_CENTRE) ? geom->fdd_c : 0.0;
    const double t0_rel = bs->t0_gps - bs->ref_time_gps, dt = bs->dt;

    unsigned nblk = (unsigned)((n_samp + 255) / 256);
    for (int32_t q = 0; q < n_inj; q++) {
        double h0 = inj[q].h0;
        if (!(h0 > 0.0)) continue;
        double ci = inj[q].cosi;
        double Ap = 0.5 * h0 * (1.0 + ci * ci), Ax = h0 * ci;
        double c2p = cos(2.0 * inj[q].psi), s2p = sin(2.0 * inj[q].psi);
        double cp0 = cos(inj[q].phi0), sp0 = sin(inj[q].phi0);
        double ar0 = Ap * c2p, ai0 = Ax * s2p;
        double br0 = Ap * s2p, bi0 = -Ax * c2p;
        double Car = gamma * (ar0 * cp0 - ai0 * sp0), Cai = gamma * (ar0 * sp0 + ai0 * cp0);
        double Cbr = gamma * (br0 * cp0 - bi0 * sp0), Cbi = gamma * (br0 * sp0 + bi0 * cp0);
        double df = inj[q].f - bs->f_het, dfd = inj[q].fd - fd_tr, dfdd = inj[q].fdd - fdd_tr;
        k_g2b_inject_bandseries<<<nblk, 256, 0, stream>>>(
            (float *)d_re, (float *)d_im, (const float *)d_w, (const uint64_t *)d_v,
            bs->n_det, bs->merged, n_samp, stride, n_words, t0_rel, dt, df, dfd, dfdd, Car, Cai, Cbr, Cbi);
    }
    {
        cudaError_t ce_inj = cudaGetLastError();
        if (ce_inj != cudaSuccess) return vn_gpu_report_cuda_err("gpu_exec/inject_kernel", (int)ce_inj, VN_EINTERNAL);
    }
    /* Re-commit re/im as device-authoritative (host buffer is stale/sentinel). */
    vn_gpu_res_commit_out(bs->re, re_bytes, d_re, 0);
    vn_gpu_res_commit_out(bs->im, re_bytes, d_im, 0);
    return VN_OK;
}

/* =================================================================================================================
 * 2. Persistent Multi-Tile Pipeline Context (Local Shim — Zero Edits to G1's gpu_ctx.cu)
 * ================================================================================================================= */
typedef struct {
    char cached_dsha[VN_SHA256_HEX];
    int32_t cached_n_det;
    int64_t cached_n_masks;
    double cached_t0_0;
    double cached_dl_0;
    int64_t cached_tt_n[VN_MAX_DET];
    double cached_tt_t0[VN_MAX_DET];
    double cached_tt_dt[VN_MAX_DET];
    void *d_static_blob;      /* timing.delay/ddelay + t_start (all dets) + masks */
    size_t static_blob_bytes;
    double *d_ts[VN_MAX_DET];
    double *d_dl[VN_MAX_DET];
    double *d_ddl[VN_MAX_DET];
    g2b_mask_t *d_masks;

    float *d_wls[2];          /* 0: 12-tap, 1: 16-tap */
    size_t wls_bytes;

    /* Host-side per-SFT timing/weight cache keyed by dsha (tile-independent!):
     * Eliminates 15k-31k redundant spline vn__timing_eval + sqrt calls per tile on b1e14/b1e12/delta_1e13! */
    int h_sft_valid;
    double cached_ssn_0;
    double h_tau_lo, h_tau_hi;
    double h_wsum;
    int64_t h_wcount;
    int64_t h_sft_n[VN_MAX_DET];
    double h_sft_scale[VN_MAX_DET];
    void *h_sft_blob;
    double *h_sft_tm_ssb[VN_MAX_DET];   /* t_start[al] + 0.5*T_sft + dl */
    double *h_sft_opddl[VN_MAX_DET];    /* (1.0 + ddl) * T_sft */
    float  *h_sft_sa_base[VN_MAX_DET];  /* 1.0 / sqrt(0.5 * T_sft * s^2) */
    float  *h_sft_aw[VN_MAX_DET];       /* a * sqrt(inv_s2 / wmean) */
    float  *h_sft_bw[VN_MAX_DET];       /* b * sqrt(inv_s2 / wmean) */

    /* 2-slot double-buffered pinned host + device upload pools (stream_xfer -> stream_compute) */
    uint8_t *h_pin[2];
    size_t h_pin_cap[2];
    uint8_t *d_in[2];
    size_t d_in_cap[2];
    cudaEvent_t ev_h2d_start[2];
    cudaEvent_t ev_h2d_end[2];
    cudaEvent_t ev_consumed[2];
    int slot_busy[2];
    int events_init;
} g2b_pipe_t;

static g2b_pipe_t g_pipe = {0};

static vn_status g2b_pipe_init_events(void) {
    if (g_pipe.events_init) return VN_OK;
    for (int s = 0; s < 2; s++) {
        cudaError_t ce_ev = cudaEventCreate(&g_pipe.ev_h2d_start[s]);
        if (ce_ev == cudaSuccess) ce_ev = cudaEventCreate(&g_pipe.ev_h2d_end[s]);
        if (ce_ev == cudaSuccess) ce_ev = cudaEventCreateWithFlags(&g_pipe.ev_consumed[s], cudaEventDisableTiming);
        if (ce_ev != cudaSuccess) {
            return vn_gpu_report_cuda_err("gpu_exec/pipe_init_events", (int)ce_ev, VN_EINTERNAL);
        }
        g_pipe.slot_busy[s] = 0;
    }
    g_pipe.events_init = 1;
    return VN_OK;
}

static vn_status g2b_ensure_wls(int ntap, double fmax_frac, cudaStream_t stream, const float **out_d_wls) {
    int idx = (ntap == 16) ? 1 : 0;
    if (g_pipe.d_wls[idx]) {
        *out_d_wls = g_pipe.d_wls[idx];
        return VN_OK;
    }
    const size_t bytes = (size_t)(VN_WLS_QT + 1) * VN_WLS_MAXTAP * sizeof(float);
    float *htab = (float *)malloc(bytes);
    if (!htab) return VN_ENOMEM;
    vn_status st = vn__wls_table(ntap, fmax_frac, htab);
    if (st != VN_OK) { free(htab); return st; }
    void *dp = NULL;
    st = vn_gpu_alloc(bytes, &dp);
    if (st != VN_OK) { free(htab); return st; }
    cudaError_t ce = cudaMemcpyAsync(dp, htab, bytes, cudaMemcpyHostToDevice, stream);
    if (ce == cudaSuccess) ce = cudaStreamSynchronize(stream);
    free(htab);
    if (ce != cudaSuccess) {
        vn_gpu_free(dp, bytes);
        return vn_gpu_report_cuda_err("gpu_exec/ensure_wls", (int)ce, VN_EINTERNAL);
    }
    g_pipe.d_wls[idx] = (float *)dp;
    g_pipe.wls_bytes = bytes;
    *out_d_wls = g_pipe.d_wls[idx];
    return VN_OK;
}

static vn_status g2b_ensure_static_data(const vn_data *d, const char *dsha, cudaStream_t xfer,
                                        uint64_t *h2d_bytes_acc, double *h2d_ms_acc) {
    double cur_t0 = (d->n_det > 0 && d->det[0].n_sft > 0) ? d->det[0].t_start[0] : 0.0;
    double cur_dl = (d->n_det > 0 && d->det[0].timing.n > 0) ? d->det[0].timing.delay[0] : 0.0;
    double cur_ssn = (d->n_det > 0) ? (d->det[0].sqrt_sn ? d->det[0].sqrt_sn[0] : d->sqrt_sn_known[0]) : 0.0;
    if (g_pipe.d_static_blob != NULL && dsha && dsha[0] != '\0' &&
        strcmp(g_pipe.cached_dsha, dsha) == 0 &&
        g_pipe.cached_n_det == d->n_det &&
        g_pipe.cached_n_masks == d->n_masks &&
        g_pipe.cached_t0_0 == cur_t0 &&
        g_pipe.cached_dl_0 == cur_dl &&
        g_pipe.cached_ssn_0 == cur_ssn) {
        return VN_OK;
    }
    if (g_pipe.d_static_blob) {
        vn_gpu_free(g_pipe.d_static_blob, g_pipe.static_blob_bytes);
        g_pipe.d_static_blob = NULL;
        g_pipe.static_blob_bytes = 0;
        g_pipe.cached_dsha[0] = '\0';
    }
    if (g_pipe.h_sft_blob) {
        free(g_pipe.h_sft_blob);
        g_pipe.h_sft_blob = NULL;
        g_pipe.h_sft_valid = 0;
    }
    size_t total = 0;
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        total += VN_ROUND_UP((size_t)dd->n_sft * sizeof(double), 64);
        total += 2 * VN_ROUND_UP((size_t)dd->timing.n * sizeof(double), 64);
    }
    if (d->n_masks > 0) total += VN_ROUND_UP((size_t)d->n_masks * sizeof(g2b_mask_t), 64);
    if (total == 0) total = 64;

    void *dp = NULL;
    vn_status st = vn_gpu_alloc(total, &dp);
    if (st != VN_OK) return st;

    uint8_t *hb = (uint8_t *)malloc(total);
    if (!hb) { vn_gpu_free(dp, total); return VN_ENOMEM; }

    size_t off = 0;
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        size_t ts_b = VN_ROUND_UP((size_t)dd->n_sft * sizeof(double), 64);
        size_t tt_b = VN_ROUND_UP((size_t)dd->timing.n * sizeof(double), 64);
        memcpy(hb + off, dd->t_start, (size_t)dd->n_sft * sizeof(double));
        g_pipe.d_ts[X] = (double *)((uint8_t *)dp + off);
        off += ts_b;
        memcpy(hb + off, dd->timing.delay, (size_t)dd->timing.n * sizeof(double));
        g_pipe.d_dl[X] = (double *)((uint8_t *)dp + off);
        off += tt_b;
        memcpy(hb + off, dd->timing.ddelay, (size_t)dd->timing.n * sizeof(double));
        g_pipe.d_ddl[X] = (double *)((uint8_t *)dp + off);
        off += tt_b;
    }
    g_pipe.d_masks = NULL;
    if (d->n_masks > 0) {
        g2b_mask_t *hm = (g2b_mask_t *)(hb + off);
        for (int64_t m = 0; m < d->n_masks; m++) {
            hm[m].det  = d->masks[m].det;
            hm[m].f_lo = d->masks[m].f_lo;
            hm[m].f_hi = d->masks[m].f_hi;
            hm[m].t_lo = d->masks[m].t_lo;
            hm[m].t_hi = d->masks[m].t_hi;
        }
        g_pipe.d_masks = (g2b_mask_t *)((uint8_t *)dp + off);
    }

    double t0 = g2b_now_ns();
    cudaError_t ce = cudaMemcpyAsync(dp, hb, total, cudaMemcpyHostToDevice, xfer);
    if (ce == cudaSuccess) ce = cudaStreamSynchronize(xfer);
    double dt_ms = (g2b_now_ns() - t0) * 1e-6;
    free(hb);
    if (ce != cudaSuccess) {
        vn_gpu_free(dp, total);
        return vn_gpu_report_cuda_err("gpu_exec/upload_static_blob", (int)ce, VN_EINTERNAL);
    }
    if (h2d_bytes_acc) *h2d_bytes_acc += (uint64_t)total;
    if (h2d_ms_acc) *h2d_ms_acc += dt_ms;

    g_pipe.d_static_blob = dp;
    g_pipe.static_blob_bytes = total;
    if (dsha) memcpy(g_pipe.cached_dsha, dsha, VN_SHA256_HEX);
    else g_pipe.cached_dsha[0] = '\0';
    g_pipe.cached_n_det = d->n_det;
    g_pipe.cached_n_masks = d->n_masks;
    g_pipe.cached_t0_0 = cur_t0;
    g_pipe.cached_dl_0 = cur_dl;
    g_pipe.cached_ssn_0 = cur_ssn;
    for (int X = 0; X < d->n_det; X++) {
        g_pipe.cached_tt_n[X]  = d->det[X].timing.n;
        g_pipe.cached_tt_t0[X] = d->det[X].timing.t0_gps;
        g_pipe.cached_tt_dt[X] = d->det[X].timing.dt;
    }

    /* Populate tile-independent host per-SFT timing/weight cache ONCE for this dataset */
    {
        int can_cache = 1;
        size_t h_tot = 0;
        double wsum = 0.0;
        int64_t wcount = 0;
        double tau_lo = INFINITY, tau_hi = -INFINITY;
        for (int X = 0; X < d->n_det; X++) {
            const vn_data_det *dd = &d->det[X];
            if (dd->n_sft < 1 || (!dd->sqrt_sn && !(d->sqrt_sn_known[X] > 0.0))) { can_cache = 0; break; }
            const vn_gps_t ts0 = dd->t_start[0], ts1 = dd->t_start[dd->n_sft - 1] + dd->T_sft;
            if (!vn__timing_covers(&dd->timing, ts0 - 600.0, ts1 + 600.0)) { can_cache = 0; break; }
            double dl0, dl1;
            vn__timing_eval(&dd->timing, ts0, &dl0, NULL, NULL, NULL);
            vn__timing_eval(&dd->timing, ts1, &dl1, NULL, NULL, NULL);
            if (ts0 + dl0 < tau_lo) tau_lo = ts0 + dl0;
            if (ts1 + dl1 > tau_hi) tau_hi = ts1 + dl1;
            if (dd->sqrt_sn) {
                for (int64_t al = 0; al < dd->n_sft; al++) {
                    double s = dd->sqrt_sn[al];
                    wsum += 1.0 / (s * s);
                }
            } else {
                double s = d->sqrt_sn_known[X];
                wsum += (double)dd->n_sft / (s * s);
            }
            wcount += dd->n_sft;
            size_t ns = (size_t)dd->n_sft;
            h_tot += 2 * VN_ROUND_UP(ns * sizeof(double), 64) + 3 * VN_ROUND_UP(ns * sizeof(float), 64);
        }
        if (can_cache && wsum > 0.0 && wcount > 0 && h_tot > 0) {
            uint8_t *hc = (uint8_t *)malloc(h_tot);
            if (hc) {
                const double wmean = wsum / (double)wcount;
                size_t ho = 0;
                for (int X = 0; X < d->n_det; X++) {
                    const vn_data_det *dd = &d->det[X];
                    size_t ns = (size_t)dd->n_sft;
                    g_pipe.h_sft_n[X] = dd->n_sft;
                    g_pipe.h_sft_tm_ssb[X]  = (double *)(hc + ho); ho += VN_ROUND_UP(ns * sizeof(double), 64);
                    g_pipe.h_sft_opddl[X]   = (double *)(hc + ho); ho += VN_ROUND_UP(ns * sizeof(double), 64);
                    g_pipe.h_sft_sa_base[X] = (float  *)(hc + ho); ho += VN_ROUND_UP(ns * sizeof(float),  64);
                    g_pipe.h_sft_aw[X]      = (float  *)(hc + ho); ho += VN_ROUND_UP(ns * sizeof(float),  64);
                    g_pipe.h_sft_bw[X]      = (float  *)(hc + ho); ho += VN_ROUND_UP(ns * sizeof(float),  64);
                    double inv_s2_sum = 0.0;
                    for (int64_t al = 0; al < dd->n_sft; al++) {
                        double tm = dd->t_start[al] + 0.5 * dd->T_sft, dl, ddl, a, b;
                        vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
                        g_pipe.h_sft_tm_ssb[X][al] = tm + dl;
                        g_pipe.h_sft_opddl[X][al]  = (1.0 + ddl) * dd->T_sft;
                        double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                        double inv_s2 = 1.0 / (s * s);
                        inv_s2_sum += inv_s2;
                        double sw = sqrt(inv_s2 / wmean);
                        g_pipe.h_sft_sa_base[X][al] = (float)(1.0 / sqrt(0.5 * dd->T_sft * s * s));
                        g_pipe.h_sft_aw[X][al]      = (float)(a * sw);
                        g_pipe.h_sft_bw[X][al]      = (float)(b * sw);
                    }
                    g_pipe.h_sft_scale[X] = 1.0 / sqrt(0.5 * dd->T_sft * ((double)dd->n_sft / inv_s2_sum));
                }
                g_pipe.h_sft_blob = hc;
                g_pipe.h_tau_lo = tau_lo;
                g_pipe.h_tau_hi = tau_hi;
                g_pipe.h_wsum = wsum;
                g_pipe.h_wcount = wcount;
                g_pipe.h_sft_valid = 1;
            }
        }
    }
    return VN_OK;
}

static vn_status g2b_ensure_slot_ex(int slot, size_t bytes, int need_hpin) {
    size_t max_pin = g2b_max_pin_slot();
    if (bytes > max_pin) return VN_ENOMEM;
    size_t want = VN_ROUND_UP(bytes < (4ULL << 20) ? (4ULL << 20) : bytes, 4096);
    if (want > max_pin) want = max_pin;

    if (need_hpin && g_pipe.h_pin_cap[slot] < bytes) {
        if (g_pipe.h_pin[slot]) {
            cudaStreamSynchronize((cudaStream_t)vn_gpu_stream_xfer());
            cudaFreeHost(g_pipe.h_pin[slot]);
            g_pipe.h_pin[slot] = NULL;
            g_pipe.h_pin_cap[slot] = 0;
        }
        cudaError_t ce_pin = cudaHostAlloc(&g_pipe.h_pin[slot], want, cudaHostAllocDefault);
        if (ce_pin != cudaSuccess) {
            (void)cudaGetLastError();
            return vn_gpu_report_cuda_err("gpu_exec/ensure_slot_cudaHostAlloc", (int)ce_pin, VN_ENOMEM);
        }
        g_pipe.h_pin_cap[slot] = want;
    }
    if (g_pipe.d_in_cap[slot] < bytes) {
        if (g_pipe.d_in[slot]) {
            cudaStreamSynchronize((cudaStream_t)vn_gpu_stream_compute());
            cudaStreamSynchronize((cudaStream_t)vn_gpu_stream_xfer());
            vn_gpu_free(g_pipe.d_in[slot], g_pipe.d_in_cap[slot]);
            g_pipe.d_in[slot] = NULL;
            g_pipe.d_in_cap[slot] = 0;
        }
        void *dp = NULL;
        vn_status st = vn_gpu_alloc(want, &dp);
        if (st != VN_OK) return st;
        g_pipe.d_in[slot] = (uint8_t *)dp;
        g_pipe.d_in_cap[slot] = want;
    }
    return VN_OK;
}

static vn_status g2b_ensure_slot(int slot, size_t bytes) {
    return g2b_ensure_slot_ex(slot, bytes, 1);
}

static void g2b_release_slot_buffers(int release_all) {
    int high_vram = (vn_gpu_vram_budget() >= (12ULL << 30)) ? 1 : 0;
    for (int s = 0; s < 2; s++) {
        if (g_pipe.d_in[s] && (release_all || !high_vram)) {
            vn_gpu_free(g_pipe.d_in[s], g_pipe.d_in_cap[s]);
            g_pipe.d_in[s] = NULL;
            g_pipe.d_in_cap[s] = 0;
        }
        /* Release large (> 32 MiB) pinned host buffers between runs on tight cards so big single tiles & multi-test
         * sessions keep comfortable VA headroom under 16 GB RLIMIT_AS; keep warm on >= 12 GiB cards. */
        if (g_pipe.h_pin[s] && (release_all || (!high_vram && g_pipe.h_pin_cap[s] > (32ULL << 20)))) {
            cudaFreeHost(g_pipe.h_pin[s]);
            g_pipe.h_pin[s] = NULL;
            g_pipe.h_pin_cap[s] = 0;
        }
        g_pipe.slot_busy[s] = 0;
    }
    if (release_all) {
        if (g_pipe.d_static_blob) {
            vn_gpu_free(g_pipe.d_static_blob, g_pipe.static_blob_bytes);
            g_pipe.d_static_blob = NULL;
            g_pipe.static_blob_bytes = 0;
            g_pipe.cached_dsha[0] = '\0';
        }
        if (g_pipe.h_sft_blob) {
            free(g_pipe.h_sft_blob);
            g_pipe.h_sft_blob = NULL;
            g_pipe.h_sft_valid = 0;
        }
    }
}

extern "C" void vn_gpu_exec_cleanup(void) {
    if (vn_gpu_available()) {
        vn_gpu_sync();
        g2b_release_slot_buffers(1);
        for (int i = 0; i < 2; i++) {
            if (g_pipe.d_wls[i]) {
                vn_gpu_free(g_pipe.d_wls[i], g_pipe.wls_bytes);
                g_pipe.d_wls[i] = NULL;
            }
        }
        if (g_pipe.events_init) {
            for (int s = 0; s < 2; s++) {
                cudaEventDestroy(g_pipe.ev_h2d_start[s]);
                cudaEventDestroy(g_pipe.ev_h2d_end[s]);
                cudaEventDestroy(g_pipe.ev_consumed[s]);
            }
            g_pipe.events_init = 0;
        }
        vn_gpu_tile_end();
    }
}

/* =================================================================================================================
 * 3. 4 GB VRAM Tile Sizing Estimator & Multi-Tile Batch Sizing Rule
 * ================================================================================================================= */
extern "C" vn_status vn_gpu_plan_tile_vram_est(const vn_plan *p, const vn_data *d, int64_t tile,
                                               vn_gpu_vram_est *out) {
    if (!p || !out) return VN_EINVAL;
    memset(out, 0, sizeof *out);

    vn_tile_geom geom;
    vn_status st = vn_plan_tile(p, d, tile, &geom);
    if (st != VN_OK) return st;

    size_t budget = vn_gpu_vram_budget();
    if (budget == 0) budget = (size_t)(3000ULL << 20);
    out->budget_bytes = budget;

    double tile_fs = vn_x_tile_fs(p, &geom);
    if (tile_fs <= 0.0) tile_fs = p->prep.fs_over_band * geom.band_hz;

    double T_read = p->T_read > 0.0 ? p->T_read : (p->window_gps[1] - p->window_gps[0]);
    double T_sft = p->T_sft > 0.0 ? p->T_sft : 1800.0;
    int32_t n_det = p->n_det > 0 ? p->n_det : 2;
    int64_t n_sft = (int64_t)ceil(T_read / T_sft);
    if (n_sft < 1) n_sft = 1;

    /* Actual per-SFT passband slice uploaded per tile (matches g2b_pack_tile_wls n_read = 2*n_half + 1,
     * NOT the full-year Doppler read_bw!). */
    double fmax_frac = (p->prep.taps == 16) ? G2B_FMAX16 : G2B_FMAX12;
    int64_t n_half_est = (int64_t)ceil(0.5 * geom.band_hz * T_sft) + G2B_SUPPORT_BINS;
    int64_t sft_bins = 2 * n_half_est + 1;
    int64_t n_fft_est = g2b_nice_size((int64_t)ceil((double)sft_bins / fmax_frac));
    out->sft_bytes = (size_t)n_det * (size_t)n_sft * (size_t)sft_bins * sizeof(float2);

    /* Band series size on device */
    int64_t n_samp = (int64_t)ceil(T_read * tile_fs) + 1;
    int64_t stride = VN_ROUND_UP(n_samp, VN_ROW_PAD_FLOATS);
    int64_t n_words = (n_samp + 63) / 64;
    int merged = p->prep.merge_detectors != 0 ? 1 : 0;
    int n_out_det = merged ? 1 : n_det;
    int n_chan = merged ? 2 : 1;
    int n_wrow = merged ? 3 : 2;
    size_t re_b = sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride;
    size_t w_b  = sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)stride;
    size_t v_b  = sizeof(uint64_t) * (size_t)n_out_det * (size_t)n_words;
    out->bs_bytes = 2 * re_b + w_b + v_b;

    /* Per-spectrum device bytes & stage-lifetime peak (accounts for immediate eviction after last_stage!) */
    size_t sp_bytes[VN_MAX_SPECTRA] = {0};
    int sp_alive[VN_MAX_SPECTRA] = {0};
    int last_bs_stage = -1;
    for (int32_t i = 0; i < p->n_spectra; i++) {
        const vn_spectra_spec *SS = &p->spectra[i];
        if (p->spectra_info[i].first_stage >= 0 && p->spectra_info[i].last_stage >= 0) {
            if (SS->lazy) {
                if (p->spectra_info[i].last_stage > last_bs_stage) last_bs_stage = p->spectra_info[i].last_stage;
                continue;
            }
            if (p->spectra_info[i].first_stage > last_bs_stage) last_bs_stage = p->spectra_info[i].first_stage;
        }
        if (SS->lazy) continue;
        int64_t nb = (int64_t)ceil(geom.band_hz * (double)SS->P * SS->T_seg) + 2 * (int64_t)SS->pad_bins;
        int64_t sp_stride = VN_ROUND_UP(nb, 16);
        int64_t ncol = (int64_t)SS->n_col_fd * (int64_t)SS->n_col_fdd;
        int32_t nseg = SS->segments.count > 0 ? SS->segments.count : (SS->n_seg > 0 ? SS->n_seg : 1);
        /* fp16 storage only where the GPU providers use it: antenna 'f' sc_a always runs in f32
         * (gpu_spectra_pow.cu), even when the plan names impl cuda_sc_a_fp16 (the estimate used to assume 2 B/elem). */
        const int sp_fp16 = (SS->storage == VN_STORE_F16C || SS->impl == VN_GPU_IMPL_FP16_ID) &&
                            !(SS->kind == VN_SPEC_SC_A && SS->antenna == VN_ANT_F);
        size_t bpe = (SS->emit == VN_EMIT_COMPLEX) ? (4 * sizeof(float)) : (sp_fp16 ? sizeof(uint16_t) : sizeof(float));
        sp_bytes[i] = (size_t)nseg * (size_t)ncol * (size_t)sp_stride * bpe;
    }

    size_t cur_sp = 0, peak_sp = 0, peak_live = out->bs_bytes;
    int bs_alive = 1;
    for (int32_t k = 0; k < p->n_stages; k++) {
        int32_t si = p->stages[k].spectra;
        if (si >= 0 && si < p->n_spectra && !p->spectra[si].lazy && !sp_alive[si]) {
            sp_alive[si] = 1;
            cur_sp += sp_bytes[si];
            if (cur_sp > peak_sp) peak_sp = cur_sp;
        }
        size_t live = (bs_alive ? out->bs_bytes : 0) + cur_sp;
        if (live > peak_live) peak_live = live;
        if (bs_alive && k >= last_bs_stage) bs_alive = 0;
        if (si >= 0 && si < p->n_spectra && p->spectra_info[si].last_stage == k && sp_alive[si]) {
            sp_alive[si] = 0;
            cur_sp -= sp_bytes[si];
        }
    }
    out->peak_spectra_bytes = peak_sp;

    /* Scratch allowance: WLS d_ext (capped at 96 MiB by chunked streaming!) + cuFFT slab + survivor buffers */
    size_t wls_ext = (size_t)n_sft * (size_t)(n_fft_est + 2 * G2B_PAD) * sizeof(float2);
    if (wls_ext > (192ULL << 20)) wls_ext = 192ULL << 20;
    size_t scr = (wls_ext > (256ULL << 20)) ? wls_ext : (256ULL << 20);
    if (scr > budget / 4) scr = budget / 4;
    out->scratch_bytes = scr;

    out->total_peak_bytes = peak_live + scr;
    out->fits_budget = (out->total_peak_bytes <= budget) ? 1 : 0;

    /* Double-buffer feasibility: 2 input slots + tile peak <= 90% of budget */
    size_t max_pin = g2b_max_pin_slot();
    size_t slot_b = (p->prep.resampler == VN_RESAMP_WLS) ? out->sft_bytes : out->bs_bytes;
    out->can_double_buffer = (out->fits_budget && slot_b <= max_pin &&
                              out->total_peak_bytes + 2 * slot_b <= (budget * 9) / 10) ? 1 : 0;

    /* Multi-tile batch size recommendation for small tiles */
    size_t per_tile_hold = out->bs_bytes + out->peak_spectra_bytes + slot_b;
    if (out->fits_budget && per_tile_hold > 0 && slot_b * 2 <= max_pin) {
        size_t usable_for_batch = (budget * 7) / 10;
        if (usable_for_batch > scr + per_tile_hold) {
            size_t b = (usable_for_batch - scr) / (2 * per_tile_hold);
            if (b > G2B_MAX_BATCH) b = G2B_MAX_BATCH;
            /* Also cap wave upload buffer inside max_pin */
            if (slot_b > 0 && b * slot_b > max_pin) b = max_pin / slot_b;
            out->recommended_batch = (b >= 2) ? (int32_t)b : 1;
        } else {
            out->recommended_batch = 1;
        }
    } else {
        out->recommended_batch = 1;
    }

    /* Tile sizing rule when tile exceeds 4 GB / live VRAM budget:
     * Scale `peak_live` directly (not `peak_live + scr`, since `scr` has a fixed floor) to <= 56% of budget
     * so resized tiles retain generous headroom for cuFFT workspace, 2-stream double-buffering, and 16 GB VA. */
    if (!out->fits_budget && geom.band_hz > 0.0 && peak_live > 0) {
        double target_live = 0.56 * (double)budget - (double)scr;
        if (target_live < 0.35 * (double)budget) target_live = 0.35 * (double)budget;
        double scale = target_live / (double)peak_live;
        if (scale > 0.90) scale = 0.90;
        double target_bw = geom.band_hz * scale;
        double lo[3], hi[3];
        vn_x_plan_box_bounds(p, lo, hi);
        double t0 = p->window_gps[0] - p->box.ref_time_gps;
        double t1 = p->window_gps[1] - p->box.ref_time_gps;
        double tm = fmax(fabs(t0), fabs(t1));
        double cur_df = geom.f[1] - geom.f[0];
        double cur_dfd = geom.fd[1] - geom.fd[0];
        double halo_fd = (p->prep.dechirp == VN_DECHIRP_TILE_CENTRE) ? (cur_dfd * tm) : (hi[1] - lo[1]) * tm;
        if (halo_fd > 0.65 * target_bw && cur_dfd > 0.0) {
            double n_fd = ceil(halo_fd / (0.50 * target_bw));
            if (n_fd < 2.0) n_fd = 2.0;
            out->recommended_dfd = (hi[1] - lo[1]) / n_fd;
            double rem_df = target_bw - halo_fd / n_fd;
            out->recommended_df_hz = fmax(0.05, fmin(cur_df, rem_df));
        } else {
            double rem_df = target_bw - halo_fd;
            out->recommended_df_hz = fmax(0.05, fmin(cur_df, rem_df));
            out->recommended_dfd = 0.0;
        }
    }
    return VN_OK;
}

/* =================================================================================================================
 * 4. Pipelined 2-Stream WLS Prefetch & Compute (Zero Host Round-Trips)
 * ================================================================================================================= */
typedef struct {
    int valid;
    int is_wls_fast;      /* 1: pipelined WLS SFT prefetch; 0: host bandseries prefetch */
    int64_t tile_id;
    vn_tile_geom geom;
    vn_prep_spec prep;
    int32_t n_det;
    int32_t merged;
    int32_t ntap;
    double fs_out, dt, t0, tref, fc, fd, fdd, Wb, fmax_frac;
    int64_t n_samp, stride, n_words;
    double scale[VN_MAX_DET];
    /* Per-detector offsets inside h_pin[slot] / d_in[slot] */
    int has_span;
    int32_t sft_off[VN_MAX_DET];
    int32_t n_sft[VN_MAX_DET];
    int32_t n_half[VN_MAX_DET];
    int32_t n_read[VN_MAX_DET];
    int64_t n_fft[VN_MAX_DET];
    int64_t n_ext[VN_MAX_DET];
    int64_t D_decim[VN_MAX_DET];
    double T_sft[VN_MAX_DET];
    size_t off_kc[VN_MAX_DET];
    size_t off_rlo[VN_MAX_DET];
    size_t off_sa[VN_MAX_DET];
    size_t off_aw[VN_MAX_DET];
    size_t off_bw[VN_MAX_DET];
    size_t off_raw[VN_MAX_DET];
    size_t total_upload_bytes;
    double wsum;
    int64_t wcount;
    int layout_ready;
    uint64_t bins_read;
    /* For non-WLS host bs prefetch */
    size_t off_re, off_im, off_w, off_v;
    size_t re_bytes, w_bytes, v_bytes;
} g2b_tile_xfer_t;

static int g2b_can_use_pipelined_wls(const vn_plan *p, const vn_data *d, const vn_tile_geom *geom,
                                     const vn_prep_spec *prep) {
    if (!d || !prep || !geom) return 0;
    if (prep->resampler != VN_RESAMP_WLS) return 0;
    if (prep->noise != VN_NOISE_KNOWN) return 0;
    if (d->source != VN_DATA_ARRAYS) return 0;
    if (prep->dechirp != VN_DECHIRP_NONE && prep->dechirp != VN_DECHIRP_TILE_CENTRE) return 0;
    int ntap = (prep->taps == 0) ? 12 : prep->taps;
    if (ntap != 12 && ntap != 16) return 0;
    for (int X = 0; X < d->n_det; X++) {
        if (!d->det[X].sqrt_sn && !(d->sqrt_sn_known[X] > 0)) return 0;
    }
    (void)p;
    return 1;
}

/* Pack one tile's SFT bins + per-SFT metadata into h_pin[slot] at byte offset `base_off`,
 * or prepare the layout (if `pack_only == 0`, also kicks off cudaMemcpyAsync on stream_xfer).
 * When `has_span != 0`, restricts the SFT slice and SSB sample grid to [span_lo, span_hi], matching
 * `vn_x_prep_bandseries_span` in src/prep/bandseries.c. */
static vn_status g2b_pack_tile_wls(const vn_plan *p, const vn_data *d, int64_t tile_id,
                                   const vn_tile_geom *geom, const vn_prep_spec *prep,
                                   int has_span, double span_lo, double span_hi,
                                   g2b_tile_xfer_t *tx, uint8_t *pin_dst, size_t *bytes_needed_out) {
    memset(tx, 0, sizeof *tx);
    tx->tile_id = tile_id;
    tx->geom = *geom;
    tx->prep = *prep;
    tx->n_det = d->n_det;
    tx->merged = (prep->merge_detectors != 0) ? 1 : 0;
    tx->ntap = (prep->taps == 0) ? 12 : prep->taps;
    tx->tref = p->box.ref_time_gps;
    tx->fc = geom->f_c;
    tx->fd = (prep->dechirp == VN_DECHIRP_TILE_CENTRE) ? geom->fd_c : 0.0;
    tx->fdd = (prep->dechirp == VN_DECHIRP_TILE_CENTRE) ? geom->fdd_c : 0.0;
    tx->Wb = geom->band_hz;
    tx->fs_out = prep->fs_over_band * tx->Wb;
    tx->dt = 1.0 / tx->fs_out;
    tx->fmax_frac = (tx->ntap == 12) ? G2B_FMAX12 : G2B_FMAX16;

    double tau_lo = INFINITY, tau_hi = -INFINITY;
    int eff_span = 0;
    if (has_span && span_hi > span_lo) {
        const double margin = 600.0;
        int any_overlap = 0;
        for (int X = 0; X < tx->n_det; X++) {
            const vn_data_det *dd = &d->det[X];
            if (dd->n_sft < 1 || !dd->t_start) return VN_EINVAL;
            int64_t i0 = 0, i1 = dd->n_sft;
            while (i0 < dd->n_sft && dd->t_start[i0] + dd->T_sft <= span_lo - margin) i0++;
            while (i1 > i0 && dd->t_start[i1 - 1] >= span_hi + margin) i1--;
            if (i0 < i1) {
                any_overlap = 1;
                if (i0 > 0) i0--;
                if (i1 < dd->n_sft) i1++;
            } else {
                if (i0 >= dd->n_sft) i0 = dd->n_sft - 1;
                i1 = i0 + 1;
            }
            tx->sft_off[X] = (int32_t)i0;
            tx->n_sft[X] = (int32_t)(i1 - i0);
            const vn_gps_t ts0 = dd->t_start[i0], ts1 = dd->t_start[i1 - 1] + dd->T_sft;
            if (!vn__timing_covers(&dd->timing, ts0 - 600.0, ts1 + 600.0)) return VN_EINVAL;
            double dl0 = 0.0, dl1 = 0.0;
            vn__timing_eval(&dd->timing, ts0, &dl0, NULL, NULL, NULL);
            vn__timing_eval(&dd->timing, ts1, &dl1, NULL, NULL, NULL);
            if (ts0 + dl0 < tau_lo) tau_lo = ts0 + dl0;
            if (ts1 + dl1 > tau_hi) tau_hi = ts1 + dl1;
        }
        if (any_overlap) {
            eff_span = 1;
            tx->has_span = 1;
            double want_lo = span_lo > tau_lo ? span_lo : tau_lo;
            double want_hi = span_hi < tau_hi ? span_hi : tau_hi;
            if (has_span == 2) {   /* base band series extended to the plan window (no clamp) */
                want_lo = span_lo;
                want_hi = span_hi;
            }
            if (!(want_hi > want_lo)) {
                want_lo = tau_lo;
                want_hi = tau_hi;
            }
            tx->t0 = tx->tref + floor((want_lo - tx->tref) / tx->dt) * tx->dt;
            tx->n_samp = (int64_t)ceil((want_hi - tx->t0) / tx->dt);
            if (tx->n_samp < 1) tx->n_samp = 1;
        } else {
            tau_lo = INFINITY;
            tau_hi = -INFINITY;
        }
    }

    const int use_cache = (!eff_span && g_pipe.h_sft_valid && g_pipe.cached_n_det == d->n_det &&
                           d->n_det > 0 && d->det[0].n_sft > 0 && g_pipe.cached_t0_0 == d->det[0].t_start[0]);
    if (!eff_span) {
        if (use_cache) {
            tau_lo = g_pipe.h_tau_lo;
            tau_hi = g_pipe.h_tau_hi;
        } else {
            for (int X = 0; X < tx->n_det; X++) {
                const vn_data_det *dd = &d->det[X];
                const vn_gps_t ts0 = dd->t_start[0], ts1 = dd->t_start[dd->n_sft - 1] + dd->T_sft;
                if (!vn__timing_covers(&dd->timing, ts0 - 600.0, ts1 + 600.0)) return VN_EINVAL;
                double dl0, dl1;
                vn__timing_eval(&dd->timing, ts0, &dl0, NULL, NULL, NULL);
                vn__timing_eval(&dd->timing, ts1, &dl1, NULL, NULL, NULL);
                if (ts0 + dl0 < tau_lo) tau_lo = ts0 + dl0;
                if (ts1 + dl1 > tau_hi) tau_hi = ts1 + dl1;
            }
        }
        for (int X = 0; X < tx->n_det; X++) {
            tx->sft_off[X] = 0;
            tx->n_sft[X] = (int32_t)d->det[X].n_sft;
        }
        tx->t0 = tx->tref + floor((tau_lo - tx->tref) / tx->dt) * tx->dt;
        tx->n_samp = (int64_t)floor((tau_hi - tx->t0) / tx->dt) + 1;
    }
    if (tx->n_samp < 1 || tx->n_samp > ((int64_t)1 << 34)) return VN_EINVAL;
    tx->stride = VN_ROUND_UP(tx->n_samp, VN_ROW_PAD_FLOATS);
    tx->n_words = (tx->n_samp + 63) / 64;

    /* Pass 1: compute geometry & required buffer size across all detectors */
    size_t off = 0;
    double wsum = use_cache ? g_pipe.h_wsum : 0.0;
    int64_t wcount = use_cache ? g_pipe.h_wcount : 0;
    for (int X = 0; X < tx->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        const int64_t i0 = tx->sft_off[X];
        const int64_t ns_x = tx->n_sft[X];
        tx->T_sft[X] = dd->T_sft;
        double umax = 0.0;
        if (use_cache) {
            const double *tm_ssb = g_pipe.h_sft_tm_ssb[X];
            const double half_Wb = 0.5 * tx->Wb + 0.5 / dd->T_sft;
            const double half_Ts = 0.5 * dd->T_sft;
            for (int64_t al = 0; al < ns_x; al++) {
                double t = tm_ssb[i0 + al] - tx->tref;
                double ftr = tx->fc + (tx->fd + 0.5 * tx->fdd * t) * t;
                double fdt = tx->fd + tx->fdd * t;
                double u = half_Wb + fabs(fdt) * half_Ts + 1.0e-6 * fabs(ftr);
                if (u > umax) umax = u;
            }
        } else {
            for (int64_t al = 0; al < ns_x; al++) {
                int64_t sal = i0 + al;
                double tm = dd->t_start[sal] + 0.5 * dd->T_sft, dl, ddl, a, b;
                vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
                double t = tm + dl - tx->tref;
                double ftr = tx->fc + tx->fd * t + 0.5 * tx->fdd * t * t;
                double fdt = tx->fd + tx->fdd * t;
                double u = 0.5 * tx->Wb + 0.5 * fabs(fdt) * dd->T_sft + 0.5 / dd->T_sft + 1.0e-6 * fabs(ftr);
                if (u > umax) umax = u;
                double s = dd->sqrt_sn ? dd->sqrt_sn[sal] : d->sqrt_sn_known[X];
                wsum += 1.0 / (s * s);
                wcount++;
            }
        }
        int32_t halo = (prep->halo_hz >= 0) ? (int32_t)ceil(prep->halo_hz * dd->T_sft) : G2B_SUPPORT_BINS;
        tx->n_half[X] = (int32_t)ceil(umax * dd->T_sft) + halo;
        int64_t n_r = 2 * (int64_t)tx->n_half[X] + 1;
        int64_t need = (int64_t)ceil(umax * dd->T_sft / tx->fmax_frac);
        tx->n_fft[X] = g2b_nice_size(n_r > need ? n_r : need);
        tx->n_ext[X] = tx->n_fft[X] + 2 * G2B_PAD;
        tx->n_read[X] = 2 * tx->n_half[X] + 1;
        int64_t D = (int64_t)ceil(2.0 * ((double)tx->n_half[X] + 0.5) / dd->T_sft / tx->fs_out - 1.0e-9);
        if (D < 1) D = 1;
        tx->D_decim[X] = D;
        if (D > 1) return VN_ENOTIMPL; /* fall back to vn_gpu_prep_bandseries for Kaiser decimation */
        if (pin_dst && (size_t)ns_x * (size_t)tx->n_ext[X] * sizeof(float2) > g2b_max_ext_bytes()) return VN_ENOTIMPL;

        size_t ns = (size_t)ns_x;
        tx->off_kc[X]  = off; off += VN_ROUND_UP(ns * sizeof(int64_t), 64);
        tx->off_rlo[X] = off; off += VN_ROUND_UP(ns * sizeof(int32_t), 64);
        tx->off_sa[X]  = off; off += VN_ROUND_UP(ns * sizeof(float), 64);
        tx->off_aw[X]  = off; off += VN_ROUND_UP(ns * sizeof(float), 64);
        tx->off_bw[X]  = off; off += VN_ROUND_UP(ns * sizeof(float), 64);
        tx->off_raw[X] = off; off += VN_ROUND_UP(ns * (size_t)tx->n_read[X] * sizeof(float2), 64);
    }
    if (!(wsum > 0.0) || wcount == 0) return VN_EINVAL;
    tx->wsum = wsum;
    tx->wcount = wcount;
    tx->total_upload_bytes = off;
    tx->layout_ready = 1;
    if (bytes_needed_out) *bytes_needed_out = off;
    if (!pin_dst) {
        tx->is_wls_fast = 1;
        return VN_OK;
    }

    /* Pass 2: fill pinned host buffer with metadata + SFT bin slices */
    const double wmean = wsum / (double)wcount;
    uint64_t bins_read = 0;
    for (int X = 0; X < tx->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        const int64_t i0 = tx->sft_off[X];
        const int64_t ns_x = tx->n_sft[X];
        const double inv_sqrt_n = 1.0 / sqrt((double)tx->n_fft[X]);
        int64_t *h_kc  = (int64_t *)(pin_dst + tx->off_kc[X]);
        int32_t *h_rlo = (int32_t *)(pin_dst + tx->off_rlo[X]);
        float   *h_sa  = (float *)(pin_dst + tx->off_sa[X]);
        float   *h_aw  = (float *)(pin_dst + tx->off_aw[X]);
        float   *h_bw  = (float *)(pin_dst + tx->off_bw[X]);
        vn_cf32 *h_raw = (vn_cf32 *)(pin_dst + tx->off_raw[X]);

        double inv_s2_sum = 0.0;
        for (int64_t al = 0; al < ns_x; al++) {
            int64_t sal = i0 + al;
            double tm = dd->t_start[sal] + 0.5 * dd->T_sft, dl, ddl, a, b;
            vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
            double t = tm + dl - tx->tref;
            double ftr = tx->fc + tx->fd * t + 0.5 * tx->fdd * t * t;
            int64_t kc = (int64_t)llround(ftr * (1.0 + ddl) * dd->T_sft);
            if (kc - tx->n_half[X] < dd->k0 || kc + tx->n_half[X] >= dd->k0 + dd->n_bins) return VN_EINVAL;
            h_kc[al] = kc;
            int64_t klo = kc - tx->n_half[X];
            int64_t khi = kc + tx->n_half[X];
            if (klo < dd->k0) klo = dd->k0;
            if (khi > dd->k0 + dd->n_bins - 1) khi = dd->k0 + dd->n_bins - 1;
            int32_t rlo = (int32_t)(klo - (kc - tx->n_half[X]));
            int32_t rn  = (int32_t)(khi - klo + 1);
            h_rlo[al] = rlo;

            double s = dd->sqrt_sn ? dd->sqrt_sn[sal] : d->sqrt_sn_known[X];
            double inv_s2 = 1.0 / (s * s);
            inv_s2_sum += inv_s2;
            double sw = sqrt(inv_s2 / wmean);
            h_sa[al] = (float)(inv_sqrt_n / sqrt(0.5 * dd->T_sft * s * s));
            h_aw[al] = (float)(a * sw);
            h_bw[al] = (float)(b * sw);

            memcpy(h_raw + (size_t)al * (size_t)tx->n_read[X],
                   dd->bins + (size_t)sal * (size_t)dd->n_bins + (size_t)(klo - dd->k0),
                   sizeof(vn_cf32) * (size_t)rn);
            bins_read += (uint64_t)rn;
        }
        double Sref = (double)ns_x / inv_s2_sum;
        tx->scale[X] = 1.0 / sqrt(0.5 * dd->T_sft * Sref);
    }
    tx->bins_read = bins_read;
    tx->is_wls_fast = 1;
    tx->valid = 1;
    return VN_OK;
}

/* Fast Pass-2-only fill when `g2b_pack_tile_wls(..., NULL, &need_b)` already populated `tx` layout! */
static vn_status g2b_pack_tile_wls_fill(const vn_data *d, g2b_tile_xfer_t *tx, uint8_t *pin_dst) {
    if (!tx || !tx->layout_ready || !pin_dst) return VN_EINVAL;
    const int use_cache = (!tx->has_span && g_pipe.h_sft_valid && g_pipe.cached_n_det == d->n_det &&
                           d->n_det > 0 && d->det[0].n_sft > 0 && g_pipe.cached_t0_0 == d->det[0].t_start[0]);
    const double wmean = tx->wsum / (double)tx->wcount;
    uint64_t bins_read = 0;
    for (int X = 0; X < tx->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        const int64_t i0 = tx->sft_off[X];
        const int64_t ns_x = tx->n_sft[X];
        const double inv_sqrt_n = 1.0 / sqrt((double)tx->n_fft[X]);
        int64_t *h_kc  = (int64_t *)(pin_dst + tx->off_kc[X]);
        int32_t *h_rlo = (int32_t *)(pin_dst + tx->off_rlo[X]);
        float   *h_sa  = (float *)(pin_dst + tx->off_sa[X]);
        float   *h_aw  = (float *)(pin_dst + tx->off_aw[X]);
        float   *h_bw  = (float *)(pin_dst + tx->off_bw[X]);
        vn_cf32 *h_raw = (vn_cf32 *)(pin_dst + tx->off_raw[X]);

        if (use_cache) {
            const double *tm_ssb  = g_pipe.h_sft_tm_ssb[X];
            const double *opddl   = g_pipe.h_sft_opddl[X];
            const float  *sa_base = g_pipe.h_sft_sa_base[X];
            const float   inv_snf = (float)inv_sqrt_n;
            const int64_t n_half  = tx->n_half[X];
            const int64_t n_read  = tx->n_read[X];
            const int64_t dk0     = dd->k0;
            const int64_t dnb     = dd->n_bins;
            const int64_t dhi     = dk0 + dnb - 1;
            memcpy(h_aw, g_pipe.h_sft_aw[X], (size_t)ns_x * sizeof(float));
            memcpy(h_bw, g_pipe.h_sft_bw[X], (size_t)ns_x * sizeof(float));
            for (int64_t al = 0; al < ns_x; al++) {
                double t = tm_ssb[al] - tx->tref;
                double ftr = tx->fc + (tx->fd + 0.5 * tx->fdd * t) * t;
                int64_t kc = (int64_t)llround(ftr * opddl[al]);
                if (kc - n_half < dk0 || kc + n_half >= dk0 + dnb) return VN_EINVAL;
                h_kc[al] = kc;
                int64_t klo = kc - n_half;
                int64_t khi = kc + n_half;
                if (klo < dk0) klo = dk0;
                if (khi > dhi) khi = dhi;
                h_rlo[al] = (int32_t)(klo - (kc - n_half));
                int32_t rn = (int32_t)(khi - klo + 1);
                h_sa[al] = inv_snf * sa_base[al];
                memcpy(h_raw + (size_t)al * (size_t)n_read,
                       dd->bins + (size_t)al * (size_t)dnb + (size_t)(klo - dk0),
                       sizeof(vn_cf32) * (size_t)rn);
                bins_read += (uint64_t)rn;
            }
            tx->scale[X] = g_pipe.h_sft_scale[X];
        } else {
            double inv_s2_sum = 0.0;
            for (int64_t al = 0; al < ns_x; al++) {
                int64_t sal = i0 + al;
                double tm = dd->t_start[sal] + 0.5 * dd->T_sft, dl, ddl, a, b;
                vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
                double t = tm + dl - tx->tref;
                double ftr = tx->fc + tx->fd * t + 0.5 * tx->fdd * t * t;
                int64_t kc = (int64_t)llround(ftr * (1.0 + ddl) * dd->T_sft);
                if (kc - tx->n_half[X] < dd->k0 || kc + tx->n_half[X] >= dd->k0 + dd->n_bins) return VN_EINVAL;
                h_kc[al] = kc;
                int64_t klo = kc - tx->n_half[X];
                int64_t khi = kc + tx->n_half[X];
                if (klo < dd->k0) klo = dd->k0;
                if (khi > dd->k0 + dd->n_bins - 1) khi = dd->k0 + dd->n_bins - 1;
                int32_t rlo = (int32_t)(klo - (kc - tx->n_half[X]));
                int32_t rn  = (int32_t)(khi - klo + 1);
                h_rlo[al] = rlo;

                double s = dd->sqrt_sn ? dd->sqrt_sn[sal] : d->sqrt_sn_known[X];
                double inv_s2 = 1.0 / (s * s);
                inv_s2_sum += inv_s2;
                double sw = sqrt(inv_s2 / wmean);
                h_sa[al] = (float)(inv_sqrt_n / sqrt(0.5 * dd->T_sft * s * s));
                h_aw[al] = (float)(a * sw);
                h_bw[al] = (float)(b * sw);

                memcpy(h_raw + (size_t)al * (size_t)tx->n_read[X],
                       dd->bins + (size_t)sal * (size_t)dd->n_bins + (size_t)(klo - dd->k0),
                       sizeof(vn_cf32) * (size_t)rn);
                bins_read += (uint64_t)rn;
            }
            double Sref = (double)ns_x / inv_s2_sum;
            tx->scale[X] = 1.0 / sqrt(0.5 * dd->T_sft * Sref);
        }
    }
    tx->bins_read = bins_read;
    tx->is_wls_fast = 1;
    tx->valid = 1;
    return VN_OK;
}

static vn_status g2b_run_prep_wls_from_dev(const g2b_tile_xfer_t *tx, const uint8_t *d_base,
                                           int slot_to_signal, vn_arena *arena, vn_bandseries *out,
                                           vn_counters *cnt, double *prep_ms_out) {
    double t0 = g2b_now_ns();
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    memset(out, 0, sizeof *out);

    const int n_out_det = tx->merged ? 1 : tx->n_det;
    const int n_chan = tx->merged ? 2 : 1;
    const int n_wrow = tx->merged ? 3 : 2;
    const size_t re_bytes = sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)tx->stride;
    const size_t w_bytes  = sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)tx->stride;
    const size_t v_bytes  = sizeof(uint64_t) * (size_t)n_out_det * (size_t)tx->n_words;

    /* Device-only sentinel keys: bandseries never leaves VRAM in eligible whole-tile GPU plans,
     * saving hundreds of MB of host VA under RLIMIT_AS and avoiding mmap/munmap overhead. */
    float *ore = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    float *oim = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    float *ow  = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    uint64_t *ov = (uint64_t *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    if (!ore || !oim || !ow || !ov) return VN_ENOMEM;

    void *d_ore = NULL, *d_oim = NULL, *d_ow = NULL, *d_ov = NULL;
    vn_status st = VN_OK;
    if ((st = vn_gpu_res_alloc_out(ore, re_bytes, &d_ore)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(oim, re_bytes, &d_oim)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(ow,  w_bytes,  &d_ow))  != VN_OK ||
        (st = vn_gpu_res_alloc_out(ov,  v_bytes,  &d_ov))  != VN_OK) {
        return st;
    }

    const float *d_wls = NULL;
    if ((st = g2b_ensure_wls(tx->ntap, tx->fmax_frac, stream, &d_wls)) != VN_OK) return st;

    /* Only release d_ext immediately (which syncs stream_compute) when VRAM is tight;
     * otherwise keep async pipelining 100% stall-free! */
    int release_big = 0;
    {
        size_t v_bud = vn_gpu_vram_budget();
        size_t v_used = vn_gpu_vram_used();
        size_t max_eb = 0;
        for (int X = 0; X < tx->n_det; X++) {
            size_t eb = (size_t)tx->n_sft[X] * (size_t)tx->n_ext[X] * sizeof(float2);
            if (eb > max_eb) max_eb = eb;
        }
        if (v_bud > 0 && max_eb > (64ULL << 20) && (v_used + max_eb) > (v_bud * 65) / 100) {
            release_big = 1;
        }
    }

    for (int X = 0; X < tx->n_det; X++) {
        const size_t ns = (size_t)tx->n_sft[X];
        const size_t nfft = (size_t)tx->n_fft[X];
        const size_t next = (size_t)tx->n_ext[X];
        const double fs_det = (double)tx->n_fft[X] / tx->T_sft[X];
        const double gain = sqrt(fs_det / tx->fs_out);

        const int64_t *d_kc  = (const int64_t *)(d_base + tx->off_kc[X]);
        const int32_t *d_rlo = (const int32_t *)(d_base + tx->off_rlo[X]);
        const float   *d_sa  = (const float *)(d_base + tx->off_sa[X]);
        const float   *d_aw  = (const float *)(d_base + tx->off_aw[X]);
        const float   *d_bw  = (const float *)(d_base + tx->off_bw[X]);
        const float2  *d_raw = (const float2 *)(d_base + tx->off_raw[X]);

        void *d_ext = NULL;
        if ((st = vn_gpu_scratch_get(1, ns * next * sizeof(float2), &d_ext)) != VN_OK) return st;

        const double *d_ts_x = g_pipe.d_ts[X] + tx->sft_off[X];
        dim3 blk1(256);
        dim3 grd1((unsigned)((nfft + 255) / 256), (unsigned)tx->n_sft[X]);
        k_g2b_sft_ingress<<<grd1, blk1, 0, stream>>>(
            d_raw, tx->n_read[X], d_rlo, d_kc, d_sa, d_ts_x,
            g_pipe.d_masks, (int32_t)g_pipe.cached_n_masks, X,
            tx->n_sft[X], tx->n_half[X], tx->n_fft[X], tx->n_ext[X], tx->T_sft[X], (cufftComplex *)d_ext,
            (int32_t)(tx->prep.mask_fill != 0 && g_pipe.cached_n_masks > 0), tx->prep.mask_fill_seed);

        /* Run strided in-place cuFFT inverse in bounded-workspace chunks (keeps cuFFT ws <= ~192 MiB!). */
        {
            int32_t max_fft_b = (int32_t)(g2b_max_fft_slab() / ((size_t)tx->n_fft[X] * sizeof(cufftComplex) + 1));
            if (max_fft_b < 1) max_fft_b = 1;
            if (max_fft_b > tx->n_sft[X]) max_fft_b = tx->n_sft[X];
            for (int32_t s0 = 0; s0 < tx->n_sft[X]; s0 += max_fft_b) {
                int32_t bs_cur = (s0 + max_fft_b <= tx->n_sft[X]) ? max_fft_b : (tx->n_sft[X] - s0);
                cufftHandle plan;
                if ((st = vn_gpu_cufft_plan_get_strided(tx->n_fft[X], bs_cur, tx->n_ext[X], CUFFT_INVERSE, &plan)) != VN_OK)
                    return st;
                cufftComplex *d_ext_inner = (cufftComplex *)d_ext + (size_t)s0 * (size_t)tx->n_ext[X] + G2B_PAD;
                cufftResult cr_ex = cufftExecC2C(plan, d_ext_inner, d_ext_inner, CUFFT_INVERSE);
                if (cr_ex != CUFFT_SUCCESS) return vn_gpu_report_cufft_err("gpu_exec/cufftExecC2C", (int)cr_ex);
            }
        }

        k_g2b_extend_halos<<<(unsigned)tx->n_sft[X], 128, 0, stream>>>(
            d_ts_x, d_kc, tx->n_sft[X], tx->n_fft[X], tx->n_ext[X], tx->T_sft[X], (float2 *)d_ext);

        g2b_timing_t gtt;
        gtt.delay  = g_pipe.d_dl[X];
        gtt.ddelay = g_pipe.d_ddl[X];
        gtt.n      = g_pipe.cached_tt_n[X];
        gtt.t0_gps = g_pipe.cached_tt_t0[X];
        gtt.dt     = g_pipe.cached_tt_dt[X];

        const int od = tx->merged ? 0 : X;
        float *d_xr = (float *)d_ore + (size_t)od * (size_t)n_chan * (size_t)tx->stride;
        float *d_xi = (float *)d_oim + (size_t)od * (size_t)n_chan * (size_t)tx->stride;
        float *d_wr = (float *)d_ow  + (size_t)od * (size_t)n_wrow * (size_t)tx->stride;
        uint64_t *d_vb = (uint64_t *)d_ov + (size_t)od * (size_t)tx->n_words;

        unsigned n_blk256 = (unsigned)((tx->stride + 255) / 256);
        if ((int64_t)n_blk256 * 4 < tx->n_words) n_blk256 = (unsigned)((tx->n_words + 3) / 4);
        k_g2b_wls_fused_d1<<<n_blk256, 256, 0, stream>>>(
            (const float2 *)d_ext, tx->n_fft[X], tx->n_ext[X], d_ts_x, d_kc, d_aw, d_bw,
            tx->n_sft[X], tx->T_sft[X], fs_det, gtt, d_wls, tx->ntap,
            tx->t0, tx->dt, tx->tref, tx->fc, tx->fd, tx->fdd, (float)gain, tx->n_samp, tx->stride,
            tx->merged, X, d_xr, d_xi, d_wr, d_vb);

        if (cnt) {
            vn_count(cnt, VN_U_SERIES_IN, (uint64_t)tx->n_sft[X] * (uint64_t)tx->n_fft[X]);
            vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)tx->n_samp);
            vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)tx->n_samp);
            vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)tx->n_samp / tx->prep.fs_over_band));
        }
    }
    if (cnt) vn_count(cnt, VN_U_SFT_BIN_READ, tx->bins_read);

    /* Signal that d_in[slot] is no longer read by stream_compute (can overlap next upload immediately!) */
    if (slot_to_signal >= 0 && g_pipe.events_init) {
        cudaEventRecord(g_pipe.ev_consumed[slot_to_signal], stream);
    }
    if (release_big) {
        vn_gpu_scratch_release_slot(1);
    }

    /* Register outputs as device-only resident (zero D2H copy!) */
    vn_gpu_res_commit_out(ore, re_bytes, d_ore, 0);
    vn_gpu_res_commit_out(oim, re_bytes, d_oim, 0);
    vn_gpu_res_commit_out(ow,  w_bytes,  d_ow,  0);
    vn_gpu_res_commit_out(ov,  v_bytes,  d_ov,  0);

    out->n_det = n_out_det;
    out->n_chan = n_chan;
    out->merged = tx->merged;
    out->n_samp = tx->n_samp;
    out->stride = tx->stride;
    out->t0_gps = tx->t0;
    out->dt = tx->dt;
    out->f_het = tx->fc;
    out->ref_time_gps = tx->tref;
    for (int X = 0; X < tx->n_det; X++) out->scale[X] = tx->scale[X];
    out->re = ore;
    out->im = oim;
    out->weight = ow;
    out->valid = ov;

    if (getenv("VN_GPU_STAGE_SYNC") && atoi(getenv("VN_GPU_STAGE_SYNC")) != 0) {
        cudaStreamSynchronize(stream);
    }
    double elapsed_ns = g2b_now_ns() - t0;
    if (cnt) cnt->ns[VN_P_RESAMPLE] += elapsed_ns;
    if (prep_ms_out) *prep_ms_out += elapsed_ns * 1e-6;
    return VN_OK;
}

/* Streamed per-detector 2-stream WLS prep for large tiles (e.g. b1e10, 1480 Hz) whose total SFTs exceed
 * G2B_MAX_PIN_SLOT: uploads each detector in <= 128 MiB pinned chunks on stream_xfer overlapping compute,
 * runs bounded-workspace strided cuFFT inverse, and keeps peak VRAM & VA low under 16 GB RLIMIT_AS. */
static vn_status g2b_run_prep_wls_perdet_streamed(const vn_plan *p, const vn_data *d, int64_t tile_id,
                                                  const vn_tile_geom *geom, const vn_prep_spec *prep,
                                                  int has_span, double span_lo, double span_hi,
                                                  vn_arena *arena, vn_bandseries *out, vn_counters *cnt,
                                                  vn_gpu_exec_stats *st_acc) {
    double t0 = g2b_now_ns();
    g2b_tile_xfer_t tx;
    size_t dummy_b = 0;
    vn_status st = g2b_pack_tile_wls(p, d, tile_id, geom, prep, has_span, span_lo, span_hi, &tx, NULL, &dummy_b);
    if (st != VN_OK) return st;

    cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
    memset(out, 0, sizeof *out);

    const int n_out_det = tx.merged ? 1 : tx.n_det;
    const int n_chan = tx.merged ? 2 : 1;
    const int n_wrow = tx.merged ? 3 : 2;
    const size_t re_bytes = sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)tx.stride;
    const size_t w_bytes  = sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)tx.stride;
    const size_t v_bytes  = sizeof(uint64_t) * (size_t)n_out_det * (size_t)tx.n_words;

    /* Device-only sentinel keys: bandseries never leaves VRAM in eligible whole-tile GPU plans,
     * saving hundreds of MB of host VA under RLIMIT_AS and avoiding mmap/munmap overhead. */
    float *ore = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    float *oim = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    float *ow  = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    uint64_t *ov = (uint64_t *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    if (!ore || !oim || !ow || !ov) return VN_ENOMEM;

    void *d_ore = NULL, *d_oim = NULL, *d_ow = NULL, *d_ov = NULL;
    if ((st = vn_gpu_res_alloc_out(ore, re_bytes, &d_ore)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(oim, re_bytes, &d_oim)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(ow,  w_bytes,  &d_ow))  != VN_OK ||
        (st = vn_gpu_res_alloc_out(ov,  v_bytes,  &d_ov))  != VN_OK) return st;

    const float *d_wls = NULL;
    if ((st = g2b_ensure_wls(tx.ntap, tx.fmax_frac, comp, &d_wls)) != VN_OK) return st;

    double wsum = 0.0;
    int64_t wcount = 0;
    for (int X = 0; X < tx.n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        const int64_t i0 = tx.sft_off[X], ns_x = tx.n_sft[X];
        for (int64_t al = 0; al < ns_x; al++) {
            double s = dd->sqrt_sn ? dd->sqrt_sn[i0 + al] : d->sqrt_sn_known[X];
            wsum += 1.0 / (s * s);
            wcount++;
        }
    }
    const double wmean = wsum / (double)wcount;
    uint64_t bins_read = 0;

    /* Per-detector layout offsets (each detector fits in <= 128 MiB pinned slot) */
    size_t o_kc[VN_MAX_DET], o_rlo[VN_MAX_DET], o_sa[VN_MAX_DET], o_aw[VN_MAX_DET], o_bw[VN_MAX_DET],
           o_raw[VN_MAX_DET], det_b[VN_MAX_DET];
    for (int X = 0; X < tx.n_det; X++) {
        const size_t ns = (size_t)tx.n_sft[X];
        o_kc[X]  = 0;
        o_rlo[X] = o_kc[X]  + VN_ROUND_UP(ns * sizeof(int64_t), 64);
        o_sa[X]  = o_rlo[X] + VN_ROUND_UP(ns * sizeof(int32_t), 64);
        o_aw[X]  = o_sa[X]  + VN_ROUND_UP(ns * sizeof(float), 64);
        o_bw[X]  = o_aw[X]  + VN_ROUND_UP(ns * sizeof(float), 64);
        o_raw[X] = o_bw[X]  + VN_ROUND_UP(ns * sizeof(float), 64);
        det_b[X] = o_raw[X] + VN_ROUND_UP(ns * (size_t)tx.n_read[X] * sizeof(float2), 64);
        if (det_b[X] > g2b_max_pin_slot() || (size_t)tx.n_sft[X] * (size_t)tx.n_ext[X] * sizeof(float2) > g2b_max_ext_bytes())
            return VN_ENOTIMPL;
    }

    /* Helper lambda-style block via local loop: pack detector `X` into slot `X & 1` and queue H2D on `xfer`. */
    auto pack_and_upload_det = [&](int X) -> vn_status {
        const vn_data_det *dd = &d->det[X];
        const size_t nfft = (size_t)tx.n_fft[X];
        const double inv_sqrt_n = 1.0 / sqrt((double)nfft);
        int slot = X & 1;
        if (g_pipe.slot_busy[slot]) {
            cudaEventSynchronize(g_pipe.ev_consumed[slot]);
            g_pipe.slot_busy[slot] = 0;
        }
        vn_status pst = g2b_ensure_slot(slot, det_b[X]);
        if (pst != VN_OK) return pst;

        uint8_t *pin = g_pipe.h_pin[slot];
        int64_t *h_kc  = (int64_t *)(pin + o_kc[X]);
        int32_t *h_rlo = (int32_t *)(pin + o_rlo[X]);
        float   *h_sa  = (float *)(pin + o_sa[X]);
        float   *h_aw  = (float *)(pin + o_aw[X]);
        float   *h_bw  = (float *)(pin + o_bw[X]);
        vn_cf32 *h_raw = (vn_cf32 *)(pin + o_raw[X]);

        double inv_s2_sum = 0.0;
        const int64_t i0 = tx.sft_off[X], ns_x = tx.n_sft[X];
        for (int64_t al = 0; al < ns_x; al++) {
            int64_t sal = i0 + al;
            double tm = dd->t_start[sal] + 0.5 * dd->T_sft, dl, ddl, a, b;
            vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
            double t = tm + dl - tx.tref;
            double ftr = tx.fc + tx.fd * t + 0.5 * tx.fdd * t * t;
            int64_t kc = (int64_t)llround(ftr * (1.0 + ddl) * dd->T_sft);
            if (kc - tx.n_half[X] < dd->k0 || kc + tx.n_half[X] >= dd->k0 + dd->n_bins) return VN_EINVAL;
            h_kc[al] = kc;
            int64_t klo = kc - tx.n_half[X];
            int64_t khi = kc + tx.n_half[X];
            if (klo < dd->k0) klo = dd->k0;
            if (khi > dd->k0 + dd->n_bins - 1) khi = dd->k0 + dd->n_bins - 1;
            int32_t rlo = (int32_t)(klo - (kc - tx.n_half[X]));
            int32_t rn  = (int32_t)(khi - klo + 1);
            h_rlo[al] = rlo;
            double s = dd->sqrt_sn ? dd->sqrt_sn[sal] : d->sqrt_sn_known[X];
            double inv_s2 = 1.0 / (s * s);
            inv_s2_sum += inv_s2;
            double sw = sqrt(inv_s2 / wmean);
            h_sa[al] = (float)(inv_sqrt_n / sqrt(0.5 * dd->T_sft * s * s));
            h_aw[al] = (float)(a * sw);
            h_bw[al] = (float)(b * sw);
            memcpy(h_raw + (size_t)al * (size_t)tx.n_read[X],
                   dd->bins + (size_t)sal * (size_t)dd->n_bins + (size_t)(klo - dd->k0),
                   sizeof(vn_cf32) * (size_t)rn);
            bins_read += (uint64_t)rn;
        }
        tx.scale[X] = 1.0 / sqrt(0.5 * dd->T_sft * ((double)ns_x / inv_s2_sum));

        cudaEventRecord(g_pipe.ev_h2d_start[slot], xfer);
        cudaError_t ce_h = cudaMemcpyAsync(g_pipe.d_in[slot], pin, det_b[X], cudaMemcpyHostToDevice, xfer);
        if (ce_h != cudaSuccess) return vn_gpu_report_cuda_err("gpu_exec/h2d_det", (int)ce_h, VN_EINTERNAL);
        cudaEventRecord(g_pipe.ev_h2d_end[slot], xfer);
        g_pipe.slot_busy[slot] = 1;
        if (st_acc) st_acc->h2d_bytes += (uint64_t)det_b[X];
        return VN_OK;
    };

    /* 2-Stream Per-Detector Overlap:
     * 1) Pack + launch det 0 H2D immediately on `xfer` (slot 0).
     * 2) WHILE det 0 DMA is in flight (~60 ms), pack det 1 into slot 1 on CPU (~10 ms, FREE!) and queue det 1 H2D
     *    on `xfer` directly behind det 0 so PCIe stays 100% saturated and det 1 H2D overlaps det 0 GPU compute! */
    if ((st = pack_and_upload_det(0)) != VN_OK) return st;
    if (tx.n_det >= 2) {
        if ((st = pack_and_upload_det(1)) != VN_OK) return st;
    }

    cudaEvent_t ev_comp_start[VN_MAX_DET], ev_comp_end[VN_MAX_DET];
    for (int X = 0; X < tx.n_det; X++) {
        cudaEventCreate(&ev_comp_start[X]);
        cudaEventCreate(&ev_comp_end[X]);
    }

    for (int X = 0; X < tx.n_det; X++) {
        const size_t ns = (size_t)tx.n_sft[X];
        const size_t nfft = (size_t)tx.n_fft[X];
        const size_t next = (size_t)tx.n_ext[X];
        const double fs_det = (double)tx.n_fft[X] / tx.T_sft[X];
        const double gain = sqrt(fs_det / tx.fs_out);
        const int slot = X & 1;

        /* Wait on GPU stream for det X's H2D (zero CPU stall!) */
        cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[slot], 0);
        cudaEventRecord(ev_comp_start[X], comp);

        const uint8_t *db = g_pipe.d_in[slot];
        void *d_ext = NULL;
        if ((st = vn_gpu_scratch_get(1, ns * next * sizeof(float2), &d_ext)) != VN_OK) {
            for (int j = 0; j < tx.n_det; j++) { cudaEventDestroy(ev_comp_start[j]); cudaEventDestroy(ev_comp_end[j]); }
            return st;
        }

        const double *d_ts_x = g_pipe.d_ts[X] + tx.sft_off[X];
        dim3 blk1(256);
        dim3 grd1((unsigned)((nfft + 255) / 256), (unsigned)tx.n_sft[X]);
        k_g2b_sft_ingress<<<grd1, blk1, 0, comp>>>(
            (const float2 *)(db + o_raw[X]), tx.n_read[X], (const int32_t *)(db + o_rlo[X]),
            (const int64_t *)(db + o_kc[X]), (const float *)(db + o_sa[X]), d_ts_x,
            g_pipe.d_masks, (int32_t)g_pipe.cached_n_masks, X,
            tx.n_sft[X], tx.n_half[X], tx.n_fft[X], tx.n_ext[X], tx.T_sft[X], (cufftComplex *)d_ext,
            (int32_t)(tx.prep.mask_fill != 0 && g_pipe.cached_n_masks > 0), tx.prep.mask_fill_seed);

        int32_t max_fft_b = (int32_t)(g2b_max_fft_slab() / ((size_t)tx.n_fft[X] * sizeof(cufftComplex) + 1));
        if (max_fft_b < 1) max_fft_b = 1;
        if (max_fft_b > tx.n_sft[X]) max_fft_b = tx.n_sft[X];
        for (int32_t s0 = 0; s0 < tx.n_sft[X]; s0 += max_fft_b) {
            int32_t bs_cur = (s0 + max_fft_b <= tx.n_sft[X]) ? max_fft_b : (tx.n_sft[X] - s0);
            cufftHandle plan;
            if ((st = vn_gpu_cufft_plan_get_strided(tx.n_fft[X], bs_cur, tx.n_ext[X], CUFFT_INVERSE, &plan)) != VN_OK) {
                for (int j = 0; j < tx.n_det; j++) { cudaEventDestroy(ev_comp_start[j]); cudaEventDestroy(ev_comp_end[j]); }
                return st;
            }
            cufftComplex *d_ext_inner = (cufftComplex *)d_ext + (size_t)s0 * (size_t)tx.n_ext[X] + G2B_PAD;
            cufftResult cr_ex = cufftExecC2C(plan, d_ext_inner, d_ext_inner, CUFFT_INVERSE);
            if (cr_ex != CUFFT_SUCCESS) {
                for (int j = 0; j < tx.n_det; j++) { cudaEventDestroy(ev_comp_start[j]); cudaEventDestroy(ev_comp_end[j]); }
                return vn_gpu_report_cufft_err("gpu_exec/det_cufftExecC2C", (int)cr_ex);
            }
        }

        k_g2b_extend_halos<<<(unsigned)tx.n_sft[X], 128, 0, comp>>>(
            d_ts_x, (const int64_t *)(db + o_kc[X]), tx.n_sft[X], tx.n_fft[X], tx.n_ext[X], tx.T_sft[X],
            (float2 *)d_ext);

        g2b_timing_t gtt;
        gtt.delay  = g_pipe.d_dl[X];
        gtt.ddelay = g_pipe.d_ddl[X];
        gtt.n      = g_pipe.cached_tt_n[X];
        gtt.t0_gps = g_pipe.cached_tt_t0[X];
        gtt.dt     = g_pipe.cached_tt_dt[X];

        const int od = tx.merged ? 0 : X;
        float *d_xr = (float *)d_ore + (size_t)od * (size_t)n_chan * (size_t)tx.stride;
        float *d_xi = (float *)d_oim + (size_t)od * (size_t)n_chan * (size_t)tx.stride;
        float *d_wr = (float *)d_ow  + (size_t)od * (size_t)n_wrow * (size_t)tx.stride;
        uint64_t *d_vb = (uint64_t *)d_ov + (size_t)od * (size_t)tx.n_words;

        unsigned n_blk256 = (unsigned)((tx.stride + 255) / 256);
        if ((int64_t)n_blk256 * 4 < tx.n_words) n_blk256 = (unsigned)((tx.n_words + 3) / 4);
        k_g2b_wls_fused_d1<<<n_blk256, 256, 0, comp>>>(
            (const float2 *)d_ext, tx.n_fft[X], tx.n_ext[X], d_ts_x, (const int64_t *)(db + o_kc[X]),
            (const float *)(db + o_aw[X]), (const float *)(db + o_bw[X]),
            tx.n_sft[X], tx.T_sft[X], fs_det, gtt, d_wls, tx.ntap,
            tx.t0, tx.dt, tx.tref, tx.fc, tx.fd, tx.fdd, (float)gain, tx.n_samp, tx.stride,
            tx.merged, X, d_xr, d_xi, d_wr, d_vb);
        cudaEventRecord(g_pipe.ev_consumed[slot], comp);
        cudaEventRecord(ev_comp_end[X], comp);

        if (cnt) {
            vn_count(cnt, VN_U_SERIES_IN, (uint64_t)tx.n_sft[X] * (uint64_t)tx.n_fft[X]);
            vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)tx.n_samp);
            vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)tx.n_samp);
            vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)tx.n_samp / tx.prep.fs_over_band));
        }

        /* For n_det >= 3, prefetch detector X+2 into slot once X finishes reading slot */
        if (X + 2 < tx.n_det) {
            if ((st = pack_and_upload_det(X + 2)) != VN_OK) {
                for (int j = 0; j < tx.n_det; j++) { cudaEventDestroy(ev_comp_start[j]); cudaEventDestroy(ev_comp_end[j]); }
                return st;
            }
        }
    }
    if (cnt) vn_count(cnt, VN_U_SFT_BIN_READ, bins_read);

    /* Release large temporary d_ext and d_in slots before large downstream spectra allocate */
    cudaStreamSynchronize(comp);
    if (st_acc) {
        /* Measure exact raw DMA time and true non-overlapped exposed transfer time from CUDA events */
        for (int X = 0; X < tx.n_det; X++) {
            float dma_ms = 0.0f;
            if (X < 2 && cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[X & 1], g_pipe.ev_h2d_end[X & 1]) == cudaSuccess) {
                st_acc->h2d_ms += (double)dma_ms;
                if (X == 0) {
                    st_acc->exposed_xfer_ms += (double)dma_ms;
                } else {
                    /* Exposed wait for det X is gap between prev det compute end and det X compute start */
                    float gap_ms = 0.0f;
                    if (cudaEventElapsedTime(&gap_ms, ev_comp_end[X - 1], ev_comp_start[X]) == cudaSuccess && gap_ms > 0.0f) {
                        st_acc->exposed_xfer_ms += (double)gap_ms;
                    }
                }
            }
        }
    }
    for (int X = 0; X < tx.n_det; X++) {
        cudaEventDestroy(ev_comp_start[X]);
        cudaEventDestroy(ev_comp_end[X]);
    }
    /* Release large temporary d_ext and d_in slots only when VRAM is tight; on >= 12 GiB GPUs
     * keep them warm across tiles to avoid 150+ ms/tile cudaHostAlloc/cudaFreeHost driver thrashing! */
    {
        size_t v_bud = vn_gpu_vram_budget();
        size_t v_used = vn_gpu_vram_used();
        if (v_bud < (12ULL << 30) || (v_bud > 0 && v_used > (v_bud * 65) / 100)) {
            vn_gpu_scratch_release_slot(1);
            g2b_release_slot_buffers(0);
        }
    }

    vn_gpu_res_commit_out(ore, re_bytes, d_ore, 0);
    vn_gpu_res_commit_out(oim, re_bytes, d_oim, 0);
    vn_gpu_res_commit_out(ow,  w_bytes,  d_ow,  0);
    vn_gpu_res_commit_out(ov,  v_bytes,  d_ov,  0);

    out->n_det = n_out_det;
    out->n_chan = n_chan;
    out->merged = tx.merged;
    out->n_samp = tx.n_samp;
    out->stride = tx.stride;
    out->t0_gps = tx.t0;
    out->dt = tx.dt;
    out->f_het = tx.fc;
    out->ref_time_gps = tx.tref;
    for (int X = 0; X < tx.n_det; X++) out->scale[X] = tx.scale[X];
    out->re = ore;
    out->im = oim;
    out->weight = ow;
    out->valid = ov;

    double elapsed_ns = g2b_now_ns() - t0;
    if (cnt) cnt->ns[VN_P_RESAMPLE] += elapsed_ns;
    if (st_acc) st_acc->prep_ms += elapsed_ns * 1e-6;
    return VN_OK;
}

/* SFT-window-chunked 2-stream streaming WLS prep for arbitrary T_read (up to 1+ year, b1e16..b1e25):
 * Processes each detector in chunks of SFTs with 1-SFT neighbor halo overlap, overlapping chunk (c+1)
 * pinned H2D on stream_xfer with chunk c ingress + cuFFT + halos + fused WLS on stream_compute.
 * Caps d_ext <= 96 MiB and pinned host/dev staging <= 48 MiB regardless of T_read! */
static vn_status g2b_run_prep_wls_chunked_streamed(const vn_plan *p, const vn_data *d, int64_t tile_id,
                                                   const vn_tile_geom *geom, const vn_prep_spec *prep,
                                                   int has_span, double span_lo, double span_hi,
                                                   vn_arena *arena, vn_bandseries *out, vn_counters *cnt,
                                                   vn_gpu_exec_stats *st_acc) {
    double t0 = g2b_now_ns();
    g2b_tile_xfer_t tx;
    size_t dummy_b = 0;
    vn_status st = g2b_pack_tile_wls(p, d, tile_id, geom, prep, has_span, span_lo, span_hi, &tx, NULL, &dummy_b);
    if (st != VN_OK) return st;

    cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
    memset(out, 0, sizeof *out);

    const int n_out_det = tx.merged ? 1 : tx.n_det;
    const int n_chan = tx.merged ? 2 : 1;
    const int n_wrow = tx.merged ? 3 : 2;
    const size_t re_bytes = sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)tx.stride;
    const size_t w_bytes  = sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)tx.stride;
    const size_t v_bytes  = sizeof(uint64_t) * (size_t)n_out_det * (size_t)tx.n_words;

    float *ore = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    float *oim = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    float *ow  = (float *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    uint64_t *ov = (uint64_t *)vn_arena_alloc(arena, 64u, VN_ALIGN);
    if (!ore || !oim || !ow || !ov) return VN_ENOMEM;

    void *d_ore = NULL, *d_oim = NULL, *d_ow = NULL, *d_ov = NULL;
    if ((st = vn_gpu_res_alloc_out(ore, re_bytes, &d_ore)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(oim, re_bytes, &d_oim)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(ow,  w_bytes,  &d_ow))  != VN_OK ||
        (st = vn_gpu_res_alloc_out(ov,  v_bytes,  &d_ov))  != VN_OK) return st;

    /* Pre-zero output buffers once on compute stream so disjoint SFT chunks can accumulate cleanly. */
    cudaMemsetAsync(d_ore, 0, re_bytes, comp);
    cudaMemsetAsync(d_oim, 0, re_bytes, comp);
    cudaMemsetAsync(d_ow,  0, w_bytes,  comp);
    cudaMemsetAsync(d_ov,  0, v_bytes,  comp);

    const float *d_wls = NULL;
    if ((st = g2b_ensure_wls(tx.ntap, tx.fmax_frac, comp, &d_wls)) != VN_OK) return st;

    const int use_cache = (!tx.has_span && g_pipe.h_sft_valid && g_pipe.cached_n_det == d->n_det &&
                           d->n_det > 0 && d->det[0].n_sft > 0 && g_pipe.cached_t0_0 == d->det[0].t_start[0]);
    const double wmean = tx.wsum / (double)tx.wcount;
    uint64_t bins_read = 0;

    for (int X = 0; X < tx.n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        const int64_t i0 = tx.sft_off[X];
        const int32_t n_sft = tx.n_sft[X];
        const size_t nfft = (size_t)tx.n_fft[X];
        const size_t next = (size_t)tx.n_ext[X];
        const double inv_sqrt_n = 1.0 / sqrt((double)nfft);
        const double fs_det = (double)tx.n_fft[X] / tx.T_sft[X];
        const double gain = sqrt(fs_det / tx.fs_out);
        const double *d_ts_x = g_pipe.d_ts[X] + i0;

        /* Choose chunk_sft so d_ext <= 96 MiB and pinned upload slot <= 48 MiB. */
        size_t bytes_per_sft_ext = next * sizeof(float2);
        size_t bytes_per_sft_up  = (size_t)tx.n_read[X] * sizeof(float2) + 64u;
        int32_t c_ext = (int32_t)((96ULL << 20) / (bytes_per_sft_ext ? bytes_per_sft_ext : 1u));
        int32_t c_up  = (int32_t)((48ULL << 20) / (bytes_per_sft_up ? bytes_per_sft_up : 1u));
        int32_t chunk_sft = (c_ext < c_up) ? c_ext : c_up;
        if (chunk_sft > 2) chunk_sft -= 2; /* leave room for 2 halo SFTs */
        if (chunk_sft < 16) chunk_sft = 16;
        if (chunk_sft > n_sft) chunk_sft = n_sft;

        /* Precompute detector scale */
        if (use_cache) {
            tx.scale[X] = g_pipe.h_sft_scale[X];
        } else {
            double inv_s2_sum = 0.0;
            for (int64_t al = 0; al < n_sft; al++) {
                int64_t sal = i0 + al;
                double s = dd->sqrt_sn ? dd->sqrt_sn[sal] : d->sqrt_sn_known[X];
                inv_s2_sum += 1.0 / (s * s);
            }
            tx.scale[X] = 1.0 / sqrt(0.5 * dd->T_sft * ((double)n_sft / inv_s2_sum));
        }

        const int32_t n_chunks = (n_sft + chunk_sft - 1) / chunk_sft;
        typedef struct {
            int32_t s0, s1, h0, h1, n_loc;
            size_t o_kc, o_rlo, o_sa, o_aw, o_bw, o_raw, total_b;
        } chunk_desc_t;

        auto pack_upload_chunk = [&](int32_t ci, int slot, chunk_desc_t *cd) -> vn_status {
            cd->s0 = ci * chunk_sft;
            cd->s1 = (cd->s0 + chunk_sft < n_sft) ? (cd->s0 + chunk_sft) : n_sft;
            cd->h0 = (cd->s0 > 0) ? (cd->s0 - 1) : 0;
            cd->h1 = (cd->s1 < n_sft) ? (cd->s1 + 1) : n_sft;
            cd->n_loc = cd->h1 - cd->h0;
            size_t nl = (size_t)cd->n_loc;
            cd->o_kc  = 0;
            cd->o_rlo = cd->o_kc  + VN_ROUND_UP(nl * sizeof(int64_t), 64);
            cd->o_sa  = cd->o_rlo + VN_ROUND_UP(nl * sizeof(int32_t), 64);
            cd->o_aw  = cd->o_sa  + VN_ROUND_UP(nl * sizeof(float), 64);
            cd->o_bw  = cd->o_aw  + VN_ROUND_UP(nl * sizeof(float), 64);
            cd->o_raw = cd->o_bw  + VN_ROUND_UP(nl * sizeof(float), 64);
            cd->total_b = cd->o_raw + VN_ROUND_UP(nl * (size_t)tx.n_read[X] * sizeof(float2), 64);

            if (g_pipe.slot_busy[slot]) {
                cudaEventSynchronize(g_pipe.ev_consumed[slot]);
                g_pipe.slot_busy[slot] = 0;
            }
            vn_status pst = g2b_ensure_slot(slot, cd->total_b);
            if (pst != VN_OK) return pst;

            uint8_t *pin = g_pipe.h_pin[slot];
            int64_t *h_kc  = (int64_t *)(pin + cd->o_kc);
            int32_t *h_rlo = (int32_t *)(pin + cd->o_rlo);
            float   *h_sa  = (float *)(pin + cd->o_sa);
            float   *h_aw  = (float *)(pin + cd->o_aw);
            float   *h_bw  = (float *)(pin + cd->o_bw);
            vn_cf32 *h_raw = (vn_cf32 *)(pin + cd->o_raw);
            const int64_t n_half = tx.n_half[X];
            const int64_t n_read = tx.n_read[X];
            const int64_t dk0 = dd->k0;
            const int64_t dnb = dd->n_bins;
            const int64_t dhi = dk0 + dnb - 1;

            if (use_cache) {
                const double *tm_ssb = g_pipe.h_sft_tm_ssb[X];
                const double *opddl  = g_pipe.h_sft_opddl[X];
                const float  *sa_b   = g_pipe.h_sft_sa_base[X];
                const float inv_snf  = (float)inv_sqrt_n;
                memcpy(h_aw, g_pipe.h_sft_aw[X] + cd->h0, nl * sizeof(float));
                memcpy(h_bw, g_pipe.h_sft_bw[X] + cd->h0, nl * sizeof(float));
                for (int32_t li = 0; li < cd->n_loc; li++) {
                    int64_t al = (int64_t)(cd->h0 + li);
                    double t = tm_ssb[al] - tx.tref;
                    double ftr = tx.fc + (tx.fd + 0.5 * tx.fdd * t) * t;
                    int64_t kc = (int64_t)llround(ftr * opddl[al]);
                    if (kc - n_half < dk0 || kc + n_half >= dk0 + dnb) return VN_EINVAL;
                    h_kc[li] = kc;
                    int64_t klo = kc - n_half, khi = kc + n_half;
                    if (klo < dk0) klo = dk0;
                    if (khi > dhi) khi = dhi;
                    h_rlo[li] = (int32_t)(klo - (kc - n_half));
                    int32_t rn = (int32_t)(khi - klo + 1);
                    h_sa[li] = inv_snf * sa_b[al];
                    memcpy(h_raw + (size_t)li * (size_t)n_read,
                           dd->bins + (size_t)al * (size_t)dnb + (size_t)(klo - dk0),
                           sizeof(vn_cf32) * (size_t)rn);
                    if (al >= cd->s0 && al < cd->s1) bins_read += (uint64_t)rn;
                }
            } else {
                for (int32_t li = 0; li < cd->n_loc; li++) {
                    int64_t al = (int64_t)(cd->h0 + li);
                    int64_t sal = i0 + al;
                    double tm = dd->t_start[sal] + 0.5 * dd->T_sft, dl, ddl, a, b;
                    vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
                    double t = tm + dl - tx.tref;
                    double ftr = tx.fc + tx.fd * t + 0.5 * tx.fdd * t * t;
                    int64_t kc = (int64_t)llround(ftr * (1.0 + ddl) * dd->T_sft);
                    if (kc - n_half < dk0 || kc + n_half >= dk0 + dnb) return VN_EINVAL;
                    h_kc[li] = kc;
                    int64_t klo = kc - n_half, khi = kc + n_half;
                    if (klo < dk0) klo = dk0;
                    if (khi > dhi) khi = dhi;
                    h_rlo[li] = (int32_t)(klo - (kc - n_half));
                    int32_t rn = (int32_t)(khi - klo + 1);
                    double s = dd->sqrt_sn ? dd->sqrt_sn[sal] : d->sqrt_sn_known[X];
                    double sw = sqrt((1.0 / (s * s)) / wmean);
                    h_sa[li] = (float)(inv_sqrt_n / sqrt(0.5 * dd->T_sft * s * s));
                    h_aw[li] = (float)(a * sw);
                    h_bw[li] = (float)(b * sw);
                    memcpy(h_raw + (size_t)li * (size_t)n_read,
                           dd->bins + (size_t)sal * (size_t)dnb + (size_t)(klo - dk0),
                           sizeof(vn_cf32) * (size_t)rn);
                    if (al >= cd->s0 && al < cd->s1) bins_read += (uint64_t)rn;
                }
            }

            cudaEventRecord(g_pipe.ev_h2d_start[slot], xfer);
            cudaError_t ce_h = cudaMemcpyAsync(g_pipe.d_in[slot], pin, cd->total_b, cudaMemcpyHostToDevice, xfer);
            if (ce_h != cudaSuccess) return vn_gpu_report_cuda_err("gpu_exec/h2d_chunk", (int)ce_h, VN_EINTERNAL);
            cudaEventRecord(g_pipe.ev_h2d_end[slot], xfer);
            g_pipe.slot_busy[slot] = 1;
            if (st_acc) st_acc->h2d_bytes += (uint64_t)cd->total_b;
            return VN_OK;
        };

        g2b_timing_t gtt;
        gtt.delay  = g_pipe.d_dl[X];
        gtt.ddelay = g_pipe.d_ddl[X];
        gtt.n      = g_pipe.cached_tt_n[X];
        gtt.t0_gps = g_pipe.cached_tt_t0[X];
        gtt.dt     = g_pipe.cached_tt_dt[X];

        const int od = tx.merged ? 0 : X;
        float *d_xr = (float *)d_ore + (size_t)od * (size_t)n_chan * (size_t)tx.stride;
        float *d_xi = (float *)d_oim + (size_t)od * (size_t)n_chan * (size_t)tx.stride;
        float *d_wr = (float *)d_ow  + (size_t)od * (size_t)n_wrow * (size_t)tx.stride;
        uint64_t *d_vb = (uint64_t *)d_ov + (size_t)od * (size_t)tx.n_words;

        chunk_desc_t cds[2];
        if ((st = pack_upload_chunk(0, 0, &cds[0])) != VN_OK) return st;

        for (int32_t ci = 0; ci < n_chunks; ci++) {
            int slot = ci & 1;
            int nxt_slot = slot ^ 1;
            const chunk_desc_t &cd = cds[slot];

            /* Wait on GPU compute stream for chunk ci H2D */
            double wait0 = g2b_now_ns();
            int h2d_ready = (cudaEventQuery(g_pipe.ev_h2d_end[slot]) == cudaSuccess);
            cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[slot], 0);
            if (!h2d_ready) {
                cudaEventSynchronize(g_pipe.ev_h2d_end[slot]);
                if (st_acc) st_acc->exposed_xfer_ms += (g2b_now_ns() - wait0) * 1e-6;
            }
            {
                float dma_ms = 0.0f;
                if (cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[slot], g_pipe.ev_h2d_end[slot]) == cudaSuccess &&
                    st_acc) {
                    st_acc->h2d_ms += (double)dma_ms;
                }
            }

            /* Overlap next chunk's pack + H2D on xfer stream while compute runs current chunk! */
            if (ci + 1 < n_chunks) {
                if ((st = pack_upload_chunk(ci + 1, nxt_slot, &cds[nxt_slot])) != VN_OK) return st;
            }

            const uint8_t *db = g_pipe.d_in[slot];
            void *d_ext = NULL;
            if ((st = vn_gpu_scratch_get(1, (size_t)cd.n_loc * next * sizeof(float2), &d_ext)) != VN_OK) return st;

            dim3 blk1(256);
            dim3 grd1((unsigned)((nfft + 255) / 256), (unsigned)cd.n_loc);
            k_g2b_sft_ingress<<<grd1, blk1, 0, comp>>>(
                (const float2 *)(db + cd.o_raw), tx.n_read[X], (const int32_t *)(db + cd.o_rlo),
                (const int64_t *)(db + cd.o_kc), (const float *)(db + cd.o_sa), d_ts_x + cd.h0,
                g_pipe.d_masks, (int32_t)g_pipe.cached_n_masks, X,
                cd.n_loc, tx.n_half[X], tx.n_fft[X], tx.n_ext[X], tx.T_sft[X], (cufftComplex *)d_ext,
            (int32_t)(tx.prep.mask_fill != 0 && g_pipe.cached_n_masks > 0), tx.prep.mask_fill_seed);

            int32_t max_fft_b = (int32_t)(g2b_max_fft_slab() / ((size_t)tx.n_fft[X] * sizeof(cufftComplex) + 1));
            if (max_fft_b < 1) max_fft_b = 1;
            if (max_fft_b > cd.n_loc) max_fft_b = cd.n_loc;
            for (int32_t l0 = 0; l0 < cd.n_loc; l0 += max_fft_b) {
                int32_t bs_cur = (l0 + max_fft_b <= cd.n_loc) ? max_fft_b : (cd.n_loc - l0);
                cufftHandle plan;
                if ((st = vn_gpu_cufft_plan_get_strided(tx.n_fft[X], bs_cur, tx.n_ext[X], CUFFT_INVERSE, &plan)) != VN_OK)
                    return st;
                cufftComplex *d_ext_inner = (cufftComplex *)d_ext + (size_t)l0 * (size_t)tx.n_ext[X] + G2B_PAD;
                cufftResult cr_ex = cufftExecC2C(plan, d_ext_inner, d_ext_inner, CUFFT_INVERSE);
                if (cr_ex != CUFFT_SUCCESS) return vn_gpu_report_cufft_err("gpu_exec/chunk_cufftExecC2C", (int)cr_ex);
            }

            k_g2b_extend_halos<<<(unsigned)cd.n_loc, 128, 0, comp>>>(
                d_ts_x + cd.h0, (const int64_t *)(db + cd.o_kc), cd.n_loc,
                tx.n_fft[X], tx.n_ext[X], tx.T_sft[X], (float2 *)d_ext);

            /* Conservative SSB sample range [j_lo, j_hi) covering SFTs [cd.s0, cd.s1) (+-1200 s > Roemer delay). */
            double tau_lo_c = dd->t_start[i0 + cd.s0] - 1200.0;
            double tau_hi_c = dd->t_start[i0 + cd.s1 - 1] + dd->T_sft + 1200.0;
            int64_t j_lo = (int64_t)floor((tau_lo_c - tx.t0) / tx.dt);
            int64_t j_hi = (int64_t)ceil((tau_hi_c - tx.t0) / tx.dt) + 1;
            if (j_lo < 0) j_lo = 0;
            if (j_hi > tx.n_samp) j_hi = tx.n_samp;
            j_lo &= ~255LL;
            if (j_hi > j_lo) {
                unsigned n_blk256 = (unsigned)(((j_hi - j_lo) + 255) / 256);
                k_g2b_wls_fused_d1_chunk<<<n_blk256, 256, 0, comp>>>(
                    (const float2 *)d_ext, tx.n_fft[X], tx.n_ext[X],
                    d_ts_x, n_sft, cd.s0, cd.s1, cd.h0,
                    (const int64_t *)(db + cd.o_kc), (const float *)(db + cd.o_aw), (const float *)(db + cd.o_bw),
                    tx.T_sft[X], fs_det, gtt, d_wls, tx.ntap,
                    tx.t0, tx.dt, tx.tref, tx.fc, tx.fd, tx.fdd, (float)gain,
                    j_lo, j_hi, tx.n_samp, tx.stride, tx.merged, X, d_xr, d_xi, d_wr, d_vb);
            }
            cudaEventRecord(g_pipe.ev_consumed[slot], comp);
        }

        if (cnt) {
            vn_count(cnt, VN_U_SERIES_IN, (uint64_t)tx.n_sft[X] * (uint64_t)tx.n_fft[X]);
            vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)tx.n_samp);
            vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)tx.n_samp);
            vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)tx.n_samp / tx.prep.fs_over_band));
        }
    }
    if (cnt) vn_count(cnt, VN_U_SFT_BIN_READ, bins_read);

    cudaStreamSynchronize(comp);
    /* Release large temporary d_ext and d_in slots only when VRAM is tight; on >= 12 GiB GPUs
     * keep them warm across tiles to avoid 150+ ms/tile cudaHostAlloc/cudaFreeHost driver thrashing! */
    {
        size_t v_bud = vn_gpu_vram_budget();
        size_t v_used = vn_gpu_vram_used();
        if (v_bud < (12ULL << 30) || (v_bud > 0 && v_used > (v_bud * 65) / 100)) {
            vn_gpu_scratch_release_slot(1);
            g2b_release_slot_buffers(0);
        }
    }

    vn_gpu_res_commit_out(ore, re_bytes, d_ore, 0);
    vn_gpu_res_commit_out(oim, re_bytes, d_oim, 0);
    vn_gpu_res_commit_out(ow,  w_bytes,  d_ow,  0);
    vn_gpu_res_commit_out(ov,  v_bytes,  d_ov,  0);

    out->n_det = n_out_det;
    out->n_chan = n_chan;
    out->merged = tx.merged;
    out->n_samp = tx.n_samp;
    out->stride = tx.stride;
    out->t0_gps = tx.t0;
    out->dt = tx.dt;
    out->f_het = tx.fc;
    out->ref_time_gps = tx.tref;
    for (int X = 0; X < tx.n_det; X++) out->scale[X] = tx.scale[X];
    out->re = ore;
    out->im = oim;
    out->weight = ow;
    out->valid = ov;

    double elapsed_ns = g2b_now_ns() - t0;
    if (cnt) cnt->ns[VN_P_RESAMPLE] += elapsed_ns;
    if (st_acc) st_acc->prep_ms += elapsed_ns * 1e-6;
    return VN_OK;
}

/* Upload a CPU-prepared bandseries (e.g. T0 sinc_ref) ONCE per tile via pinned stream_xfer into device-only res[]. */
static vn_status g2b_upload_host_bandseries_once(const vn_bandseries *bs, int slot,
                                                 uint64_t *h2d_bytes_acc, double *h2d_ms_acc) {
    if (!bs || !bs->re || !bs->im) return VN_EINVAL;
    cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();

    const size_t re_bytes = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    const size_t w_rows   = bs->merged ? 3u : (size_t)bs->n_det * 2u;
    const size_t w_bytes  = bs->weight ? (sizeof(float) * w_rows * (size_t)bs->stride) : 0;
    const size_t n_words  = (size_t)((bs->n_samp + 63) / 64);
    const size_t v_bytes  = bs->valid ? (sizeof(uint64_t) * (size_t)bs->n_det * n_words) : 0;

    void *d_re = NULL, *d_im = NULL, *d_w = NULL, *d_v = NULL;
    vn_status st = VN_OK;
    if ((st = vn_gpu_res_alloc_out(bs->re, re_bytes, &d_re)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(bs->im, re_bytes, &d_im)) != VN_OK) return st;
    if (w_bytes && (st = vn_gpu_res_alloc_out(bs->weight, w_bytes, &d_w)) != VN_OK) return st;
    if (v_bytes && (st = vn_gpu_res_alloc_out(bs->valid,  v_bytes, &d_v)) != VN_OK) return st;

    size_t tot = VN_ROUND_UP(re_bytes, 64) * 2 + VN_ROUND_UP(w_bytes, 64) + VN_ROUND_UP(v_bytes, 64);
    int use_pin = (slot >= 0 && tot <= g2b_max_pin_slot() && g2b_ensure_slot(slot, tot) == VN_OK);

    if (slot >= 0 && g_pipe.events_init) cudaEventRecord(g_pipe.ev_h2d_start[slot], xfer);
    if (use_pin) {
        size_t o = 0;
        uint8_t *p0 = g_pipe.h_pin[slot];
        memcpy(p0 + o, bs->re, re_bytes);
        cudaMemcpyAsync(d_re, p0 + o, re_bytes, cudaMemcpyHostToDevice, xfer);
        o += VN_ROUND_UP(re_bytes, 64);
        memcpy(p0 + o, bs->im, re_bytes);
        cudaMemcpyAsync(d_im, p0 + o, re_bytes, cudaMemcpyHostToDevice, xfer);
        o += VN_ROUND_UP(re_bytes, 64);
        if (w_bytes) {
            memcpy(p0 + o, bs->weight, w_bytes);
            cudaMemcpyAsync(d_w, p0 + o, w_bytes, cudaMemcpyHostToDevice, xfer);
            o += VN_ROUND_UP(w_bytes, 64);
        }
        if (v_bytes) {
            memcpy(p0 + o, bs->valid, v_bytes);
            cudaMemcpyAsync(d_v, p0 + o, v_bytes, cudaMemcpyHostToDevice, xfer);
        }
    } else {
        cudaMemcpyAsync(d_re, bs->re, re_bytes, cudaMemcpyHostToDevice, xfer);
        cudaMemcpyAsync(d_im, bs->im, re_bytes, cudaMemcpyHostToDevice, xfer);
        if (w_bytes) cudaMemcpyAsync(d_w, bs->weight, w_bytes, cudaMemcpyHostToDevice, xfer);
        if (v_bytes) cudaMemcpyAsync(d_v, bs->valid,  v_bytes, cudaMemcpyHostToDevice, xfer);
    }
    if (slot >= 0 && g_pipe.events_init) {
        cudaEventRecord(g_pipe.ev_h2d_end[slot], xfer);
        cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[slot], 0);
        cudaEventSynchronize(g_pipe.ev_h2d_end[slot]);
        float ms = 0.0f;
        if (cudaEventElapsedTime(&ms, g_pipe.ev_h2d_start[slot], g_pipe.ev_h2d_end[slot]) == cudaSuccess && h2d_ms_acc) {
            *h2d_ms_acc += (double)ms;
        }
    } else {
        double t_u0 = g2b_now_ns();
        cudaStreamSynchronize(xfer);
        if (h2d_ms_acc) *h2d_ms_acc += (g2b_now_ns() - t_u0) * 1e-6;
    }
    if (h2d_bytes_acc) *h2d_bytes_acc += (uint64_t)(2 * re_bytes + w_bytes + v_bytes);

    /* Mark as device-only valid so every downstream spectra call gets a zero-copy VRAM hit! */
    vn_gpu_res_commit_out(bs->re, re_bytes, d_re, 0);
    vn_gpu_res_commit_out(bs->im, re_bytes, d_im, 0);
    if (w_bytes) vn_gpu_res_commit_out(bs->weight, w_bytes, d_w, 0);
    if (v_bytes) vn_gpu_res_commit_out(bs->valid,  v_bytes, d_v, 0);
    return VN_OK;
}

static void g2b_evict_bandseries(const vn_bandseries *bs, int32_t *evict_cnt) {
    if (!bs) return;
    if (bs->re)     vn_gpu_res_invalidate(bs->re);
    if (bs->im)     vn_gpu_res_invalidate(bs->im);
    if (bs->weight) vn_gpu_res_invalidate(bs->weight);
    if (bs->valid)  vn_gpu_res_invalidate(bs->valid);
    if (evict_cnt) (*evict_cnt)++;
}

/* Prepare a span-sliced band series [span_lo, span_hi] on GPU (for base_sliced or read_factor > 1 zoom re-prep).
 * Uses pipelined GPU WLS when eligible and no multi-tile prefetch slot is busy; otherwise falls back cleanly to
 * vn_x_prep_bandseries_span + direct async host->device upload without touching active prefetch slots. */
static vn_status g2b_prep_bandseries_span_gpu(const vn_plan *p, const vn_data *d, int64_t tile_id,
                                              const vn_tile_geom *geom, const vn_prep_spec *prep, const char *dsha,
                                              double span_lo, double span_hi, int span_mode, int wls_eligible,
                                              vn_arena *arena, vn_bandseries *out, vn_counters *cnt,
                                              vn_gpu_exec_stats *st_acc) {
    /* span_mode 1: clamp to the data's SSB span (zoom / base_sliced 1); 2: base band series extended to the plan
     * window (base_sliced 2; vn_x_prep_bandseries_span_mode 1) */
    if (span_mode != 2) span_mode = 1;
    vn_status st = VN_ENOTIMPL;
    if (wls_eligible && !g_pipe.slot_busy[0] && !g_pipe.slot_busy[1]) {
        st = g2b_ensure_static_data(d, dsha, (cudaStream_t)vn_gpu_stream_xfer(),
                                    st_acc ? &st_acc->h2d_bytes : NULL, st_acc ? &st_acc->h2d_ms : NULL);
        if (st == VN_OK) {
            g2b_tile_xfer_t tx;
            size_t need_b = 0;
            st = g2b_pack_tile_wls(p, d, tile_id, geom, prep, span_mode, span_lo, span_hi, &tx, NULL, &need_b);
            int ext_ok = 1;
            if (st == VN_OK) {
                for (int X = 0; X < tx.n_det; X++) {
                    if ((size_t)tx.n_sft[X] * (size_t)tx.n_ext[X] * sizeof(float2) > g2b_max_ext_bytes()) ext_ok = 0;
                }
            }
            if (st == VN_OK && ext_ok && need_b <= g2b_max_pin_slot() && g2b_ensure_slot(0, need_b) == VN_OK &&
                g2b_pack_tile_wls_fill(d, &tx, g_pipe.h_pin[0]) == VN_OK) {
                cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
                cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
                cudaEventRecord(g_pipe.ev_h2d_start[0], xfer);
                cudaMemcpyAsync(g_pipe.d_in[0], g_pipe.h_pin[0], need_b, cudaMemcpyHostToDevice, xfer);
                cudaEventRecord(g_pipe.ev_h2d_end[0], xfer);
                cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[0], 0);
                if (st_acc) st_acc->h2d_bytes += (uint64_t)need_b;
                st = g2b_run_prep_wls_from_dev(&tx, g_pipe.d_in[0], 0, arena, out, cnt,
                                               st_acc ? &st_acc->prep_ms : NULL);
                cudaEventSynchronize(g_pipe.ev_h2d_end[0]);
                float dma_ms = 0.0f;
                if (st_acc && cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[0], g_pipe.ev_h2d_end[0]) == cudaSuccess) {
                    st_acc->h2d_ms += (double)dma_ms;
                    st_acc->exposed_xfer_ms += (double)dma_ms;
                }
                if (need_b > (64ULL << 20) && vn_gpu_vram_budget() < (12ULL << 30)) {
                    cudaEventSynchronize(g_pipe.ev_consumed[0]);
                    vn_gpu_free(g_pipe.d_in[0], g_pipe.d_in_cap[0]);
                    g_pipe.d_in[0] = NULL;
                    g_pipe.d_in_cap[0] = 0;
                }
                if (st == VN_OK) return VN_OK;
            } else if (st == VN_OK) {
                st = g2b_run_prep_wls_perdet_streamed(p, d, tile_id, geom, prep, span_mode, span_lo, span_hi,
                                                      arena, out, cnt, st_acc);
                if (st == VN_ENOTIMPL) {
                    st = g2b_run_prep_wls_chunked_streamed(p, d, tile_id, geom, prep, span_mode, span_lo, span_hi,
                                                           arena, out, cnt, st_acc);
                }
                if (st == VN_OK) return VN_OK;
            }
        }
    }
    double tp0 = g2b_now_ns();
    st = vn_x_prep_bandseries_span_mode(d, prep, &p->box, geom, span_lo, span_hi, span_mode == 2, arena, out, cnt);
    if (st_acc) st_acc->prep_ms += (g2b_now_ns() - tp0) * 1e-6;
    if (st != VN_OK) return st;
    const size_t re_bytes = sizeof(float) * (size_t)(out->n_det * out->n_chan) * (size_t)out->stride;
    if (out->re && vn_gpu_res_find(out->re, re_bytes) != NULL) {
        /* Already resident on GPU (e.g. D > 1 Kaiser decimation via vn_gpu_prep_bandseries_opts): skip H2D! */
        return VN_OK;
    }
    double x0 = st_acc ? st_acc->h2d_ms : 0.0;
    st = g2b_upload_host_bandseries_once(out, -1, st_acc ? &st_acc->h2d_bytes : NULL,
                                         st_acc ? &st_acc->h2d_ms : NULL);
    if (st == VN_OK && st_acc) st_acc->exposed_xfer_ms += (st_acc->h2d_ms - x0);
    return st;
}

/* =================================================================================================================
 * 5. Unified Executor Device Interface (`vn_x_dev_ops`) for GPU Whole-Tile, KBK, and Mixed Fallback
 *
 * All device-independent tile-stage orchestration (adapt_dof, spectra lifecycle, zoom span re-prep,
 * bank realisation, stage-0/stage-k dispatch, stash merge / deduplication hook, conformance, select/sort,
 * candidate export, checkpointing) lives ONCE in src/exec/exec.c (`vn_x_run_tile_stages`).
 * ================================================================================================================= */

/* Kernel-by-kernel (mode=0) real unpinned pageable-host PCIe transfer helper:
 * Transfers `bytes` over PCIe (D2H if `is_d2h`, else H2D) in <= 64 MiB chunks via pageable host memory
 * (matching exec.c's unpinned vn_arena) and accumulates exact hardware CUDA-event transfer time. */
static vn_status g2b_kbk_pcie_xfer(const void *dev_src, size_t bytes, int is_d2h, vn_gpu_exec_stats *st_acc) {
    if (bytes == 0) return VN_OK;
    const size_t chunk_cap = 64ULL << 20;
    size_t csz = (bytes < chunk_cap) ? bytes : chunk_cap;
    void *h_buf = malloc(csz);
    if (!h_buf) return VN_ENOMEM;
    if (!is_d2h) memset(h_buf, 0, csz);

    void *d_tmp = NULL;
    vn_status st = VN_OK;
    if (!is_d2h || !dev_src) {
        st = vn_gpu_scratch_get(0, csz, &d_tmp);
        if (st != VN_OK) { free(h_buf); return st; }
    }

    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
    cudaEvent_t ev0, ev1;
    cudaEventCreate(&ev0);
    cudaEventCreate(&ev1);
    cudaEventRecord(ev0, comp);
    for (size_t off = 0; off < bytes; off += csz) {
        size_t n = (off + csz <= bytes) ? csz : (bytes - off);
        cudaError_t ce;
        if (is_d2h) {
            const uint8_t *src_p = dev_src ? ((const uint8_t *)dev_src + off) : (const uint8_t *)d_tmp;
            ce = cudaMemcpyAsync(h_buf, src_p, n, cudaMemcpyDeviceToHost, comp);
        } else {
            ce = cudaMemcpyAsync(d_tmp, h_buf, n, cudaMemcpyHostToDevice, comp);
        }
        if (ce != cudaSuccess) { st = vn_gpu_report_cuda_err("gpu_exec/upload_host_bs", (int)ce, VN_EINTERNAL); break; }
    }
    cudaEventRecord(ev1, comp);
    cudaEventSynchronize(ev1);
    float ms = 0.0f;
    if (st == VN_OK && cudaEventElapsedTime(&ms, ev0, ev1) == cudaSuccess && st_acc) {
        if (is_d2h) {
            st_acc->d2h_ms += (double)ms;
            st_acc->d2h_bytes += (uint64_t)bytes;
        } else {
            st_acc->h2d_ms += (double)ms;
            st_acc->h2d_bytes += (uint64_t)bytes;
        }
        st_acc->exposed_xfer_ms += (double)ms;
    }
    cudaEventDestroy(ev0);
    cudaEventDestroy(ev1);
    if (d_tmp) vn_gpu_scratch_release_slot(0);
    free(h_buf);
    return st;
}

static size_t g2b_bandseries_bytes(const vn_bandseries *bs) {
    if (!bs || !bs->re) return 0;
    size_t re_b = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    size_t w_rows = bs->merged ? 3u : (size_t)bs->n_det * 2u;
    size_t w_b = bs->weight ? (sizeof(float) * w_rows * (size_t)bs->stride) : 0;
    size_t v_b = bs->valid ? (sizeof(uint64_t) * (size_t)bs->n_det * (size_t)((bs->n_samp + 63) / 64)) : 0;
    return 2 * re_b + w_b + v_b;
}

static size_t g2b_segspectra_bytes(const vn_segspectra *sp) {
    if (!sp || !sp->data) return 0;
    size_t bpe = (sp->emit == VN_EMIT_COMPLEX) ? (4u * sizeof(float))
                                               : (sp->centred ? sizeof(uint16_t) : sizeof(float));
    return (size_t)sp->n_seg * (size_t)sp->n_col * (size_t)sp->stride * bpe;
}

typedef vn_status (*g2b_overlap_cb_t)(void *ctx);

typedef struct {
    vn_gpu_exec_stats *st_acc;
    int wls_eligible;
    int kbk_mode;
    int stage_sync;
    g2b_overlap_cb_t overlap_cb;
    void *overlap_ctx;
} g2b_dev_ctx_t;

static vn_status g2b_dev_bs_valid_for_host(void *vctx, const vn_bandseries *bs, uint64_t **valid_copy_out) {
    (void)vctx;
    *valid_copy_out = NULL;
    if (!bs || !bs->valid || bs->n_samp <= 0 || bs->n_det <= 0) return VN_OK;
    size_t v_bytes = sizeof(uint64_t) * (size_t)bs->n_det * (size_t)((bs->n_samp + 63) / 64);
    void *d_v = vn_gpu_res_find(bs->valid, v_bytes);
    if (!d_v) return VN_OK; /* already host-authoritative */
    uint64_t *h_v = (uint64_t *)malloc(v_bytes);
    if (!h_v) return VN_ENOMEM;
    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
    cudaError_t ce_v = cudaMemcpyAsync(h_v, d_v, v_bytes, cudaMemcpyDeviceToHost, comp);
    if (ce_v == cudaSuccess) ce_v = cudaStreamSynchronize(comp);
    if (ce_v != cudaSuccess) {
        free(h_v);
        return vn_gpu_report_cuda_err("gpu_exec/bs_valid_d2h", (int)ce_v, VN_EINTERNAL);
    }
    *valid_copy_out = h_v;
    return VN_OK;
}

static vn_status g2b_dev_before_spectra(void *vctx, const vn_plan *p, int32_t k, int32_t si,
                                        const vn_bandseries *bs, int any_segsel_list) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    (void)p;
    (void)si;
    if (k > 0) vn_gpu_scratch_release_all();
    if (dc->kbk_mode) {
        vn_status st = g2b_kbk_pcie_xfer(NULL, g2b_bandseries_bytes(bs), 0, dc->st_acc);
        if (st != VN_OK) return st;
    }
    vn_gpu_exec_set_device_only_alloc(!any_segsel_list);
    return VN_OK;
}

static vn_status g2b_dev_after_spectra(void *vctx, const vn_plan *p, int32_t k, int32_t si,
                                       const vn_segspectra *sp, double dt_ns) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    (void)p;
    (void)k;
    (void)si;
    vn_gpu_exec_set_device_only_alloc(0);
    if (!sp) return VN_OK;
    if (dc->stage_sync) vn_gpu_sync();
    if (dc->st_acc) dc->st_acc->spectra_ms += dt_ns * 1e-6;
    if (dc->kbk_mode) {
        size_t spb = g2b_segspectra_bytes(sp);
        void *d_sp = vn_gpu_res_find(sp->data, spb);
        return g2b_kbk_pcie_xfer(d_sp, spb, 1, dc->st_acc);
    }
    return VN_OK;
}

static vn_status g2b_dev_after_stage0_spectra(void *vctx) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (dc->overlap_cb) {
        g2b_overlap_cb_t cb = dc->overlap_cb;
        dc->overlap_cb = NULL;
        return cb(dc->overlap_ctx);
    }
    return VN_OK;
}

static vn_status g2b_dev_prep_bandseries_span(void *vctx, const vn_plan *p, const vn_data *d, int64_t tile,
                                              const vn_tile_geom *geom, const vn_prep_spec *prep, const char *dsha,
                                              double span_lo, double span_hi, vn_arena *A, vn_bandseries *out,
                                              vn_counters *C) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    vn_gpu_scratch_release_all();
    return g2b_prep_bandseries_span_gpu(p, d, tile, geom, prep, dsha, span_lo, span_hi, 1, dc->wls_eligible,
                                        A, out, C, dc->st_acc);
}

static vn_status g2b_dev_inject_bandseries(void *vctx, vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                           const vn_x_injection *inj, int32_t n_inj, int nthr) {
    (void)vctx;
    (void)nthr;
    return g2b_inject_bandseries_gpu(bs, p, geom, inj, n_inj);
}

static void g2b_dev_evict_bandseries(void *vctx, const vn_bandseries *bs, int is_zoom) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    (void)is_zoom;
    g2b_evict_bandseries(bs, dc->st_acc ? &dc->st_acc->n_stage_evictions : NULL);
    vn_gpu_zoom_invalidate_cache();
}

static void g2b_dev_evict_spectra(void *vctx, const vn_segspectra *sp) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (sp && sp->data) {
        vn_gpu_res_invalidate(sp->data);
        if (dc->st_acc) dc->st_acc->n_stage_evictions++;
    }
}

static vn_status g2b_dev_before_combine_full(void *vctx, const vn_segspectra *sp) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (dc->kbk_mode) return g2b_kbk_pcie_xfer(NULL, g2b_segspectra_bytes(sp), 0, dc->st_acc);
    return VN_OK;
}

static void g2b_dev_after_combine_full(void *vctx, const vn_segspectra *sp, int64_t n_surv, double dt_ns) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    (void)sp;
    if (dc->st_acc) {
        dc->st_acc->combine_ms += dt_ns * 1e-6;
        dc->st_acc->d2h_bytes += (uint64_t)n_surv * 24ULL;
    }
}

static vn_status g2b_dev_before_combine_list(void *vctx, const vn_segspectra *sp) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (dc->kbk_mode) return g2b_kbk_pcie_xfer(NULL, g2b_segspectra_bytes(sp), 0, dc->st_acc);
    return VN_OK;
}

/* Primary device-resident children batch evaluator: produces per-batch stashes sts[0..nb-1]
 * and returns them to exec.c:children_stage() for shared conformance checks & merge_stashes().
 * Returns VN_ENOTIMPL when the stage is ineligible so exec.c runs the unified host/lazy loop. */
static vn_status g2b_dev_children_batches(void *vctx, const vn_plan *p, const vn_tile_geom *geom, int32_t k,
                                          const vn_bank_tile *bank, const vn_segspectra *sp_full,
                                          const vn_survivors *parents, vn_counters *C,
                                          vn_x_stash **sts_out, int64_t *nb_out,
                                          int64_t *eval_out, int64_t *max_ch_out, size_t *stash_bytes_out) {
    g2b_dev_ctx_t *dctx = (g2b_dev_ctx_t *)vctx;
    vn_gpu_exec_stats *st_acc = dctx->st_acc;
    const int stage_sync = dctx->stage_sync;
    const vn_stage_spec *S = &p->stages[k], *prev = &p->stages[k - 1];
    int64_t np = parents->t.n;
    int64_t m = S->bank.m_max > 0 ? S->bank.m_max : 64;

    int allow_dev = 1;
    if (getenv("VN_GPU_DEV_CHILDREN") && atoi(getenv("VN_GPU_DEV_CHILDREN")) == 0) allow_dev = 0;
    int can_dev = (allow_dev && sp_full != NULL &&
                   (S->bank.enclosure == VN_ENCL_RECT_WINDOW ||
                    S->bank.enclosure == VN_ENCL_MINKOWSKI_ELLIPSOID ||
                    S->bank.enclosure == VN_ENCL_EXACT_CELL ||
                    S->bank.enclosure == VN_ENCL_PATTERN)) ? 1 : 0;
    if (can_dev) {
        vn_combiner_kind ck = S->combine.kind;
        if (ck == VN_COMB_COH_SEGCOMB && (S->combine.bt_P > 0 || (S->combine.stat != 0 && S->combine.stat != 1))) {
            can_dev = 0; /* shared block table / unsupported stat: CPU only (host loop) */
        } else if (ck == VN_COMB_INCOH_DIRECT || ck == VN_COMB_INCOH_TREE || ck == VN_COMB_COH_SEGCOMB) {
            /* Supported directly on device */
        } else if (ck == VN_COMB_MAXPLUS_TRACK && sp_full->emit == VN_EMIT_POWER && S->combine.G <= 1) {
            int32_t Nmp = S->combine.N;
            int64_t rlo = 0, rhi = 0;
            if (Nmp > 1) {
                if (S->combine.J == 0) {
                    rlo = (int64_t)(Nmp - 1) * (int64_t)S->combine.delta_plus;
                    rhi = (int64_t)(Nmp - 1) * (int64_t)S->combine.delta_minus;
                } else {
                    int32_t ml = (S->combine.J_cells > S->combine.delta_plus) ? S->combine.J_cells : S->combine.delta_plus;
                    int32_t mh = (S->combine.J_cells > S->combine.delta_minus) ? S->combine.J_cells : S->combine.delta_minus;
                    rlo = (int64_t)(Nmp - 2) * (int64_t)S->combine.delta_plus + (int64_t)ml;
                    rhi = (int64_t)(Nmp - 2) * (int64_t)S->combine.delta_minus + (int64_t)mh;
                }
            }
            int64_t mc = (int64_t)sp_full->n_bins + 2 * (int64_t)sp_full->pad_bins;
            if (rlo > mc) rlo = mc;
            if (rhi > mc) rhi = mc;
            if (rlo + rhi + 1 > 512) can_dev = 0;
        } else {
            can_dev = 0;
        }
    }
    if (!can_dev) return VN_ENOTIMPL;

    vn_gpu_children_stage_t d_stg;
    double t_prep0 = g2b_now_ns();
    vn_status pst = vn_gpu_children_stage_prepare(S, bank, prev, parents, &p->box, geom,
                                                  (k == p->n_stages - 1) ? 1 : 0, &d_stg);
    if (pst == VN_ENOTIMPL || pst == VN_EBACKEND) return VN_ENOTIMPL;
    if (pst != VN_OK) return pst;

    double dt_prep = g2b_now_ns() - t_prep0;
    if (S->combine.kind == VN_COMB_COH_SEGCOMB || S->combine.kind == VN_COMB_INCOH_DIRECT) d_stg.locality_order = 1;
    if (st_acc) {
        st_acc->h2d_bytes += (uint64_t)np * 28ULL;
        st_acc->children_ms += dt_prep * 1e-6;
    }
    C->ns[VN_P_CHILDREN] += dt_prep;

    /* Match exec.c's VN_X_CHILD_TARGET (1 << 18) when legacy non-dedup batching is requested (VERNIER_SURV_DEDUP=0),
     * on tight cards (< 12 GiB), or on small/medium parent sets (np*m <= 4M, preserving exact per-batch evaluated[k]
     * parity with host fallback in unit tests); for large deep tiles (np*m > 4M) with dedup active, use larger child
     * batches (8M-32M) on >= 12 GiB GPUs to eliminate launch/sync overhead on deep D > 60 tiles. */
    const char *dedup_env = getenv("VERNIER_SURV_DEDUP");
    const int legacy_dedup = (dedup_env && atoi(dedup_env) == 0) ? 1 : 0;
    size_t bud = vn_gpu_vram_budget();
    int64_t child_target = (int64_t)(1 << 18);
    if (!legacy_dedup && bud >= (12ULL << 30) && np > ((int64_t)(1 << 22) / m)) {
        child_target = (bud >= (24ULL << 30)) ? (int64_t)(1 << 25) : (int64_t)(1 << 23);
    } else if (!legacy_dedup && np > ((int64_t)(1 << 22) / m)) {
        child_target = (int64_t)(1 << 21);
    }
    size_t used = vn_gpu_vram_used();
    size_t avail = (bud > used + (256ULL << 20)) ? (bud - used - (256ULL << 20)) : (64ULL << 20);
    int64_t vram_cap = (int64_t)(avail / 256ULL);
    if (vram_cap < 65536) vram_cap = 65536;
    if (child_target > vram_cap) child_target = vram_cap;

    int64_t bp = child_target / m;
    if (bp < 1) bp = 1;
    if (bp > G2B_MAX_PBATCH) bp = G2B_MAX_PBATCH;
    int64_t nb = (np + bp - 1) / bp;

    vn_x_stash *sts = (vn_x_stash *)calloc((size_t)nb, sizeof *sts);
    if (!sts) return VN_ENOMEM;

    const float x = S->select.x;
    size_t stash_bytes = 0;
    int64_t mx_all = 0, ev_all = 0;
    vn_status st = VN_OK;

    for (int64_t b = 0; b < nb && st == VN_OK; b++) {
        int64_t i0 = b * bp, i1 = (i0 + bp < np) ? (i0 + bp) : np;
        vn_gpu_dev_children_t dc;
        double t0 = g2b_now_ns();
        st = vn_gpu_children_box_dev(&d_stg, i0, i1, &dc, C);
        if (stage_sync && st == VN_OK) vn_gpu_sync();
        double dt_ch = g2b_now_ns() - t0;
        C->ns[VN_P_CHILDREN] += dt_ch;
        if (st_acc) st_acc->children_ms += dt_ch * 1e-6;

        if (st != VN_OK) break;
        if (dc.max_unclipped > mx_all) mx_all = dc.max_unclipped;
        ev_all += (int64_t)dc.m;
        if (S->bank.m_max > 0 && dc.max_unclipped > S->bank.m_max) {
            st = VN_ECONFORM;
            break;
        }
        if (dc.m == 0) continue;

        t0 = g2b_now_ns();
        switch (S->combine.kind) {
            case VN_COMB_INCOH_DIRECT:
                st = vn_gpu_incoh_direct_list_dev_ex(&S->combine, sp_full, dc.d_l0, dc.d_l1, dc.d_l2,
                                                     (int64_t)dc.m, dc.all_fdd_zero, dc.all_fd_eq, dc.fd_const,
                                                     dc.locality_sorted, dc.d_stat, C);
                break;
            case VN_COMB_INCOH_TREE:
                st = vn_gpu_incoh_tree_list_dev(&S->combine, sp_full, dc.d_l0, dc.d_l1, dc.d_l2,
                                                (int64_t)dc.m, dc.d_stat, C);
                break;
            case VN_COMB_COH_SEGCOMB:
                st = vn_gpu_coh_segcomb_list_dev_ex(&S->combine, sp_full, dc.d_l0, dc.d_l1, dc.d_l2,
                                                    (int64_t)dc.m, dc.all_fdd_zero, dc.all_fd_eq, dc.fd_const,
                                                    dc.locality_sorted, dc.d_stat, C);
                break;
            case VN_COMB_MAXPLUS_TRACK:
                st = vn_gpu_maxplus_list_dev(&S->combine, sp_full, dc.d_l0, dc.d_l1, dc.d_l2,
                                             (int64_t)dc.m, dc.d_stat, C);
                break;
            default:
                st = VN_ENOTIMPL;
                break;
        }
        uint64_t d2h_b = 0;
        vn_gpu_compact_surv_t cs;
        memset(&cs, 0, sizeof cs);
        if (st == VN_OK) {
            st = vn_gpu_children_compact_survivors_dev(&dc, x, &cs, &d2h_b);
        }
        if (stage_sync && st == VN_OK) vn_gpu_sync();
        double dt_cb = g2b_now_ns() - t0;
        C->ns[VN_P_COMBINE_LIST] += dt_cb;
        if (st_acc) {
            st_acc->combine_ms += dt_cb * 1e-6;
            st_acc->d2h_bytes += d2h_b;
        }
        if (st == VN_OK && cs.n > 0) {
            sts[b].n = cs.n;
            for (int d = 0; d < VN_NDIM; d++) sts[b].c[d] = cs.c[d];
            for (int d = 0; d < VN_NPHYS; d++) sts[b].lam[d] = cs.lam[d];
            sts[b].parent = cs.parent;
            sts[b].shift_id = cs.shift_id;
            sts[b].stat = cs.stat;
            sts[b].mem = cs.mem;
            sts[b].bytes = cs.bytes;
            stash_bytes += cs.bytes;
        } else {
            free(cs.mem);
        }
    }

    /* Release large per-stage child scratch slots on tight cards before select/next stage allocates. */
    if (ev_all > 131072 && vn_gpu_vram_budget() < (12ULL << 30)) {
        vn_gpu_scratch_release_slot(1);
        vn_gpu_scratch_release_slot(8);
        vn_gpu_scratch_release_slot(9);
    }

    if (st != VN_OK) {
        for (int64_t b = 0; b < nb; b++) free(sts[b].mem);
        free(sts);
        return st;
    }
    *sts_out = sts;
    *nb_out = nb;
    *eval_out = ev_all;
    *max_ch_out = mx_all;
    *stash_bytes_out = stash_bytes;
    return VN_OK;
}

static void g2b_dev_on_children_time(void *vctx, double dt_ns) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (dc->st_acc) dc->st_acc->children_ms += dt_ns * 1e-6;
}

static void g2b_dev_on_lazy_spectra_done(void *vctx, const vn_segspectra *lsp, double dt_ns) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    (void)lsp;
    if (dc->st_acc) dc->st_acc->spectra_ms += dt_ns * 1e-6;
}

static void g2b_dev_on_combine_list_done(void *vctx, const vn_segspectra *sp, int64_t n_tpl, int is_lazy,
                                         double dt_ns) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (!dc->st_acc) return;
    dc->st_acc->combine_ms += dt_ns * 1e-6;
    if (is_lazy) {
        dc->st_acc->d2h_bytes += (uint64_t)g2b_segspectra_bytes(sp);
    } else {
        dc->st_acc->h2d_bytes += (uint64_t)n_tpl * 24ULL;
        dc->st_acc->d2h_bytes += (uint64_t)n_tpl * 4ULL;
    }
}

static void g2b_dev_on_select_done(void *vctx, double dt_ns) {
    g2b_dev_ctx_t *dc = (g2b_dev_ctx_t *)vctx;
    if (dc->st_acc) dc->st_acc->select_ms += dt_ns * 1e-6;
}

static void g2b_dev_tile_stages_done(void *vctx) {
    (void)vctx;
    vn_gpu_scratch_release_all();
}

static const vn_x_dev_ops g_gpu_dev_ops = {
    g2b_dev_before_spectra,
    g2b_dev_after_spectra,
    g2b_dev_after_stage0_spectra,
    g2b_dev_bs_valid_for_host,
    NULL, /* ensure_bandseries_host */
    g2b_dev_prep_bandseries_span,
    g2b_dev_inject_bandseries,
    g2b_dev_evict_bandseries,
    g2b_dev_evict_spectra,
    g2b_dev_before_combine_full,
    g2b_dev_after_combine_full,
    g2b_dev_before_combine_list,
    NULL, /* after_combine_list_stage */
    g2b_dev_children_batches,
    g2b_dev_on_children_time,
    g2b_dev_on_lazy_spectra_done,
    g2b_dev_on_combine_list_done,
    g2b_dev_on_select_done,
    1, /* select_already_sorts */
    1, /* disallow_shared_stage */
    g2b_dev_tile_stages_done
};

/* ---- Mixed / fallback GPU device ops (ineligible plans or W2 prep_cache_dir with backend=GPU) ---- */
typedef struct {
    vn_backend prev_backend;
    int prev_res_mode;
    int kbk_mode;
} g2b_mixed_ctx_t;

static void g2b_mixed_ensure_bs_host(void *vctx, const vn_bandseries *bs) {
    (void)vctx;
    if (!bs || !vn_gpu_is_resident_mode()) return;
    size_t re_b = sizeof(float) * (size_t)bs->n_det * (size_t)bs->n_chan * (size_t)bs->stride;
    size_t w_rows = bs->merged ? 3u : (size_t)bs->n_det * 2u;
    size_t w_b = sizeof(float) * w_rows * (size_t)bs->stride;
    size_t v_b = sizeof(uint64_t) * (size_t)bs->n_det * (size_t)((bs->n_samp + 63) / 64);
    if (bs->re && re_b) vn_gpu_res_ensure_host(bs->re, re_b);
    if (bs->im && re_b) vn_gpu_res_ensure_host(bs->im, re_b);
    if (bs->weight && w_b) vn_gpu_res_ensure_host(bs->weight, w_b);
    if (bs->valid && v_b) vn_gpu_res_ensure_host(bs->valid, v_b);
}

static vn_status g2b_mixed_inject_bs(void *vctx, vn_bandseries *bs, const vn_plan *p, const vn_tile_geom *geom,
                                     const vn_x_injection *inj, int32_t n_inj, int nthr) {
    g2b_mixed_ensure_bs_host(vctx, bs);
    vn_x_inject_bandseries_host(bs, p, geom, inj, n_inj, nthr);
    if (vn_gpu_is_resident_mode()) {
        if (bs->re) vn_gpu_res_invalidate(bs->re);
        if (bs->im) vn_gpu_res_invalidate(bs->im);
    }
    return VN_OK;
}

static void g2b_mixed_evict_bs(void *vctx, const vn_bandseries *bs, int is_zoom) {
    (void)vctx;
    (void)is_zoom;
    g2b_evict_bandseries(bs, NULL);
    vn_gpu_zoom_invalidate_cache();
}

static void g2b_mixed_evict_sp(void *vctx, const vn_segspectra *sp) {
    (void)vctx;
    if (sp && sp->data) vn_gpu_res_invalidate(sp->data);
}

static vn_status g2b_mixed_after_spectra(void *vctx, const vn_plan *p, int32_t k, int32_t si,
                                         const vn_segspectra *sp, double dt_ns) {
    g2b_mixed_ctx_t *mc = (g2b_mixed_ctx_t *)vctx;
    (void)p; (void)k; (void)si; (void)dt_ns;
    if (sp && mc->kbk_mode) {
        vn_gpu_tile_end();
        vn_gpu_tile_begin();
    }
    return VN_OK;
}

static void g2b_mixed_after_combine_full(void *vctx, const vn_segspectra *sp, int64_t n_surv, double dt_ns) {
    g2b_mixed_ctx_t *mc = (g2b_mixed_ctx_t *)vctx;
    (void)sp; (void)n_surv; (void)dt_ns;
    if (mc->kbk_mode) {
        vn_gpu_tile_end();
        vn_gpu_tile_begin();
    }
}

static void g2b_mixed_after_combine_list_stage(void *vctx, const vn_segspectra *sp) {
    g2b_mixed_ctx_t *mc = (g2b_mixed_ctx_t *)vctx;
    (void)sp;
    if (mc->kbk_mode) {
        vn_gpu_tile_end();
        vn_gpu_tile_begin();
    }
}

static const vn_x_dev_ops g_gpu_mixed_ops = {
    NULL, /* before_spectra */
    g2b_mixed_after_spectra,
    NULL, /* after_stage0_spectra */
    g2b_dev_bs_valid_for_host,
    g2b_mixed_ensure_bs_host,
    NULL, /* prep_bandseries_span */
    g2b_mixed_inject_bs,
    g2b_mixed_evict_bs,
    g2b_mixed_evict_sp,
    NULL, /* before_combine_full */
    g2b_mixed_after_combine_full,
    NULL, /* before_combine_list */
    g2b_mixed_after_combine_list_stage,
    NULL, /* children_batches */
    NULL, /* on_children_time */
    NULL, /* on_lazy_spectra_done */
    NULL, /* on_combine_list_done */
    NULL, /* on_select_done */
    0, /* select_already_sorts */
    1, /* disallow_shared_stage */
    NULL /* tile_stages_done */
};

extern "C" vn_status vn_gpu_mixed_begin(int kbk_mode, const struct vn_x_dev_ops **ops_out, void **ctx_out) {
    if (!ops_out || !ctx_out) return VN_EINVAL;
    *ops_out = NULL;
    *ctx_out = NULL;
    if (!vn_gpu_available()) return VN_EBACKEND;
    g2b_mixed_ctx_t *mc = (g2b_mixed_ctx_t *)calloc(1, sizeof *mc);
    if (!mc) return VN_ENOMEM;
    mc->prev_backend = vn_gpu_get_active_backend();
    mc->prev_res_mode = vn_gpu_is_resident_mode();
    mc->kbk_mode = kbk_mode ? 1 : 0;
    vn_gpu_tile_begin();
    vn_gpu_set_active_backend(VN_BACKEND_GPU);
    vn_gpu_set_resident_mode(mc->kbk_mode ? 0 : 1);
    *ops_out = &g_gpu_mixed_ops;
    *ctx_out = mc;
    return VN_OK;
}

extern "C" void vn_gpu_mixed_end(void *ctx) {
    if (!ctx) return;
    g2b_mixed_ctx_t *mc = (g2b_mixed_ctx_t *)ctx;
    vn_gpu_set_resident_mode(mc->prev_res_mode);
    vn_gpu_set_active_backend(mc->prev_backend);
    vn_gpu_tile_end();
    free(mc);
}

/* =================================================================================================================
 * 6. Pipelined 2-Stream Multi-Tile & Batched Small-Tile Executor (`vn_gpu_execute_tiles`, `vn_gpu_execute_tile`)
 * ================================================================================================================= */
typedef struct {
    const vn_plan *p;
    const vn_data *d;
    const int64_t *tiles;
    int64_t n_tiles;
    int64_t next_idx;
    int slot;
    int base_sliced;
    double base_lo, base_hi;
    g2b_tile_xfer_t *tx_dst;
    vn_gpu_exec_stats *st_acc;
    int launched;
} g2b_prefetch_ctx_t;

static vn_status g2b_prefetch_next_cb(void *vctx) {
    g2b_prefetch_ctx_t *ctx = (g2b_prefetch_ctx_t *)vctx;
    if (!ctx || ctx->launched || ctx->next_idx >= ctx->n_tiles) return VN_OK;
    ctx->launched = 1;

    int64_t tid = ctx->tiles[ctx->next_idx];
    vn_tile_geom geom;
    vn_status st = vn_plan_tile(ctx->p, ctx->d, tid, &geom);
    if (st != VN_OK) return st;

    vn_prep_spec prep = ctx->p->prep;
    double tile_fs = vn_x_tile_fs(ctx->p, &geom);
    if (tile_fs < 0.0) return VN_ECONFORM;
    if (geom.band_hz > 0.0) prep.fs_over_band = tile_fs / geom.band_hz;

    size_t need_b = 0;
    st = g2b_pack_tile_wls(ctx->p, ctx->d, tid, &geom, &prep, ctx->base_sliced, ctx->base_lo, ctx->base_hi,
                           ctx->tx_dst, NULL, &need_b);
    if (st != VN_OK || need_b > g2b_max_pin_slot()) {
        ctx->tx_dst->valid = 0;
        return VN_OK; /* graceful fallback to synchronous prep on this tile */
    }

    int slot = ctx->slot;
    /* Wait ONLY for tile (t-1)'s ingress to have finished reading d_in[slot] (never stalls current tile!). */
    if (g_pipe.slot_busy[slot]) {
        cudaEventSynchronize(g_pipe.ev_consumed[slot]);
        g_pipe.slot_busy[slot] = 0;
    }
    /* Wait for any previous H2D on stream_xfer to finish reading shared h_pin[0] (in Path B, cur H2D already done!). */
    if (g_pipe.slot_busy[slot ^ 1]) {
        cudaEventSynchronize(g_pipe.ev_h2d_end[slot ^ 1]);
    }
    /* Allocate d_in[slot] only, reusing shared h_pin[0] across both device slots -> halves pinned host RAM & VA! */
    if (g2b_ensure_slot_ex(slot, need_b, slot == 0 ? 1 : 0) != VN_OK) {
        ctx->tx_dst->valid = 0;
        return VN_OK;
    }
    if (slot == 1 && g_pipe.h_pin_cap[0] < need_b) {
        if (g2b_ensure_slot_ex(0, need_b, 1) != VN_OK) {
            ctx->tx_dst->valid = 0;
            return VN_OK;
        }
    }
    uint8_t *h_buf = g_pipe.h_pin[0];
    st = g2b_pack_tile_wls_fill(ctx->d, ctx->tx_dst, h_buf);
    if (st != VN_OK) return st;

    cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
    cudaEventRecord(g_pipe.ev_h2d_start[slot], xfer);
    cudaError_t ce_pf = cudaMemcpyAsync(g_pipe.d_in[slot], h_buf, need_b, cudaMemcpyHostToDevice, xfer);
    if (ce_pf != cudaSuccess) {
        return vn_gpu_report_cuda_err("gpu_exec/prefetch_h2d", (int)ce_pf, VN_EINTERNAL);
    }
    cudaEventRecord(g_pipe.ev_h2d_end[slot], xfer);
    g_pipe.slot_busy[slot] = 1;
    if (ctx->st_acc) ctx->st_acc->h2d_bytes += (uint64_t)need_b;
    return VN_OK;
}

/* Coalesced multi-tile wave state for wave-to-wave 2-stream overlap in Path A. */
typedef struct {
    int valid;
    int32_t B;
    int64_t tiles[G2B_MAX_BATCH];
    g2b_tile_xfer_t tx[G2B_MAX_BATCH];
    size_t tile_off[G2B_MAX_BATCH];
    size_t total_b;
} g2b_wave_xfer_t;

static vn_status g2b_prefetch_small_wave(const vn_plan *p, const vn_data *d, const int64_t *wave_tiles, int32_t B,
                                         int slot, int base_sliced, double base_lo, double base_hi,
                                         g2b_wave_xfer_t *wx, vn_gpu_exec_stats *st_acc) {
    memset(wx, 0, sizeof *wx);
    wx->B = B;
    size_t total_b = 0;
    for (int32_t b = 0; b < B; b++) {
        wx->tiles[b] = wave_tiles[b];
        vn_tile_geom geom;
        vn_status st = vn_plan_tile(p, d, wave_tiles[b], &geom);
        if (st != VN_OK) return st;
        vn_prep_spec prep = p->prep;
        double tile_fs = vn_x_tile_fs(p, &geom);
        if (tile_fs < 0.0) return VN_ECONFORM;
        if (geom.band_hz > 0.0) prep.fs_over_band = tile_fs / geom.band_hz;

        size_t nb = 0;
        st = g2b_pack_tile_wls(p, d, wave_tiles[b], &geom, &prep, base_sliced, base_lo, base_hi,
                               &wx->tx[b], NULL, &nb);
        if (st != VN_OK) return st;
        wx->tile_off[b] = total_b;
        total_b += VN_ROUND_UP(nb, 256);
    }
    if (total_b > g2b_max_pin_slot()) return VN_ENOTIMPL;
    wx->total_b = total_b;

    if (g_pipe.slot_busy[slot]) {
        cudaEventSynchronize(g_pipe.ev_consumed[slot]);
        g_pipe.slot_busy[slot] = 0;
    }
    if (g_pipe.slot_busy[slot ^ 1]) {
        cudaEventSynchronize(g_pipe.ev_h2d_end[slot ^ 1]);
    }
    vn_status st = g2b_ensure_slot_ex(slot, total_b, slot == 0 ? 1 : 0);
    if (st != VN_OK) return st;
    if (slot == 1 && g_pipe.h_pin_cap[0] < total_b) {
        st = g2b_ensure_slot_ex(0, total_b, 1);
        if (st != VN_OK) return st;
    }

    uint8_t *h_buf = g_pipe.h_pin[0];
    for (int32_t b = 0; b < B; b++) {
        st = g2b_pack_tile_wls_fill(d, &wx->tx[b], h_buf + wx->tile_off[b]);
        if (st != VN_OK) return st;
    }

    cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
    cudaEventRecord(g_pipe.ev_h2d_start[slot], xfer);
    cudaError_t ce_p2 = cudaMemcpyAsync(g_pipe.d_in[slot], h_buf, total_b, cudaMemcpyHostToDevice, xfer);
    if (ce_p2 != cudaSuccess) return vn_gpu_report_cuda_err("gpu_exec/prefetch_chunk_h2d", (int)ce_p2, VN_EINTERNAL);
    cudaEventRecord(g_pipe.ev_h2d_end[slot], xfer);
    g_pipe.slot_busy[slot] = 1;
    wx->valid = 1;
    if (st_acc) st_acc->h2d_bytes += (uint64_t)total_b;
    return VN_OK;
}

/* Execute a prefetched wave of B >= 2 small tiles back-to-back while overlapping next wave's H2D on slot^1! */
static vn_status g2b_compute_small_wave(const vn_plan *p, const vn_data *d, const g2b_wave_xfer_t *wx, int slot,
                                        const int64_t *next_wave_tiles, int32_t next_B, g2b_wave_xfer_t *next_wx,
                                        const vn_exec_opts *o, const vn_x_exec_w2 *w2, const vn_x_exec_hdr *hdr,
                                        int have_d_span, double d_lo, double d_hi,
                                        int base_sliced, double base_lo, double base_hi, int wls_eligible,
                                        int stage_sync, size_t arena_limit, vn_tile_result **wave_outs,
                                        vn_gpu_exec_stats *st_acc) {
    const int32_t B = wx->B;
    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();

    double wait0 = g2b_now_ns();
    int h2d_ready = (cudaEventQuery(g_pipe.ev_h2d_end[slot]) == cudaSuccess);
    cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[slot], 0);
    if (!h2d_ready) {
        cudaEventSynchronize(g_pipe.ev_h2d_end[slot]);
        if (st_acc) st_acc->exposed_xfer_ms += (g2b_now_ns() - wait0) * 1e-6;
    }
    {
        float dma_ms = 0.0f;
        if (cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[slot], g_pipe.ev_h2d_end[slot]) == cudaSuccess && st_acc) {
            st_acc->h2d_ms += (double)dma_ms;
        }
    }

    /* Launch ALL B tiles' WLS prep back-to-back on stream_compute with ZERO inter-tile sync! */
    vn_arena *arenas[G2B_MAX_BATCH] = {0};
    vn_bandseries bss[G2B_MAX_BATCH];
    vn_tile_counters tcs[G2B_MAX_BATCH];
    double w0s[G2B_MAX_BATCH], c0s[G2B_MAX_BATCH];
    memset(bss, 0, sizeof bss);
    memset(tcs, 0, sizeof tcs);
    vn_status st = VN_OK;

    for (int32_t b = 0; b < B; b++) {
        w0s[b] = g2b_now_ns();
        c0s[b] = g2b_cpu_ns();
        tcs[b].n_stages = p->n_stages;
        st = vn_arena_create(arena_limit, &arenas[b]);
        if (st != VN_OK) goto fail_wave;
        st = g2b_run_prep_wls_from_dev(&wx->tx[b], g_pipe.d_in[slot] + wx->tile_off[b],
                                       (b == B - 1) ? slot : -1,
                                       arenas[b], &bss[b], &tcs[b].prep,
                                       st_acc ? &st_acc->prep_ms : NULL);
        if (st != VN_OK) goto fail_wave;
        if (w2 && w2->inject && w2->n_inject > 0) {
            double ti0 = g2b_now_ns();
            st = g2b_inject_bandseries_gpu(&bss[b], p, &wx->tx[b].geom, w2->inject, w2->n_inject);
            tcs[b].prep.ns[VN_P_EXEC] += g2b_now_ns() - ti0;
            if (st != VN_OK) goto fail_wave;
        }
    }

    /* Overlap next wave's coalesced H2D upload on stream_xfer (slot ^ 1) right now while current wave runs! */
    if (next_wave_tiles && next_B > 0 && next_wx) {
        st = g2b_prefetch_small_wave(p, d, next_wave_tiles, next_B, slot ^ 1,
                                     base_sliced, base_lo, base_hi, next_wx, st_acc);
        if (st != VN_OK) goto fail_wave;
    }

    /* Run spectra -> combine -> select for each tile in the wave through unified exec.c orchestration! */
    for (int32_t b = 0; b < B; b++) {
        g2b_dev_ctx_t dctx = {st_acc, wls_eligible, 0, stage_sync, NULL, NULL};
        size_t peak0 = vn_arena_peak(arenas[b]);
        st = vn_x_run_tile_stages(&vn_x_prims_real, p, d, &wx->tx[b].prep, &wx->tx[b].geom, wx->tiles[b], o, w2, hdr,
                                  have_d_span, d_lo, d_hi, 1, 0, arena_limit, &arenas[b], &bss[b], &tcs[b],
                                  w0s[b], c0s[b], 0, peak0, &g_gpu_dev_ops, &dctx, &wave_outs[b]);
        vn_arena_destroy(arenas[b]);
        arenas[b] = NULL;
        if (st != VN_OK) goto fail_wave;
    }
    return VN_OK;

fail_wave:
    for (int32_t b = 0; b < B; b++) {
        if (arenas[b]) {
            g2b_evict_bandseries(&bss[b], NULL);
            vn_arena_destroy(arenas[b]);
        }
        if (wave_outs[b]) {
            vn_tile_result_free(wave_outs[b]);
            wave_outs[b] = NULL;
        }
    }
    return st;
}

static vn_status vn_gpu_execute_tiles_ex(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                                         const vn_exec_opts *opts, const vn_x_exec_w2 *w2, vn_tile_result **outs,
                                         vn_gpu_exec_stats *stats_out) {
    if (!p || !outs || n_tiles < 0 || (n_tiles > 0 && !tiles)) return VN_EINVAL;
    if (n_tiles == 0) {
        if (stats_out) memset(stats_out, 0, sizeof *stats_out);
        return VN_OK;
    }
    if (!d) {
        vn_x_set_error("vn_gpu_execute_tiles: no data set");
        return VN_EINVAL;
    }
    {   /* the removed VERNIER_MASK_FILL* switches are refused here too (the fused pipelined path has its own prep) */
        const vn_status es = vn__mask_fill_env_check();
        if (es != VN_OK) return es;
    }
    for (int64_t i = 0; i < n_tiles; i++) outs[i] = NULL;

    vn_exec_opts o;
    memset(&o, 0, sizeof o);
    if (opts) o = *opts;

    int64_t nt_plan = 0;
    vn_status st = vn_plan_n_tiles(p, d, &nt_plan);
    if (st != VN_OK) return st;
    for (int64_t i = 0; i < n_tiles; i++) {
        if (tiles[i] < 0 || tiles[i] >= nt_plan) return VN_EINVAL;
    }

    vn_x_exec_hdr hdr;
    if ((st = vn_x_exec_validate_hdr(&vn_x_prims_real, p, d, &o, &hdr)) != VN_OK) return st;

    /* Check checkpoints first and gather the uncached tile list */
    int64_t *todo_tiles = (int64_t *)malloc((size_t)n_tiles * sizeof(int64_t));
    int64_t *todo_pos   = (int64_t *)malloc((size_t)n_tiles * sizeof(int64_t));
    if (!todo_tiles || !todo_pos) { free(todo_tiles); free(todo_pos); return VN_ENOMEM; }
    int64_t n_todo = 0;
    for (int64_t i = 0; i < n_tiles; i++) {
        if (hdr.use_ck) {
            vn_tile_result *r = NULL;
            vn_status cs = vn_x_checkpoint_read(o.checkpoint_dir, p, tiles[i], hdr.dsha, hdr.csha, &r);
            if (cs == VN_EHASH) {
                for (int64_t j = 0; j < i; j++) { vn_tile_result_free(outs[j]); outs[j] = NULL; }
                free(todo_tiles); free(todo_pos);
                return VN_EHASH;
            }
            if (cs == VN_OK) {
                r->conf.plan_hash_ok = hdr.plan_ok;
                r->conf.data_hash_ok = hdr.data_ok;
                r->conf.certified = hdr.plan_ok && hdr.data_ok && r->conf.counts_ok && r->conf.thresholds_ok;
                outs[i] = r;
                continue;
            }
        }
        todo_tiles[n_todo] = tiles[i];
        todo_pos[n_todo] = i;
        n_todo++;
    }
    if (n_todo == 0) {
        free(todo_tiles); free(todo_pos);
        if (stats_out) memset(stats_out, 0, sizeof *stats_out);
        return VN_OK;
    }

    if (!vn_gpu_available()) {
        for (int64_t i = 0; i < n_tiles; i++) { vn_tile_result_free(outs[i]); outs[i] = NULL; }
        free(todo_tiles); free(todo_pos);
        return VN_EBACKEND;
    }

    double wall_start = g2b_now_ns();
    vn_gpu_exec_stats stats;
    memset(&stats, 0, sizeof stats);
    stats.n_tiles = n_todo;
    stats.mode = VN_GPU_EXEC_WHOLE_TILE;
    stats.batch_size = 1;

    int old_threads = omp_get_max_threads();
    omp_set_num_threads(1);
    const unsigned int saved_csr = vn_prec_save();
    vn_prec_thread_init();

    vn_backend prev_backend = vn_gpu_get_active_backend();
    int prev_res_mode = vn_gpu_is_resident_mode();
    size_t arena_limit = o.arena_bytes ? o.arena_bytes : (size_t)p->max_ram_bytes;
    const int stage_sync = (getenv("VN_GPU_STAGE_SYNC") && atoi(getenv("VN_GPU_STAGE_SYNC")) != 0) ? 1 : 0;

    vn_gpu_tile_begin();
    vn_gpu_set_active_backend(VN_BACKEND_GPU);
    vn_gpu_set_resident_mode(1);
    if ((st = g2b_pipe_init_events()) != VN_OK) goto cleanup;

    /* Estimate VRAM budget, double-buffering feasibility, and small-tile batch size */
    vn_gpu_vram_est est;
    memset(&est, 0, sizeof est);
    vn_gpu_plan_tile_vram_est(p, d, todo_tiles[0], &est);
    stats.vram_budget_bytes = est.budget_bytes;

    /* Check whether pipelined WLS fast path applies */
    {
        int have_d_span = 0, base_sliced = 0;
        double d_lo = 0.0, d_hi = 0.0, base_lo = 0.0, base_hi = 0.0;
        vn_x_data_base_span(&vn_x_prims_real, p, d, &have_d_span, &d_lo, &d_hi, &base_sliced, &base_lo, &base_hi);

        vn_tile_geom g0;
        vn_prep_spec p0 = p->prep;
        int wls_fast = 0;
        int wls_eligible = 0;
        if (vn_plan_tile(p, d, todo_tiles[0], &g0) == VN_OK) {
            double tfs = vn_x_tile_fs(p, &g0);
            if (tfs > 0.0 && g0.band_hz > 0.0) p0.fs_over_band = tfs / g0.band_hz;
            if (g2b_can_use_pipelined_wls(p, d, &g0, &p0)) {
                g2b_tile_xfer_t tx0;
                size_t nb0 = 0;
                if (g2b_pack_tile_wls(p, d, todo_tiles[0], &g0, &p0, base_sliced, base_lo, base_hi,
                                      &tx0, NULL, &nb0) == VN_OK) {
                    wls_eligible = 1;
                    int ext_ok = 1;
                    for (int X = 0; X < tx0.n_det; X++) {
                        if ((size_t)tx0.n_sft[X] * (size_t)tx0.n_ext[X] * sizeof(float2) > g2b_max_ext_bytes()) ext_ok = 0;
                    }
                    if (nb0 <= g2b_max_pin_slot() && ext_ok) wls_fast = 1;
                }
            }
        }

        if (wls_eligible) {
            st = g2b_ensure_static_data(d, hdr.dsha, (cudaStream_t)vn_gpu_stream_xfer(), &stats.h2d_bytes, &stats.h2d_ms);
            if (st != VN_OK) goto cleanup;
        }

        /* Path A: Multi-tile batching for small tiles (B >= 2). */
        int32_t wave_B = (wls_fast && n_todo >= 2 && est.recommended_batch >= 2) ? est.recommended_batch : 1;
        if (wave_B >= 2) {
            if (est.sft_bytes > 0) {
                int32_t cap_dma = (int32_t)((32ULL << 20) / est.sft_bytes);
                if (cap_dma < 2) cap_dma = 2;
                if (wave_B > cap_dma) wave_B = cap_dma;
            }
            if (n_todo >= 6) {
                int32_t cap_pipe = (int32_t)(n_todo / 3);
                if (cap_pipe < 2) cap_pipe = 2;
                if (wave_B > cap_pipe) wave_B = cap_pipe;
            }
            if (wave_B > n_todo) wave_B = (int32_t)n_todo;
        }
        if (wave_B >= 2) {
            stats.batch_size = wave_B;
            stats.double_buffered = (n_todo > wave_B && est.can_double_buffer) ? 1 : 0;
            g2b_wave_xfer_t wxs[2];
            memset(wxs, 0, sizeof wxs);
            int32_t b0 = (int32_t)((wave_B <= n_todo) ? wave_B : n_todo);
            st = g2b_prefetch_small_wave(p, d, todo_tiles, b0, 0, base_sliced, base_lo, base_hi, &wxs[0], &stats);
            for (int64_t idx = 0, w = 0; idx < n_todo && st == VN_OK; idx += wave_B, w++) {
                int slot = (int)(w & 1);
                int32_t cur_B = wxs[slot].B;
                int64_t next_idx = idx + cur_B;
                int32_t next_B = (next_idx < n_todo)
                                     ? (int32_t)((next_idx + wave_B <= n_todo) ? wave_B : (n_todo - next_idx))
                                     : 0;
                vn_tile_result *w_outs[G2B_MAX_BATCH] = {0};
                st = g2b_compute_small_wave(p, d, &wxs[slot], slot,
                                            next_B > 0 ? (todo_tiles + next_idx) : NULL, next_B,
                                            next_B > 0 ? &wxs[slot ^ 1] : NULL,
                                            &o, w2, &hdr, have_d_span, d_lo, d_hi,
                                            base_sliced, base_lo, base_hi, wls_eligible, stage_sync,
                                            arena_limit, w_outs, &stats);
                if (st == VN_OK) {
                    for (int32_t b = 0; b < cur_B; b++) outs[todo_pos[idx + b]] = w_outs[b];
                }
            }
        } else if (wls_fast && n_todo >= 2 && est.can_double_buffer) {
            /* Path B: 2-Stream Double-Buffered Pipelining across tiles */
            stats.double_buffered = 1;
            g2b_tile_xfer_t txs[2];
            memset(txs, 0, sizeof txs);
            cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();

            g2b_prefetch_ctx_t pctx0 = {p, d, todo_tiles, n_todo, 0, 0, base_sliced, base_lo, base_hi, &txs[0], &stats, 0};
            st = g2b_prefetch_next_cb(&pctx0);
            if (st != VN_OK) goto cleanup;

            for (int64_t idx = 0; idx < n_todo && st == VN_OK; idx++) {
                int cur = (int)(idx & 1);
                int nxt = (int)((idx + 1) & 1);
                int64_t tid = todo_tiles[idx];
                double tw0 = g2b_now_ns(), tc0 = g2b_cpu_ns();

                vn_arena *A = NULL;
                if ((st = vn_arena_create(arena_limit, &A)) != VN_OK) break;
                vn_tile_counters tc;
                memset(&tc, 0, sizeof tc);
                tc.n_stages = p->n_stages;
                vn_bandseries bs;
                memset(&bs, 0, sizeof bs);
                vn_tile_geom geom;
                vn_prep_spec prep = p->prep;

                if (txs[cur].valid) {
                    geom = txs[cur].geom;
                    prep = txs[cur].prep;
                    double wait0 = g2b_now_ns();
                    int h2d_ready = (cudaEventQuery(g_pipe.ev_h2d_end[cur]) == cudaSuccess);
                    cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[cur], 0);
                    if (!h2d_ready) {
                        cudaEventSynchronize(g_pipe.ev_h2d_end[cur]);
                        stats.exposed_xfer_ms += (g2b_now_ns() - wait0) * 1e-6;
                    }
                    float dma_ms = 0.0f;
                    if (cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[cur], g_pipe.ev_h2d_end[cur]) == cudaSuccess) {
                        stats.h2d_ms += (double)dma_ms;
                    }
                    st = g2b_run_prep_wls_from_dev(&txs[cur], g_pipe.d_in[cur], cur, A, &bs, &tc.prep, &stats.prep_ms);
                    txs[cur].valid = 0;
                } else {
                    if ((st = vn_plan_tile(p, d, tid, &geom)) == VN_OK) {
                        double tfs = vn_x_tile_fs(p, &geom);
                        if (tfs < 0.0) st = VN_ECONFORM;
                        else {
                            if (geom.band_hz > 0.0) prep.fs_over_band = tfs / geom.band_hz;
                            if (base_sliced) {
                                st = g2b_prep_bandseries_span_gpu(p, d, tid, &geom, &prep, hdr.dsha, base_lo, base_hi, base_sliced,
                                                                  0, A, &bs, &tc.prep, &stats);
                            } else {
                                double tp0 = g2b_now_ns();
                                st = vn_prep_bandseries(d, &prep, &p->box, &geom, A, &bs, &tc.prep);
                                stats.prep_ms += (g2b_now_ns() - tp0) * 1e-6;
                            }
                        }
                    }
                }
                if (st == VN_OK && w2 && w2->inject && w2->n_inject > 0) {
                    double ti0 = g2b_now_ns();
                    st = g2b_inject_bandseries_gpu(&bs, p, &geom, w2->inject, w2->n_inject);
                    tc.prep.ns[VN_P_EXEC] += g2b_now_ns() - ti0;
                }
                if (st != VN_OK) { g2b_evict_bandseries(&bs, NULL); vn_arena_destroy(A); break; }

                g2b_prefetch_ctx_t pctx_nxt = {p, d, todo_tiles, n_todo, idx + 1, nxt,
                                               base_sliced, base_lo, base_hi, &txs[nxt], &stats, 0};
                if (idx + 1 < n_todo) {
                    st = g2b_prefetch_next_cb(&pctx_nxt);
                    if (st != VN_OK) {
                        g2b_evict_bandseries(&bs, NULL);
                        vn_arena_destroy(A);
                        break;
                    }
                }

                g2b_dev_ctx_t dctx = {&stats, wls_eligible, 0, stage_sync, NULL, NULL};
                size_t peak0 = vn_arena_peak(A);
                st = vn_x_run_tile_stages(&vn_x_prims_real, p, d, &prep, &geom, tid, &o, w2, &hdr,
                                          have_d_span, d_lo, d_hi, 1, 0, arena_limit, &A, &bs, &tc,
                                          tw0, tc0, 0, peak0, &g_gpu_dev_ops, &dctx, &outs[todo_pos[idx]]);
                vn_arena_destroy(A);
            }
        } else {
            /* Path C: Single-tile or non-WLS / tight-VRAM whole-tile GPU resident path */
            for (int64_t idx = 0; idx < n_todo && st == VN_OK; idx++) {
                int64_t tid = todo_tiles[idx];
                double tw0 = g2b_now_ns(), tc0 = g2b_cpu_ns();
                vn_tile_geom geom;
                if ((st = vn_plan_tile(p, d, tid, &geom)) != VN_OK) break;

                vn_arena *A = NULL;
                if ((st = vn_arena_create(arena_limit, &A)) != VN_OK) break;
                vn_tile_counters tc;
                memset(&tc, 0, sizeof tc);
                tc.n_stages = p->n_stages;
                vn_bandseries bs;
                memset(&bs, 0, sizeof bs);

                vn_prep_spec prep = p->prep;
                double tfs = vn_x_tile_fs(p, &geom);
                if (tfs < 0.0) {
                    vn_x_set_error("tile %lld: spectra providers have no compatible FFT size class rate (I10)",
                                   (long long)tid);
                    st = VN_ECONFORM;
                    vn_arena_destroy(A);
                    break;
                }
                if (geom.band_hz > 0.0) prep.fs_over_band = tfs / geom.band_hz;

                if (wls_fast) {
                    g2b_tile_xfer_t tx;
                    size_t need_b = 0;
                    if (g2b_pack_tile_wls(p, d, tid, &geom, &prep, base_sliced, base_lo, base_hi,
                                          &tx, NULL, &need_b) == VN_OK &&
                        need_b <= g2b_max_pin_slot() && g2b_ensure_slot(0, need_b) == VN_OK &&
                        g2b_pack_tile_wls_fill(d, &tx, g_pipe.h_pin[0]) == VN_OK) {
                        cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
                        cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
                        cudaEventRecord(g_pipe.ev_h2d_start[0], xfer);
                        cudaMemcpyAsync(g_pipe.d_in[0], g_pipe.h_pin[0], need_b, cudaMemcpyHostToDevice, xfer);
                        cudaEventRecord(g_pipe.ev_h2d_end[0], xfer);
                        cudaStreamWaitEvent(comp, g_pipe.ev_h2d_end[0], 0);
                        stats.h2d_bytes += (uint64_t)need_b;
                        st = g2b_run_prep_wls_from_dev(&tx, g_pipe.d_in[0], 0, A, &bs, &tc.prep, &stats.prep_ms);
                        cudaEventSynchronize(g_pipe.ev_h2d_end[0]);
                        float dma_ms = 0.0f;
                        if (cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[0], g_pipe.ev_h2d_end[0]) == cudaSuccess) {
                            stats.h2d_ms += (double)dma_ms;
                            stats.exposed_xfer_ms += (double)dma_ms;
                        }
                        if (need_b > (64ULL << 20) && vn_gpu_vram_budget() < (12ULL << 30)) {
                            cudaEventSynchronize(g_pipe.ev_consumed[0]);
                            vn_gpu_free(g_pipe.d_in[0], g_pipe.d_in_cap[0]);
                            g_pipe.d_in[0] = NULL;
                            g_pipe.d_in_cap[0] = 0;
                        }
                    } else if (base_sliced) {
                        st = g2b_prep_bandseries_span_gpu(p, d, tid, &geom, &prep, hdr.dsha, base_lo, base_hi, base_sliced,
                                                          0, A, &bs, &tc.prep, &stats);
                    } else {
                        double tp0 = g2b_now_ns();
                        st = vn_prep_bandseries(d, &prep, &p->box, &geom, A, &bs, &tc.prep);
                        stats.prep_ms += (g2b_now_ns() - tp0) * 1e-6;
                        stats.h2d_bytes += (uint64_t)est.sft_bytes;
                    }
                } else if (wls_eligible) {
                    st = g2b_run_prep_wls_perdet_streamed(p, d, tid, &geom, &prep, base_sliced, base_lo, base_hi,
                                                          A, &bs, &tc.prep, &stats);
                    if (st == VN_ENOTIMPL) {
                        if (base_sliced) {
                            st = g2b_prep_bandseries_span_gpu(p, d, tid, &geom, &prep, hdr.dsha, base_lo, base_hi, base_sliced,
                                                              wls_eligible, A, &bs, &tc.prep, &stats);
                        } else {
                            st = g2b_run_prep_wls_chunked_streamed(p, d, tid, &geom, &prep, 0, 0.0, 0.0,
                                                                   A, &bs, &tc.prep, &stats);
                            if (st == VN_ENOTIMPL) {
                                double tp0 = g2b_now_ns();
                                st = vn_prep_bandseries(d, &prep, &p->box, &geom, A, &bs, &tc.prep);
                                stats.prep_ms += (g2b_now_ns() - tp0) * 1e-6;
                                stats.h2d_bytes += (uint64_t)est.sft_bytes;
                            }
                        }
                    }
                } else {
                    if (base_sliced) {
                        st = g2b_prep_bandseries_span_gpu(p, d, tid, &geom, &prep, hdr.dsha, base_lo, base_hi, base_sliced,
                                                          0, A, &bs, &tc.prep, &stats);
                    } else {
                        double tp0 = g2b_now_ns();
                        st = vn_prep_bandseries(d, &prep, &p->box, &geom, A, &bs, &tc.prep);
                        stats.prep_ms += (g2b_now_ns() - tp0) * 1e-6;
                        if (st == VN_OK && prep.resampler != VN_RESAMP_WLS) {
                            double x_before = stats.h2d_ms;
                            st = g2b_upload_host_bandseries_once(&bs, 0, &stats.h2d_bytes, &stats.h2d_ms);
                            stats.exposed_xfer_ms += (stats.h2d_ms - x_before);
                        }
                    }
                }
                if (st == VN_OK && w2 && w2->inject && w2->n_inject > 0) {
                    double ti0 = g2b_now_ns();
                    st = g2b_inject_bandseries_gpu(&bs, p, &geom, w2->inject, w2->n_inject);
                    tc.prep.ns[VN_P_EXEC] += g2b_now_ns() - ti0;
                }
                if (st != VN_OK) {
                    const char *prev = vn_x_last_error();
                    if (prev && prev[0]) {
                        char detail[2560];
                        snprintf(detail, sizeof detail, "%s", prev);
                        vn_x_set_error("tile %lld: prep: %s (%s)", (long long)tid, vn_strerror(st), detail);
                    } else {
                        vn_x_set_error("tile %lld: prep: %s", (long long)tid, vn_strerror(st));
                    }
                    g2b_evict_bandseries(&bs, NULL);
                    vn_arena_destroy(A);
                    break;
                }

                g2b_dev_ctx_t dctx = {&stats, wls_eligible, 0, stage_sync, NULL, NULL};
                size_t peak0 = vn_arena_peak(A);
                st = vn_x_run_tile_stages(&vn_x_prims_real, p, d, &prep, &geom, tid, &o, w2, &hdr,
                                          have_d_span, d_lo, d_hi, 1, 0, arena_limit, &A, &bs, &tc,
                                          tw0, tc0, 0, peak0, &g_gpu_dev_ops, &dctx, &outs[todo_pos[idx]]);
                vn_arena_destroy(A);
            }
        }
    }

cleanup:
    vn_gpu_sync();
    stats.vram_peak_bytes = vn_gpu_vram_peak();
    stats.wall_ms = (g2b_now_ns() - wall_start) * 1e-6;
    /* Estimate compact survivor D2H time from measured PCIe Gen1 1.81 GB/s bandwidth if tiny */
    stats.d2h_ms = (double)stats.d2h_bytes / (1.81e9) * 1e3;
    stats.exposed_xfer_ms += stats.d2h_ms;
    stats.compute_ms = (stats.wall_ms > stats.exposed_xfer_ms) ? (stats.wall_ms - stats.exposed_xfer_ms) : 0.0;

    g2b_release_slot_buffers(0);
    vn_gpu_set_resident_mode(prev_res_mode);
    vn_gpu_set_active_backend(prev_backend);
    vn_gpu_tile_end();
    vn_prec_restore(saved_csr);
    omp_set_num_threads(old_threads);

    vn_gpu_exec_record_stats(&stats);
    if (stats_out) *stats_out = stats;

    free(todo_tiles);
    free(todo_pos);
    if (st != VN_OK) {
        for (int64_t i = 0; i < n_tiles; i++) {
            vn_tile_result_free(outs[i]);
            outs[i] = NULL;
        }
        return st;
    }
    return VN_OK;
}

extern "C" vn_status vn_gpu_execute_tiles(const vn_plan *p, const vn_data *d, const int64_t *tiles, int64_t n_tiles,
                                          const vn_exec_opts *opts, vn_tile_result **outs,
                                          vn_gpu_exec_stats *stats_out) {
    return vn_gpu_execute_tiles_ex(p, d, tiles, n_tiles, opts, NULL, outs, stats_out);
}

extern "C" vn_status vn_gpu_execute_tile_w2(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                            const void *w2_ptr, vn_tile_result **out) {
    if (!out) return VN_EINVAL;
    *out = NULL;
    return vn_gpu_execute_tiles_ex(p, d, &tile, 1, opts, (const vn_x_exec_w2 *)w2_ptr, out, NULL);
}

extern "C" vn_status vn_gpu_execute_tile(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                         vn_tile_result **out) {
    if (!out) return VN_EINVAL;
    *out = NULL;
    return vn_gpu_execute_tiles_ex(p, d, &tile, 1, opts, NULL, out, NULL);
}

/* Kernel-by-kernel GPU execution (mode=0): runs identical CUDA kernels through unified exec.c
 * orchestration with exact byte-for-byte unpinned pageable-host PCIe D2H/H2D round-trips at every
 * kernel boundary and records hardware CUDA-event transfer time in vn_gpu_exec_last_stats(). */
extern "C" vn_status vn_gpu_execute_tile_kbk_w2(const vn_plan *p, const vn_data *d, int64_t tile,
                                                const vn_exec_opts *opts, const void *w2_ptr, vn_tile_result **out) {
    if (!p || !d || !out) return VN_EINVAL;
    *out = NULL;
    if (!vn_gpu_available()) return VN_EBACKEND;

    const vn_x_exec_w2 *w2 = (const vn_x_exec_w2 *)w2_ptr;
    vn_exec_opts o;
    memset(&o, 0, sizeof o);
    if (opts) o = *opts;

    vn_x_exec_hdr hdr;
    vn_status st = vn_x_exec_validate_hdr(&vn_x_prims_real, p, d, &o, &hdr);
    if (st != VN_OK) return st;
    if (hdr.use_ck) {
        vn_tile_result *r = NULL;
        vn_status cs = vn_x_checkpoint_read(o.checkpoint_dir, p, tile, hdr.dsha, hdr.csha, &r);
        if (cs == VN_EHASH) return VN_EHASH;
        if (cs == VN_OK) {
            r->conf.plan_hash_ok = hdr.plan_ok;
            r->conf.data_hash_ok = hdr.data_ok;
            r->conf.certified = hdr.plan_ok && hdr.data_ok && r->conf.counts_ok && r->conf.thresholds_ok;
            *out = r;
            return VN_OK;
        }
    }

    vn_tile_geom geom;
    if ((st = vn_plan_tile(p, d, tile, &geom)) != VN_OK) return st;

    double wall_start = g2b_now_ns(), tc0 = g2b_cpu_ns();
    vn_gpu_exec_stats stats;
    memset(&stats, 0, sizeof stats);
    stats.n_tiles = 1;
    stats.mode = VN_GPU_EXEC_KERNEL_BY_KERNEL;
    stats.batch_size = 1;

    int old_threads = omp_get_max_threads();
    omp_set_num_threads(1);
    const unsigned int saved_csr = vn_prec_save();
    vn_prec_thread_init();

    vn_backend prev_backend = vn_gpu_get_active_backend();
    int prev_res_mode = vn_gpu_is_resident_mode();
    size_t arena_limit = o.arena_bytes ? o.arena_bytes : (size_t)p->max_ram_bytes;
    const int stage_sync = (getenv("VN_GPU_STAGE_SYNC") && atoi(getenv("VN_GPU_STAGE_SYNC")) != 0) ? 1 : 0;

    vn_gpu_tile_begin();
    vn_gpu_set_active_backend(VN_BACKEND_GPU);
    vn_gpu_set_resident_mode(1);
    if ((st = g2b_pipe_init_events()) != VN_OK) goto kbk_cleanup;

    {
        vn_gpu_vram_est est;
        memset(&est, 0, sizeof est);
        vn_gpu_plan_tile_vram_est(p, d, tile, &est);
        stats.vram_budget_bytes = est.budget_bytes;

        vn_arena *A = NULL;
        if ((st = vn_arena_create(arena_limit, &A)) != VN_OK) goto kbk_cleanup;
        vn_tile_counters tc;
        memset(&tc, 0, sizeof tc);
        tc.n_stages = p->n_stages;
        vn_bandseries bs;
        memset(&bs, 0, sizeof bs);

        vn_prep_spec prep = p->prep;
        double tfs = vn_x_tile_fs(p, &geom);
        if (tfs < 0.0) { st = VN_ECONFORM; vn_arena_destroy(A); goto kbk_cleanup; }
        if (geom.band_hz > 0.0) prep.fs_over_band = tfs / geom.band_hz;

        int have_d_span = 0, base_sliced = 0;
        double d_lo = 0.0, d_hi = 0.0, base_lo = 0.0, base_hi = 0.0;
        vn_x_data_base_span(&vn_x_prims_real, p, d, &have_d_span, &d_lo, &d_hi, &base_sliced, &base_lo, &base_hi);

        int wls_ok = g2b_can_use_pipelined_wls(p, d, &geom, &prep);
        if (wls_ok) {
            st = g2b_ensure_static_data(d, hdr.dsha, (cudaStream_t)vn_gpu_stream_xfer(), &stats.h2d_bytes, &stats.h2d_ms);
            if (st == VN_OK) {
                g2b_tile_xfer_t tx;
                size_t need_b = 0;
                if (g2b_pack_tile_wls(p, d, tile, &geom, &prep, base_sliced, base_lo, base_hi,
                                      &tx, NULL, &need_b) == VN_OK &&
                    need_b <= g2b_max_pin_slot() && g2b_ensure_slot(0, need_b) == VN_OK &&
                    g2b_pack_tile_wls_fill(d, &tx, g_pipe.h_pin[0]) == VN_OK) {
                    cudaStream_t comp = (cudaStream_t)vn_gpu_stream_compute();
                    cudaEventRecord(g_pipe.ev_h2d_start[0], comp);
                    cudaMemcpyAsync(g_pipe.d_in[0], g_pipe.h_pin[0], need_b, cudaMemcpyHostToDevice, comp);
                    cudaEventRecord(g_pipe.ev_h2d_end[0], comp);
                    cudaEventSynchronize(g_pipe.ev_h2d_end[0]);
                    float dma_ms = 0.0f;
                    if (cudaEventElapsedTime(&dma_ms, g_pipe.ev_h2d_start[0], g_pipe.ev_h2d_end[0]) == cudaSuccess) {
                        stats.h2d_ms += (double)dma_ms;
                        stats.exposed_xfer_ms += (double)dma_ms;
                    }
                    stats.h2d_bytes += (uint64_t)need_b;
                    st = g2b_run_prep_wls_from_dev(&tx, g_pipe.d_in[0], 0, A, &bs, &tc.prep, &stats.prep_ms);
                    cudaStreamSynchronize(comp);
                    g2b_release_slot_buffers(0);
                } else {
                    st = g2b_run_prep_wls_perdet_streamed(p, d, tile, &geom, &prep, base_sliced, base_lo, base_hi,
                                                          A, &bs, &tc.prep, &stats);
                }
            }
        } else if (base_sliced) {
            st = g2b_prep_bandseries_span_gpu(p, d, tile, &geom, &prep, hdr.dsha, base_lo, base_hi, base_sliced,
                                              0, A, &bs, &tc.prep, &stats);
        } else {
            double tp0 = g2b_now_ns();
            st = vn_prep_bandseries(d, &prep, &p->box, &geom, A, &bs, &tc.prep);
            stats.prep_ms += (g2b_now_ns() - tp0) * 1e-6;
            if (st == VN_OK && prep.resampler != VN_RESAMP_WLS) {
                double x0 = stats.h2d_ms;
                st = g2b_upload_host_bandseries_once(&bs, 0, &stats.h2d_bytes, &stats.h2d_ms);
                stats.exposed_xfer_ms += (stats.h2d_ms - x0);
            }
        }
        if (st == VN_OK && w2 && w2->inject && w2->n_inject > 0) {
            double ti0 = g2b_now_ns();
            st = g2b_inject_bandseries_gpu(&bs, p, &geom, w2->inject, w2->n_inject);
            tc.prep.ns[VN_P_EXEC] += g2b_now_ns() - ti0;
        }
        if (st == VN_OK && prep.resampler == VN_RESAMP_WLS) {
            /* Kernel-by-kernel baseline: copy bandseries (re, im, weight, valid) to unpinned host RAM after prep */
            size_t re_b = sizeof(float) * (size_t)bs.n_det * (size_t)bs.n_chan * (size_t)bs.stride;
            size_t w_rows = bs.merged ? 3u : (size_t)bs.n_det * 2u;
            size_t w_b = bs.weight ? (sizeof(float) * w_rows * (size_t)bs.stride) : 0;
            size_t v_b = bs.valid ? (sizeof(uint64_t) * (size_t)bs.n_det * (size_t)((bs.n_samp + 63) / 64)) : 0;
            if (st == VN_OK && re_b) st = g2b_kbk_pcie_xfer(vn_gpu_res_find(bs.re, re_b), re_b, 1, &stats);
            if (st == VN_OK && re_b) st = g2b_kbk_pcie_xfer(vn_gpu_res_find(bs.im, re_b), re_b, 1, &stats);
            if (st == VN_OK && w_b)  st = g2b_kbk_pcie_xfer(vn_gpu_res_find(bs.weight, w_b), w_b, 1, &stats);
            if (st == VN_OK && v_b)  st = g2b_kbk_pcie_xfer(vn_gpu_res_find(bs.valid, v_b), v_b, 1, &stats);
        }
        if (st == VN_OK) {
            g2b_dev_ctx_t dctx = {&stats, wls_ok, 1, stage_sync, NULL, NULL};
            size_t peak0 = vn_arena_peak(A);
            st = vn_x_run_tile_stages(&vn_x_prims_real, p, d, &prep, &geom, tile, &o, w2, &hdr,
                                      have_d_span, d_lo, d_hi, 1, 0, arena_limit, &A, &bs, &tc,
                                      wall_start, tc0, 0, peak0, &g_gpu_dev_ops, &dctx, out);
        } else {
            g2b_evict_bandseries(&bs, NULL);
        }
        vn_arena_destroy(A);
    }

kbk_cleanup:
    vn_gpu_sync();
    stats.vram_peak_bytes = vn_gpu_vram_peak();
    stats.wall_ms = (g2b_now_ns() - wall_start) * 1e-6;
    stats.compute_ms = (stats.wall_ms > stats.exposed_xfer_ms) ? (stats.wall_ms - stats.exposed_xfer_ms) : 0.0;

    g2b_release_slot_buffers(0);
    vn_gpu_set_resident_mode(prev_res_mode);
    vn_gpu_set_active_backend(prev_backend);
    vn_gpu_tile_end();
    vn_prec_restore(saved_csr);
    omp_set_num_threads(old_threads);
    vn_gpu_exec_record_stats(&stats);
    return st;
}

extern "C" vn_status vn_gpu_execute_tile_kbk(const vn_plan *p, const vn_data *d, int64_t tile, const vn_exec_opts *opts,
                                             vn_tile_result **out) {
    return vn_gpu_execute_tile_kbk_w2(p, d, tile, opts, NULL, out);
}
