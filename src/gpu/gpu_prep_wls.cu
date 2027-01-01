/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gpu_prep_wls.cu -- CUDA implementation of the barycentring pass (`pass/wls/cuda_wls`, Lever 4).
 *
 * fp32-tolerance equivalent of src/prep/bandseries.c (WLS 12-tap and 16-tap):
 *  1. Per-detector SFT bin read (arrays or SFT v3 files), fp64 ingress rescale (known floor or
 *     running median) & line masks, batched cuFFT inverse C2C, GPU halo extension (PAD=40) with
 *     exact fp64 heterodyne correction across contiguous SFTs into coalesced float2 pieces.
 *  2. Fused D=1 barycentric WLS resampling + quadratic/exact fp64 timing & phase + antenna weights
 *     + multi-detector merge + warp-ballot 64-bit validity bitmask in ONE kernel (zero intermediate
 *     DRAM traffic). Also supports D > 1 Kaiser low-pass + decimation.
 *  3. In resident mode (vn_gpu_is_resident_mode()), output bandseries (re, im, weight, valid) stay
 *     100% GPU-resident via vn_gpu_res_alloc_out/commit_out with zero D2H copy for downstream GPU
 *     spectra kernels (fstat_seg, fft_seg, dib, h4, sc_a).
 */
#include <cuda_runtime.h>
#include <cufft.h>

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "gpu_internal.h"
#include "gpu_cufft_cache.h"
#include "../prep/mask_fill.h"

extern "C" {
#include "../prep/prep_internal.h"
}

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define VN_GPU_PAD          40
#define VN_GPU_BLK          64
#define VN_GPU_SINC_REF_H   32
#define VN_GPU_LP_ATTEN_DB  90.0
#define VN_GPU_FMAX12       0.25
#define VN_GPU_FMAX16       0.30
#define VN_GPU_SUPPORT_BINS 8

/* ---- host helpers matching src/prep/bandseries.c ---------------------------------------------------------------- */
static int64_t gpu_nice_size(int64_t x) {
    static const int r[4] = {1, 3, 5, 9};
    int64_t best = INT64_MAX;
    for (int i = 0; i < 4; i++) {
        int64_t n = r[i];
        while (n < x) n *= 2;
        if (n < best) best = n;
    }
    return best;
}

/* ---- device timing & phase helpers (fp64, exact match to src/prep/timing.c & bandseries.c) ---------------------- */
typedef struct {
    const double *delay;
    const double *ddelay;
    int64_t n;
    double t0_gps;
    double dt;
} vn_gpu_timing_t;

typedef struct {
    int32_t det;
    double f_lo, f_hi;
    double t_lo, t_hi;
} vn_gpu_mask_t;

__device__ __forceinline__ double dev_frac_prod(double a, double b) {
    double p = a * b;
    double e = fma(a, b, -p);
    double f = p - floor(p);
    return f + e;
}

__device__ __forceinline__ double dev_track_phase(double fc, double fd, double fdd, double t) {
    double c = dev_frac_prod(fc, t) + dev_frac_prod(0.5 * fd * t, t) + dev_frac_prod(fdd * t * t / 6.0, t);
    return c - floor(c);
}

__device__ __forceinline__ double dev_timing_delay(const vn_gpu_timing_t &tt, double t) {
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

__device__ __forceinline__ double dev_timing_det_time(const vn_gpu_timing_t &tt, double tau) {
    double d = dev_timing_delay(tt, tau);
    double t = tau - d;
    #pragma unroll
    for (int it = 0; it < 4; it++) {
        d = dev_timing_delay(tt, t);
        t = tau - d;
    }
    return t;
}

__device__ __forceinline__ int32_t dev_sft_index(const double *__restrict__ ts, int64_t n_sft, double T,
                                                 double t_det) {
    int64_t a = 0, b = n_sft;
    while (a < b) {
        int64_t m = (a + b) >> 1;
        if (ts[m] <= t_det) a = m + 1;
        else b = m;
    }
    int64_t i = a - 1;
    if (i < 0 || t_det >= ts[i] + T) return -1;
    return (int32_t)i;
}

__device__ __forceinline__ float2 dev_wls_interp_n0u(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                                     int32_t al, int64_t n0, float u, int32_t ntap,
                                                     const float *__restrict__ wls) {
    if (n0 < -VN_GPU_PAD + VN_GPU_SINC_REF_H || n0 > n_fft + VN_GPU_PAD - VN_GPU_SINC_REF_H - 1) {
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
    const float2 *src = ext + (size_t)al * (size_t)n_ext + (size_t)(VN_GPU_PAD + n0 - W + 1);

    float sr = 0.0f, si = 0.0f;
    if (ntap == 12) {
        #pragma unroll
        for (int m = 0; m < 12; m++) {
            float km = fmaf(nu, __ldg(k1 + m), om * __ldg(k0 + m));
            float2 v = __ldg(src + m);
            sr = fmaf(v.x, km, sr);
            si = fmaf(v.y, km, si);
        }
    } else {
        #pragma unroll
        for (int m = 0; m < 16; m++) {
            float km = fmaf(nu, __ldg(k1 + m), om * __ldg(k0 + m));
            float2 v = __ldg(src + m);
            sr = fmaf(v.x, km, sr);
            si = fmaf(v.y, km, si);
        }
    }
    return make_float2(sr, si);
}

__device__ __forceinline__ float2 dev_wls_interp(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                                 int32_t al, double x, int32_t ntap,
                                                 const float *__restrict__ wls) {
    double fl = floor(x);
    return dev_wls_interp_n0u(ext, n_fft, n_ext, al, (int64_t)fl, (float)(x - fl), ntap, wls);
}

/* ---- Stage 1a-rm kernel: exact fp64 running-median noise estimation + O(1) static line masks on GPU -------------- *
 * 1 warp (32 threads) per SFT `al`, each lane sliding an exact sorted window of `mwin` doubles in bank-conflict-free *
 * shared memory `s_work[i * 32 + tid]`. WRITE_FFT=0 outputs per-SFT `sqrtw_out[al]`; WRITE_FFT=1 writes scaled,      *
 * line-masked bins directly into strided `ext_buf` (zero host `rm_fft_in` allocation or H2D copy).                   *
 * fill != 0 (prep.mask_fill = "noise"): masked bins get vn_mf_value (mask_fill.h) evaluated on the device;            *
 * a value whose fp32 rounding is not certain to equal the host's (vn_mf_round_safe) is listed in fix_list[] (packed  *
 * al << 32 | idx, up to fix_cap; *fix_cnt counts all) for exact host recomputation (vn__rm_fill_fixup).               *
 * fill == 2 lists every fill bin (VN_GPU_RM_FILL_FIXALL test mode).                                                  */
template <int WRITE_FFT>
__global__ void k_prep_rm_run(const float2 *__restrict__ raw, int32_t n_read,
                              const int32_t *__restrict__ rlo, const int32_t *__restrict__ rn,
                              const int64_t *__restrict__ k_c, const double *__restrict__ t_start,
                              const uint8_t *__restrict__ static_mask, int64_t k_min, int64_t k_max,
                              const vn_gpu_mask_t *__restrict__ tlim_masks, int32_t n_tlim,
                              const vn_gpu_mask_t *__restrict__ all_masks, int32_t n_all_masks, int32_t det_X,
                              int32_t n_sft, int32_t n_half, int32_t mb, int32_t mwin,
                              int64_t n_fft, int64_t n_ext, double T, double bias, const double *__restrict__ div_arr,
                              double inv_sqrt_n,
                              double *__restrict__ sqrtw_out, cufftComplex *__restrict__ ext_buf,
                              int32_t fill, uint64_t fill_seed, unsigned int *__restrict__ fix_cnt,
                              unsigned long long *__restrict__ fix_list, unsigned int fix_cap) {
    extern __shared__ double s_work[];
    const int32_t al = (int32_t)blockIdx.x;
    const int32_t tid = (int32_t)threadIdx.x;
    if (al >= n_sft) return;

    const int32_t nr = rn[al];
    const int32_t rlo_a = rlo[al];
    const int64_t kc_a = k_c[al];
    const int32_t n_tot = 2 * n_half + 1;
    const int32_t idx0 = (int32_t)(((int64_t)n_tot * (int64_t)tid) / 32);
    const int32_t idx1 = (int32_t)(((int64_t)n_tot * (int64_t)(tid + 1)) / 32);
    const float2 *row = raw + (size_t)al * (size_t)n_read;
    const double ts_a = (WRITE_FFT && t_start) ? t_start[al] : 0.0;
    cufftComplex *dst = WRITE_FFT ? (ext_buf + (size_t)al * (size_t)n_ext + VN_GPU_PAD) : NULL;

    double local_sum = 0.0;
    if (idx0 < idx1 && nr > 0) {
        int32_t w = (mwin > nr) ? nr : mwin;
        if (w < 1) w = 1;
        int32_t j0 = idx0 + mb - rlo_a;
        int32_t lo = j0 - (w >> 1);
        if (lo < 0) lo = 0;
        if (lo > nr - w) lo = nr - w;

        #define RM_WK(ii) s_work[(size_t)(ii) * 32u + (size_t)tid]
        for (int32_t i = 0; i < w; i++) {
            float2 v = row[lo + i];
            RM_WK(i) = (double)v.x * (double)v.x + (double)v.y * (double)v.y;
        }
        /* insertion sort of initial window (exact match to vn__running_median) */
        for (int32_t i = 1; i < w; i++) {
            double v = RM_WK(i);
            int32_t j = i - 1;
            while (j >= 0 && RM_WK(j) > v) {
                RM_WK(j + 1) = RM_WK(j);
                j--;
            }
            RM_WK(j + 1) = v;
        }

        for (int32_t idx = idx0; idx < idx1; idx++) {
            const int32_t j = idx + mb - rlo_a;
            int32_t want = j - (w >> 1);
            if (want < 0) want = 0;
            if (want > nr - w) want = nr - w;
            while (lo < want) {
                float2 vrm = row[lo], vad = row[lo + w];
                double rm = (double)vrm.x * (double)vrm.x + (double)vrm.y * (double)vrm.y;
                double ad = (double)vad.x * (double)vad.x + (double)vad.y * (double)vad.y;
                if (ad != rm) {
                    int32_t a = 0, b = w - 1;
                    while (a < b) {
                        int32_t m = (a + b) >> 1;
                        if (RM_WK(m) < rm) a = m + 1;
                        else b = m;
                    }
                    if (ad > rm) {
                        int32_t l = a + 1, r = w;
                        while (l < r) {
                            int32_t m = (l + r) >> 1;
                            if (RM_WK(m) < ad) l = m + 1;
                            else r = m;
                        }
                        int32_t dpos = l - 1;
                        for (int32_t s = a; s < dpos; s++) RM_WK(s) = RM_WK(s + 1);
                        RM_WK(dpos) = ad;
                    } else {
                        int32_t l = 0, r = a;
                        while (l < r) {
                            int32_t m = (l + r) >> 1;
                            if (RM_WK(m) < ad) l = m + 1;
                            else r = m;
                        }
                        for (int32_t s = a; s > l; s--) RM_WK(s) = RM_WK(s - 1);
                        RM_WK(l) = ad;
                    }
                }
                lo++;
            }
            /* div_arr == NULL or div_arr[al] < 0: legacy LAL floor (vn__running_median / vn__rngmed_bias);
             * div_arr[al] > 0: unbiased floor = vn__running_median_loo (lower median of the window WITHOUT the bin itself)
             * divided by vn__rm_unbiased_bias (host value per SFT), = vn__rm_floor mode 1 */
            const double dv = div_arr ? div_arr[al] : -bias;
            double med_j;
            if (dv > 0.0) {
                const float2 sv = row[j];
                const double self = (double)sv.x * (double)sv.x + (double)sv.y * (double)sv.y;
                if (w < 3) {
                    med_j = self;
                } else {
                    const int32_t q = (w - 2) / 2;
                    int32_t a = 0, b = w;
                    while (a < b) {
                        int32_t m = (a + b) >> 1;
                        if (RM_WK(m) < self) a = m + 1;
                        else b = m;
                    }
                    med_j = (a <= q) ? RM_WK(q + 1) : RM_WK(q);
                }
            } else {
                med_j = (w & 1) ? RM_WK(w >> 1) : 0.5 * (RM_WK((w >> 1) - 1) + RM_WK(w >> 1));
            }
            double e2 = med_j / fabs(dv);
            if (!WRITE_FFT) {
                if (e2 > 0.0) local_sum += 0.5 * T / e2;
            } else {
                int64_t dk = (int64_t)idx - (int64_t)n_half;
                int64_t k = kc_a + dk;
                int masked = 0;
                if (static_mask) {
                    if (k >= k_min && k <= k_max && static_mask[k - k_min]) masked = 1;
                    if (!masked && n_tlim > 0) {
                        double fk = (double)k / T;
                        for (int32_t m = 0; m < n_tlim; m++) {
                            const vn_gpu_mask_t lm = tlim_masks[m];
                            if (fk >= lm.f_lo && fk <= lm.f_hi && ts_a < lm.t_hi && ts_a + T > lm.t_lo) {
                                masked = 1;
                                break;
                            }
                        }
                    }
                } else if (n_all_masks > 0) {
                    double fk = (double)k / T;
                    for (int32_t m = 0; m < n_all_masks; m++) {
                        const vn_gpu_mask_t lm = all_masks[m];
                        if (lm.det != det_X || fk < lm.f_lo || fk > lm.f_hi) continue;
                        if ((lm.t_lo == 0.0 && lm.t_hi == 0.0) || (ts_a < lm.t_hi && ts_a + T > lm.t_lo)) {
                            masked = 1;
                            break;
                        }
                    }
                }
                if (!masked) {
                    double sc = (e2 > 0.0) ? (1.0 / sqrt(e2)) : 0.0;
                    float2 x = row[j];
                    int64_t o_idx = (dk < 0) ? (dk + n_fft) : dk;
                    dst[o_idx].x = (float)((double)x.x * sc * inv_sqrt_n);
                    dst[o_idx].y = (float)((double)x.y * sc * inv_sqrt_n);
                } else if (fill) { /* prep.mask_fill = "noise": same values as the CPU prep (mask_fill.h) */
                    double vr, vi;
                    vn_mf_value_d(fill_seed, det_X, ts_a, k, inv_sqrt_n, &vr, &vi);
                    int64_t o_idx = (dk < 0) ? (dk + n_fft) : dk;
                    dst[o_idx].x = (float)vr;
                    dst[o_idx].y = (float)vi;
                    if (fill > 1 || !vn_mf_round_safe(vr) || !vn_mf_round_safe(vi)) { /* fill 2 = fix-all test mode */
                        const unsigned int slot = atomicAdd(fix_cnt, 1u);
                        if (slot < fix_cap)
                            fix_list[slot] = ((unsigned long long)(uint32_t)al << 32) | (unsigned long long)(uint32_t)idx;
                    }
                }
            }
        }
        #undef RM_WK
    }

    if (!WRITE_FFT) {
        #pragma unroll
        for (int off = 16; off > 0; off >>= 1) {
            local_sum += __shfl_down_sync(0xffffffffu, local_sum, off);
        }
        if (tid == 0) sqrtw_out[al] = local_sum / (double)n_tot;
    }
}

/* ---- Mask fill: write host-recomputed fill values (exact vn_mf_value) at their d_ext offsets --------------------- */
typedef struct {
    unsigned long long off; /* element offset into ext_buf */
    float re, im;
} vn_rm_fix_t;

__global__ void k_prep_rm_fill_patch(const vn_rm_fix_t *__restrict__ fx, unsigned int n, cufftComplex *__restrict__ ext) {
    const unsigned int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) ext[fx[i].off] = make_float2(fx[i].re, fx[i].im);
}

/* ---- Stage 1a kernel: SFT bins (known noise) -> fp32 pre-scaled + masks -> directly into strided d_ext ---------- */
__global__ void k_prep_sft_ingress_known(const float2 *__restrict__ raw, int32_t n_read,
                                         const int32_t *__restrict__ rlo, const int64_t *__restrict__ k_c,
                                         const float *__restrict__ scale_f, const double *__restrict__ t_start,
                                         const vn_gpu_mask_t *__restrict__ masks, int32_t n_masks, int32_t det_X,
                                         int32_t s_off, int32_t n_sub, int32_t n_half, int64_t n_fft, int64_t n_ext,
                                         double T, cufftComplex *__restrict__ ext_buf, int32_t fill,
                                         uint64_t fill_seed) {
    int32_t bi = (int32_t)blockIdx.y;
    int64_t idx = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;
    if (bi >= n_sub || idx >= n_fft) return;
    int32_t al = s_off + bi;

    /* Map cuFFT index idx in [0, n_fft) to signed offset dk = k - k_c in [-n_half, +n_half] */
    int64_t dk = (idx <= (int64_t)n_half) ? idx : (idx - n_fft);
    cufftComplex out_v = make_float2(0.0f, 0.0f);
    if (dk >= -(int64_t)n_half && dk <= (int64_t)n_half) {
        int masked = 0;
        if (n_masks > 0) {
            int64_t k = k_c[al] + dk;
            double fk = (double)k / T;
            double ts = t_start[al];
            for (int32_t m = 0; m < n_masks; m++) {
                const vn_gpu_mask_t lm = masks[m];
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
    ext_buf[(size_t)al * (size_t)n_ext + (size_t)(VN_GPU_PAD + idx)] = out_v;
}

/* ---- Stage 1c kernel: fill ONLY the 2*PAD=80 halo samples per SFT (cuFFT ran in-place inside d_ext+PAD!) -------- */
__global__ void k_prep_extend_halos(const double *__restrict__ t_start, const int64_t *__restrict__ k_c,
                                    int32_t s_off, int32_t n_sub, int32_t n_sft, int64_t n_fft, int64_t n_ext,
                                    double T, float2 *__restrict__ ext) {
    int32_t bi = (int32_t)blockIdx.x;
    int32_t h = (int32_t)threadIdx.x; /* 0 .. 2*VN_GPU_PAD - 1 */
    if (bi >= n_sub || h >= 2 * VN_GPU_PAD) return;
    int32_t al = s_off + bi;

    int side = (h < VN_GPU_PAD) ? 0 : 1;
    int64_t idx = (side == 0) ? (int64_t)h : (VN_GPU_PAD + n_fft + (int64_t)(h - VN_GPU_PAD));
    float2 v = make_float2(0.0f, 0.0f);
    int32_t be = (side == 0) ? (al - 1) : (al + 1);
    if (be >= 0 && be < n_sft && fabs(fabs(t_start[be] - t_start[al]) - T) < 1.0e-6) {
        int64_t m = idx - VN_GPU_PAD;
        int64_t mb = (side == 0) ? (m + n_fft) : (m - n_fft);
        int64_t dk_m = ((k_c[be] - k_c[al]) * m) % n_fft;
        float cr, ci;
        sincospif(2.0f * (float)((double)dk_m / (double)n_fft), &ci, &cr);
        float2 yb = ext[(size_t)be * (size_t)n_ext + (size_t)(VN_GPU_PAD + mb)];
        v.x = fmaf(yb.x, cr, -yb.y * ci);
        v.y = fmaf(yb.x, ci,  yb.y * cr);
    }
    ext[(size_t)al * (size_t)n_ext + (size_t)idx] = v;
}

/* ---- Stage 2 fused D=1 kernel: 256 threads = 4x64 sub-blocks, ZERO fp64 per sample on fast path! ---------------- */
__global__ void k_prep_wls_fused_d1(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                                    const double *__restrict__ t_start, const int64_t *__restrict__ k_c,
                                    const float *__restrict__ aw, const float *__restrict__ bw,
                                    int32_t n_sft, double T, double fsd,
                                    vn_gpu_timing_t tt, const float *__restrict__ wls, int32_t ntap,
                                    double t0, double dt, double tref, double fc, double fd, double fdd,
                                    float gain, int64_t n_samp, int64_t stride,
                                    int64_t blk_off, int32_t merged, int32_t det_X,
                                    float *__restrict__ xr, float *__restrict__ xi,
                                    float *__restrict__ wrow, uint64_t *__restrict__ vb) {
    const int tid = (int)threadIdx.x;        /* 0..255 */
    const int sub = tid >> 6;                /* 0..3 */
    const int lane64 = tid & 63;             /* 0..63 */
    const int64_t w0 = (blk_off + (int64_t)blockIdx.x) * 4;
    const int64_t w = w0 + sub;
    const int64_t j_base = w0 * VN_GPU_BLK;
    const int64_t j = j_base + tid;

    /* 9 shared Hermite anchor points covering 4 consecutive 64-sample sub-blocks (step = 32 samples) */
    __shared__ double sh_tq[9], sh_te[9];
    __shared__ int32_t sh_fast[4], sh_a0[4];
    __shared__ int64_t sh_n0_blk[4];
    __shared__ float sh_dx0[4], sh_c1x[4], sh_c2x[4];
    __shared__ float sh_th0[4], sh_c1p[4], sh_c2p[4];
    __shared__ uint32_t sh_mask[8];

    if (tid < 9) {
        double tqk = t0 + (double)(j_base + (int64_t)tid * 32) * dt;
        sh_tq[tid] = tqk;
        sh_te[tid] = dev_timing_det_time(tt, tqk);
    }
    __syncthreads();

    if (tid < 4) {
        int64_t j0s = j_base + (int64_t)tid * VN_GPU_BLK;
        int64_t j1s = (j0s + VN_GPU_BLK < n_samp) ? (j0s + VN_GPU_BLK) : n_samp;
        int64_t nb = (j1s > j0s) ? (j1s - j0s) : 0;
        double te0 = sh_te[2 * tid + 0];
        double te1 = sh_te[2 * tid + 1];
        double te2 = sh_te[2 * tid + 2];
        int32_t a0 = (nb > 0) ? dev_sft_index(t_start, n_sft, T, te0) : -1;
        double tend_det = te0 + (te2 - te0) * (double)(nb - 1) / (double)VN_GPU_BLK;
        int32_t fast = (a0 >= 0 && nb == VN_GPU_BLK &&
                        te2 < t_start[a0] + T &&
                        dev_sft_index(t_start, n_sft, T, tend_det) == a0) ? 1 : 0;
        sh_fast[tid] = fast;
        sh_a0[tid] = a0;
        if (fast) {
            const double tsa = t_start[a0];
            const double fa = (double)k_c[a0] / T;
            double th[3];
            #pragma unroll
            for (int k = 0; k < 3; k++) {
                double v = dev_frac_prod(fa, sh_te[2 * tid + k] - tsa) -
                           dev_track_phase(fc, fd, fdd, sh_tq[2 * tid + k] - tref);
                th[k] = v - floor(v);
            }
            th[1] -= nearbyint(th[1] - th[0]);
            th[2] -= nearbyint(th[2] - th[1]);
            const double h2 = 0.5 * (double)VN_GPU_BLK;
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
        if (sh_fast[sub]) {
            al = sh_a0[sub];
            float jf = (float)lane64;
            float dx = fmaf(fmaf(sh_c2x[sub], jf, sh_c1x[sub]), jf, sh_dx0[sub]);
            float dfl = floorf(dx);
            int64_t n0 = sh_n0_blk[sub] + (int64_t)(int32_t)dfl;
            float u = dx - dfl;
            float2 v = dev_wls_interp_n0u(ext, n_fft, n_ext, al, n0, u, ntap, wls);
            float th = fmaf(fmaf(sh_c2p[sub], jf, sh_c1p[sub]), jf, sh_th0[sub]);
            float pr, pi_;
            sincospif(2.0f * th, &pi_, &pr);
            sr = gain * fmaf(v.x, pr, -v.y * pi_);
            si = gain * fmaf(v.x, pi_,  v.y * pr);
        } else {
            double tau = t0 + (double)j * dt;
            double tdet = dev_timing_det_time(tt, tau);
            al = dev_sft_index(t_start, n_sft, T, tdet);
            if (al >= 0) {
                double tsa = t_start[al];
                double x = (tdet - tsa) * fsd;
                float2 v = dev_wls_interp(ext, n_fft, n_ext, al, x, ntap, wls);
                double ph = dev_frac_prod((double)k_c[al] / T, tdet - tsa) - dev_track_phase(fc, fd, fdd, tau - tref);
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
        } else {
            xr[j] += a * sr;
            xi[j] += a * si;
            xr[stride + j] += b * sr;
            xi[stride + j] += b * si;
            wrow[j] += a * a;
            wrow[stride + j] += b * b;
            wrow[2 * stride + j] += a * b;
        }
    } else if (j < stride && (!merged || det_X == 0)) {
        /* Zero [n_samp, stride) tail padding cleanly without needing a full-buffer cudaMemsetAsync */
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
    (void)w;
}

/* ---- Stage 2a (D > 1): mid-rate resampling into (z, zs), 4x64 sub-blocks, zero fp64 on fast path ---------------- */
__global__ void k_prep_wls_mid(const float2 *__restrict__ ext, int64_t n_fft, int64_t n_ext,
                               const double *__restrict__ t_start, const int64_t *__restrict__ k_c,
                               int32_t n_sft, double T, double fsd,
                               vn_gpu_timing_t tt, const float *__restrict__ wls, int32_t ntap,
                               double tm0, double dt_mid, double tref, double fc, double fd, double fdd,
                               int64_t n_mid, float2 *__restrict__ z_out, int32_t *__restrict__ zs_out) {
    const int tid = (int)threadIdx.x;
    const int sub = tid >> 6;
    const int lane64 = tid & 63;
    const int64_t j_base = (int64_t)blockIdx.x * 256;
    const int64_t j = j_base + tid;

    __shared__ double sh_tq[9], sh_te[9];
    __shared__ int32_t sh_fast[4], sh_a0[4];
    __shared__ int64_t sh_n0_blk[4];
    __shared__ float sh_dx0[4], sh_c1x[4], sh_c2x[4];
    __shared__ float sh_th0[4], sh_c1p[4], sh_c2p[4];

    if (tid < 9) {
        double tqk = tm0 + (double)(j_base + (int64_t)tid * 32) * dt_mid;
        sh_tq[tid] = tqk;
        sh_te[tid] = dev_timing_det_time(tt, tqk);
    }
    __syncthreads();

    if (tid < 4) {
        int64_t j0s = j_base + (int64_t)tid * VN_GPU_BLK;
        int64_t j1s = (j0s + VN_GPU_BLK < n_mid) ? (j0s + VN_GPU_BLK) : n_mid;
        int64_t nb = (j1s > j0s) ? (j1s - j0s) : 0;
        double te0 = sh_te[2 * tid + 0];
        double te1 = sh_te[2 * tid + 1];
        double te2 = sh_te[2 * tid + 2];
        int32_t a0 = (nb > 0) ? dev_sft_index(t_start, n_sft, T, te0) : -1;
        double tend_det = te0 + (te2 - te0) * (double)(nb - 1) / (double)VN_GPU_BLK;
        int32_t fast = (a0 >= 0 && nb == VN_GPU_BLK &&
                        te2 < t_start[a0] + T &&
                        dev_sft_index(t_start, n_sft, T, tend_det) == a0) ? 1 : 0;
        sh_fast[tid] = fast;
        sh_a0[tid] = a0;
        if (fast) {
            const double tsa = t_start[a0];
            const double fa = (double)k_c[a0] / T;
            double th[3];
            #pragma unroll
            for (int k = 0; k < 3; k++) {
                double v = dev_frac_prod(fa, sh_te[2 * tid + k] - tsa) -
                           dev_track_phase(fc, fd, fdd, sh_tq[2 * tid + k] - tref);
                th[k] = v - floor(v);
            }
            th[1] -= nearbyint(th[1] - th[0]);
            th[2] -= nearbyint(th[2] - th[1]);
            const double h2 = 0.5 * (double)VN_GPU_BLK;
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

    if (j >= n_mid) return;

    int32_t al = -1;
    float2 out_v = make_float2(0.0f, 0.0f);
    if (sh_fast[sub]) {
        al = sh_a0[sub];
        float jf = (float)lane64;
        float dx = fmaf(fmaf(sh_c2x[sub], jf, sh_c1x[sub]), jf, sh_dx0[sub]);
        float dfl = floorf(dx);
        int64_t n0 = sh_n0_blk[sub] + (int64_t)(int32_t)dfl;
        float u = dx - dfl;
        float2 v = dev_wls_interp_n0u(ext, n_fft, n_ext, al, n0, u, ntap, wls);
        float th = fmaf(fmaf(sh_c2p[sub], jf, sh_c1p[sub]), jf, sh_th0[sub]);
        float pr, pi_;
        sincospif(2.0f * th, &pi_, &pr);
        out_v.x = fmaf(v.x, pr, -v.y * pi_);
        out_v.y = fmaf(v.x, pi_,  v.y * pr);
    } else {
        double tau = tm0 + (double)j * dt_mid;
        double tdet = dev_timing_det_time(tt, tau);
        al = dev_sft_index(t_start, n_sft, T, tdet);
        if (al >= 0) {
            double tsa = t_start[al];
            double x = (tdet - tsa) * fsd;
            float2 v = dev_wls_interp(ext, n_fft, n_ext, al, x, ntap, wls);
            double ph = dev_frac_prod((double)k_c[al] / T, tdet - tsa) - dev_track_phase(fc, fd, fdd, tau - tref);
            ph -= floor(ph);
            float pr, pi_;
            sincospif(2.0f * (float)ph, &pi_, &pr);
            out_v.x = fmaf(v.x, pr, -v.y * pi_);
            out_v.y = fmaf(v.x, pi_,  v.y * pr);
        }
    }
    z_out[j] = out_v;
    zs_out[j] = al;
}

/* ---- Stage 2b (D > 1): Kaiser low-pass + decimation + weights + merge + bitmask --------------------------------- */
__global__ void k_prep_decimate_kaiser(const float2 *__restrict__ z_mid, const int32_t *__restrict__ zs_mid,
                                       const float *__restrict__ lpf, int32_t hL, int64_t D,
                                       const float *__restrict__ aw, const float *__restrict__ bw,
                                       int64_t n_samp, int64_t stride, int32_t merged, int32_t det_X,
                                       float *__restrict__ xr, float *__restrict__ xi,
                                       float *__restrict__ wrow, uint64_t *__restrict__ vb) {
    const int64_t w = (int64_t)blockIdx.x;
    const int tid = (int)threadIdx.x;
    const int64_t j = w * VN_GPU_BLK + tid;
    __shared__ uint32_t sh_mask[2];

    int32_t al = -1;
    if (j < n_samp) {
        const int64_t jm = j * D + (int64_t)hL;
        al = zs_mid[jm];
        float sr = 0.0f, si = 0.0f;
        float a = 0.0f, b = 0.0f;
        if (al >= 0) {
            const float2 *pz = z_mid + (jm - (int64_t)hL);
            const int32_t n_lp = 2 * hL + 1;
            for (int32_t m = 0; m < n_lp; m++) {
                float h = lpf[m];
                float2 v = __ldg(pz + m);
                sr = fmaf(h, v.x, sr);
                si = fmaf(h, v.y, si);
            }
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
        } else {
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
    if (tid == 0) {
        uint64_t word = ((uint64_t)sh_mask[1] << 32) | (uint64_t)sh_mask[0];
        if (!merged || det_X == 0) vb[w] = word;
        else vb[w] |= word;
    }
}

/* ---- cached GPU WLS tables (32.8 KiB each, built once per ntap) ------------------------------------------------- */
static float *g_wls_dev[2] = {NULL, NULL}; /* [0]: 12-tap, [1]: 16-tap */

extern "C" void vn_gpu_prep_invalidate_cache(void) {
    const size_t bytes = (size_t)(VN_WLS_QT + 1) * VN_WLS_MAXTAP * sizeof(float);
    for (int i = 0; i < 2; i++) {
        if (g_wls_dev[i]) {
            vn_gpu_free(g_wls_dev[i], bytes);
            g_wls_dev[i] = NULL;
        }
    }
}

static vn_status ensure_wls_gpu(int32_t ntap, double fmax_frac, cudaStream_t stream, const float **d_wls_out) {
    int idx = (ntap == 16) ? 1 : 0;
    if (g_wls_dev[idx]) {
        *d_wls_out = g_wls_dev[idx];
        return VN_OK;
    }
    const size_t bytes = (size_t)(VN_WLS_QT + 1) * VN_WLS_MAXTAP * sizeof(float);
    float *h_wls = (float *)malloc(bytes);
    if (!h_wls) return VN_ENOMEM;
    vn_status st = vn__wls_table(ntap, fmax_frac, h_wls);
    if (st != VN_OK) { free(h_wls); return st; }
    void *dp = NULL;
    st = vn_gpu_alloc(bytes, &dp);
    if (st != VN_OK) { free(h_wls); return st; }
    cudaError_t ce_wls = cudaMemcpyAsync(dp, h_wls, bytes, cudaMemcpyHostToDevice, stream);
    if (ce_wls == cudaSuccess) ce_wls = cudaStreamSynchronize(stream);
    if (ce_wls != cudaSuccess) {
        free(h_wls);
        vn_gpu_free(dp, bytes);
        return vn_gpu_report_cuda_err("gpu_prep_wls/upload_wls_table", (int)ce_wls, VN_EINTERNAL);
    }
    free(h_wls);
    g_wls_dev[idx] = (float *)dp;
    *d_wls_out = g_wls_dev[idx];
    return VN_OK;
}

/* ---- per-detector host descriptor ------------------------------------------------------------------------------- */
typedef struct {
    const vn_data_det *dd;
    int64_t n_sft;
    double T;
    int64_t *k_c;
    double *a_mid, *b_mid, *sqrtw;
    int64_t n_fft, n_ext;
    int32_t n_half;
    int32_t mb, n_read;
    int32_t *rlo, *rn;
    vn_cf32 *raw;            /* host raw bins (known noise) or scaled fft_in (running median) */
    cufftComplex *rm_fft_in; /* host scaled fft input when noise == RUNNING_MEDIAN */
    double *rm_div;          /* per-SFT running-median divisor for the GPU kernel: NULL = legacy LAL floor; > 0 unbiased
                              * (vn__rm_unbiased_bias), < 0 = -legacy bias (vn__rm_floor's fallback) */
} gpu_det_ctx_t;

/* ---- Mask-fill helpers (prep.mask_fill = "noise" in the running-median kernel) --------------------------------- */
/* VN_GPU_RM_HOST=1: force the host running-median floor path (identity tests and A/B against the kernel only). */
static int vn__rm_host_forced(void) {
    const char *e = getenv("VN_GPU_RM_HOST");
    return e && atoi(e) != 0;
}
/* VN_GPU_RM_FILL_FIXALL=1: list EVERY fill bin for host recomputation, with a 64-entry first list (tests of the
 * fix-up and of the list-overflow rerun only). */
static int vn__rm_fill_fixall(void) {
    const char *e = getenv("VN_GPU_RM_FILL_FIXALL");
    return e && atoi(e) != 0;
}
/* Overwrite the n listed fill bins of detector X in d_ext with the host value vn_mf_value (the CPU prep's and the host
 * path's value). d_fix holds packed (al << 32 | idx) on entry and is reused for the vn_rm_fix_t upload (room for n). */
static vn_status vn__rm_fill_fixup(const gpu_det_ctx_t *c, int X, const double *t_start, uint64_t seed,
                                   double inv_sqrt_n, unsigned int n, unsigned long long *d_fix, cufftComplex *d_ext,
                                   cudaStream_t stream) {
    unsigned long long *h_idx = (unsigned long long *)malloc((size_t)n * sizeof(unsigned long long));
    vn_rm_fix_t *h_fx = (vn_rm_fix_t *)malloc((size_t)n * sizeof(vn_rm_fix_t));
    if (!h_idx || !h_fx) { free(h_idx); free(h_fx); return VN_ENOMEM; }
    vn_status st = VN_OK;
    if (cudaMemcpyAsync(h_idx, d_fix, (size_t)n * sizeof(unsigned long long), cudaMemcpyDeviceToHost, stream) !=
            cudaSuccess || cudaStreamSynchronize(stream) != cudaSuccess) {
        st = VN_EINTERNAL;
    }
    for (unsigned int i = 0; st == VN_OK && i < n; i++) {
        const int64_t al = (int64_t)(h_idx[i] >> 32);
        const int64_t idx = (int64_t)(uint32_t)(h_idx[i] & 0xffffffffULL);
        const int64_t dk = idx - (int64_t)c->n_half;
        if (al < 0 || al >= c->n_sft || dk < -(int64_t)c->n_half || dk > (int64_t)c->n_half) { st = VN_EINTERNAL; break; }
        const int64_t o_idx = (dk < 0) ? (dk + c->n_fft) : dk;
        h_fx[i].off = (unsigned long long)(al * c->n_ext + VN_GPU_PAD + o_idx);
        vn_mf_value(seed, X, t_start[al], c->k_c[al] + dk, inv_sqrt_n, &h_fx[i].re, &h_fx[i].im);
    }
    if (st == VN_OK) {
        if (cudaMemcpyAsync(d_fix, h_fx, (size_t)n * sizeof(vn_rm_fix_t), cudaMemcpyHostToDevice, stream) != cudaSuccess)
            st = VN_EINTERNAL;
        else
            k_prep_rm_fill_patch<<<(n + 255u) / 256u, 256, 0, stream>>>((const vn_rm_fix_t *)d_fix, n, d_ext);
        if (st == VN_OK && cudaStreamSynchronize(stream) != cudaSuccess) st = VN_EINTERNAL; /* h_fx is pageable */
    }
    free(h_idx);
    free(h_fx);
    return st;
}

/* ---- public internal entry points: vn_gpu_prep_bandseries_opts / vn_gpu_prep_bandseries ------------------------- */
extern "C" vn_status vn_gpu_prep_bandseries_opts(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                                 const vn_tile_geom *tile, int has_t0, double t0_ov, int has_n,
                                                 int64_t n_ov, vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    if (!d || !spec || !box || !tile || !arena || !out) return VN_EINVAL;
    if (spec->resampler != VN_RESAMP_WLS) return VN_ENOTIMPL;
    const int ntap = (spec->taps == 0) ? 12 : spec->taps;
    if (ntap != 12 && ntap != 16) return VN_EINVAL;
    if (spec->dechirp != VN_DECHIRP_NONE && spec->dechirp != VN_DECHIRP_TILE_CENTRE) return VN_EINVAL;
    if (!(spec->fs_over_band >= 1.0) || !isfinite(spec->fs_over_band)) return VN_EINVAL;
    if (!(tile->band_hz > 0) || !(tile->f_c > 0) || !isfinite(tile->f_c) || !isfinite(box->ref_time_gps))
        return VN_EINVAL;
    const vn_noise_kind noise = spec->noise;
    if (noise != VN_NOISE_KNOWN && noise != VN_NOISE_RUNNING_MEDIAN) return VN_EINVAL;
    if (noise == VN_NOISE_KNOWN) {
        for (int X = 0; X < d->n_det; X++)
            if (!d->det[X].sqrt_sn && !(d->sqrt_sn_known[X] > 0)) return VN_EINVAL;
    }
    if (spec->mask_fill != VN_MASK_FILL_ZERO && spec->mask_fill != VN_MASK_FILL_NOISE) return VN_EINVAL;
    {
        const vn_status es = vn__mask_fill_env_check();
        if (es != VN_OK) return es;
    }
    const int32_t fill_mode = vn__mask_fill_active(d, spec);
    const uint64_t fill_seed = fill_mode ? spec->mask_fill_seed : 0;

    vn_status st = vn_gpu_ensure_init();
    if (st != VN_OK) return st;
    cudaStream_t stream = (cudaStream_t)vn_gpu_stream_compute();
    double t_prep0 = vn__now_ns();

    memset(out, 0, sizeof *out);
    const int merged = (spec->merge_detectors != 0) ? 1 : 0;
    const int32_t mwin = (spec->median_bins > 0) ? (spec->median_bins | 1) : 101;
    const double tref = box->ref_time_gps;
    const double fc = tile->f_c;
    const double fd = (spec->dechirp == VN_DECHIRP_TILE_CENTRE) ? tile->fd_c : 0.0;
    const double fdd = (spec->dechirp == VN_DECHIRP_TILE_CENTRE) ? tile->fdd_c : 0.0;
    const double Wb = tile->band_hz;
    const double fs_out = spec->fs_over_band * Wb, dt = 1.0 / fs_out;
    const double fmax_frac = (ntap == 12) ? VN_GPU_FMAX12 : VN_GPU_FMAX16;
    const int n_det = d->n_det;

    /* ---- output SSB grid ---- */
    double tau_lo = INFINITY, tau_hi = -INFINITY;
    for (int X = 0; X < n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        if (dd->n_sft < 1 || !dd->t_start) return VN_EINVAL;
        const vn_gps_t ts0 = dd->t_start[0], ts1 = dd->t_start[dd->n_sft - 1] + dd->T_sft;
        if (!vn__timing_covers(&dd->timing, ts0 - 600.0, ts1 + 600.0)) return VN_EINVAL;
        if (!has_t0 || !has_n) {
            double dl0, dl1;
            vn__timing_eval(&dd->timing, ts0, &dl0, NULL, NULL, NULL);
            vn__timing_eval(&dd->timing, ts1, &dl1, NULL, NULL, NULL);
            if (ts0 + dl0 < tau_lo) tau_lo = ts0 + dl0;
            if (ts1 + dl1 > tau_hi) tau_hi = ts1 + dl1;
        }
    }
    const vn_gps_t t0 = has_t0 ? t0_ov : (tref + floor((tau_lo - tref) / dt) * dt);
    const int64_t n_samp = has_n ? n_ov : ((int64_t)floor((tau_hi - t0) / dt) + 1);
    if (n_samp < 1 || n_samp > ((int64_t)1 << 34)) return VN_EINVAL;
    const int64_t stride = VN_ROUND_UP(n_samp, VN_ROW_PAD_FLOATS);
    const int64_t n_words = (n_samp + 63) / 64;
    const int n_out_det = merged ? 1 : n_det;
    const int n_chan = merged ? 2 : 1;
    const int n_wrow = merged ? 3 : 2;

    const size_t re_bytes = sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride;
    const size_t w_bytes  = sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)stride;
    const size_t v_bytes  = sizeof(uint64_t) * (size_t)n_out_det * (size_t)n_words;

    /* Allocate host arena buffers (skip CPU memset in resident mode; GPU kernels write every element) */
    float *ore = (float *)vn_arena_alloc(arena, re_bytes, 0);
    float *oim = (float *)vn_arena_alloc(arena, re_bytes, 0);
    float *ow  = (float *)vn_arena_alloc(arena, w_bytes, 0);
    uint64_t *ov = (uint64_t *)vn_arena_alloc(arena, v_bytes, 0);
    if (!ore || !oim || !ow || !ov) return VN_ENOMEM;

    /* Allocate persistent GPU output buffers mapped to (ore, oim, ow, ov) */
    void *d_ore = NULL, *d_oim = NULL, *d_ow = NULL, *d_ov = NULL;
    if ((st = vn_gpu_res_alloc_out(ore, re_bytes, &d_ore)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(oim, re_bytes, &d_oim)) != VN_OK ||
        (st = vn_gpu_res_alloc_out(ow,  w_bytes,  &d_ow))  != VN_OK ||
        (st = vn_gpu_res_alloc_out(ov,  v_bytes,  &d_ov))  != VN_OK) {
        return st;
    }

    const float *d_wls = NULL;
    if ((st = ensure_wls_gpu(ntap, fmax_frac, stream, &d_wls)) != VN_OK) return st;

    const size_t mark0 = vn_arena_mark(arena);
    gpu_det_ctx_t C[VN_MAX_DET];
    memset(C, 0, sizeof C);

    double wsum = 0.0;
    int64_t wcount = 0;
    void *d_masks = NULL;

    /* ---- per-detector geometry, SFT bin read, and noise weights ---- */
    for (int X = 0; X < n_det; X++) {
        gpu_det_ctx_t *c = &C[X];
        const vn_data_det *dd = &d->det[X];
        c->dd = dd;
        c->n_sft = dd->n_sft;
        c->T = dd->T_sft;
        size_t ns = (size_t)c->n_sft;
        c->k_c   = (int64_t *)vn_arena_alloc(arena, sizeof(int64_t) * ns, 0);
        c->a_mid = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->b_mid = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->sqrtw = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        if (!c->k_c || !c->a_mid || !c->b_mid || !c->sqrtw) { st = VN_ENOMEM; goto fail; }

        double umax = 0.0;
        for (int64_t al = 0; al < c->n_sft; al++) {
            double tm = dd->t_start[al] + 0.5 * c->T, dl, ddl, a, b;
            vn__timing_eval(&dd->timing, tm, &dl, &ddl, &a, &b);
            c->a_mid[al] = a;
            c->b_mid[al] = b;
            double t = tm + dl - tref;
            double ftr = fc + fd * t + 0.5 * fdd * t * t;
            double fdt = fd + fdd * t;
            c->k_c[al] = (int64_t)llround(ftr * (1.0 + ddl) * c->T);
            double u = 0.5 * Wb + 0.5 * fabs(fdt) * c->T + 0.5 / c->T + 1.0e-6 * fabs(ftr);
            if (u > umax) umax = u;
        }
        int32_t halo = (spec->halo_hz >= 0) ? (int32_t)ceil(spec->halo_hz * c->T) : VN_GPU_SUPPORT_BINS;
        c->n_half = (int32_t)ceil(umax * c->T) + halo;
        int64_t n_r = 2 * (int64_t)c->n_half + 1;
        int64_t need = (int64_t)ceil(umax * c->T / fmax_frac);
        c->n_fft = gpu_nice_size(n_r > need ? n_r : need);
        c->n_ext = c->n_fft + 2 * VN_GPU_PAD;

        /* Check VRAM feasibility for extended pieces (allow up to 4 GiB on >= 12 GiB cards for wide tiles) */
        const size_t max_ext_bytes = (vn_gpu_vram_budget() >= (12ULL << 30)) ? (4096ULL << 20) : (1536ULL << 20);
        if ((size_t)c->n_sft * (size_t)c->n_ext * sizeof(float2) > max_ext_bytes) {
            st = VN_ENOTIMPL;
            goto fail;
        }

        for (int64_t al = 0; al < c->n_sft; al++) {
            if (c->k_c[al] - c->n_half < dd->k0 || c->k_c[al] + c->n_half >= dd->k0 + dd->n_bins) {
                st = VN_EINVAL;
                goto fail;
            }
            if (noise == VN_NOISE_KNOWN) {
                double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                c->sqrtw[al] = 1.0 / (s * s);
                wsum += c->sqrtw[al];
                wcount++;
            }
        }

        c->mb = (noise == VN_NOISE_RUNNING_MEDIAN) ? (mwin / 2) : 0;
        c->n_read = 2 * (c->n_half + c->mb) + 1;
        c->rlo = (int32_t *)vn_arena_alloc(arena, sizeof(int32_t) * ns, 0);
        c->rn  = (int32_t *)vn_arena_alloc(arena, sizeof(int32_t) * ns, 0);
        const int direct_arrays = (noise == VN_NOISE_KNOWN && d->source == VN_DATA_ARRAYS);
        if (!direct_arrays) {
            c->raw = (vn_cf32 *)vn_arena_alloc(arena, sizeof(vn_cf32) * ns * (size_t)c->n_read, 0);
            if (!c->raw) { st = VN_ENOMEM; goto fail; }
        }
        if (!c->rlo || !c->rn) { st = VN_ENOMEM; goto fail; }

        FILE *f = NULL;
        int32_t cur = -1;
        uint64_t bins_read = 0;
        for (int64_t al = 0; al < c->n_sft; al++) {
            int64_t klo = c->k_c[al] - c->n_half - c->mb;
            int64_t khi = c->k_c[al] + c->n_half + c->mb;
            if (klo < dd->k0) klo = dd->k0;
            if (khi > dd->k0 + dd->n_bins - 1) khi = dd->k0 + dd->n_bins - 1;
            c->rlo[al] = (int32_t)(klo - (c->k_c[al] - c->n_half - c->mb));
            c->rn[al]  = (int32_t)(khi - klo + 1);
            if (!direct_arrays) {
                vn_cf32 *dst = c->raw + (size_t)al * (size_t)c->n_read;
                if (d->source == VN_DATA_ARRAYS) {
                    memcpy(dst, dd->bins + (size_t)al * (size_t)dd->n_bins + (size_t)(klo - dd->k0),
                           sizeof(vn_cf32) * (size_t)c->rn[al]);
                } else {
                    const vn_sft_entry *e = &dd->ent[al];
                    if (e->path != cur) {
                        if (f) fclose(f);
                        cur = e->path;
                        f = fopen(d->paths[cur], "rb");
                        if (!f) { st = VN_EIO; goto fail; }
                    }
                    st = vn__sft_read_bins(f, e, klo, c->rn[al], dst);
                    if (st != VN_OK) { fclose(f); goto fail; }
                }
            }
            bins_read += (uint64_t)c->rn[al];
        }
        if (f) fclose(f);
        if (cnt) vn_count(cnt, VN_U_SFT_BIN_READ, bins_read);

        /* Running median noise: compute exact fp64 per-SFT weights on GPU when mwin <= 180 (fits 48 KB smem),
         * avoiding single-threaded host running-median + O(n_masks) per-bin scan and eliminating host rm_fft_in. */
        if (noise == VN_NOISE_RUNNING_MEDIAN) {
            const double bias = vn__rngmed_bias(mwin);
            /* GPU kernel = vn__rm_floor on the device: legacy LAL floor (median_bias = lal) or the unbiased
             * floor (median_bias = unbiased: leave-self-out lower median / vn__rm_unbiased_bias per SFT, host divisor). */
            c->rm_div = NULL;
            const int rm_kernel = (mwin <= 180 && c->n_sft > 0 && !vn__rm_host_forced());
            if (rm_kernel && spec->median_bias == 1) {
                c->rm_div = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
                if (!c->rm_div) { st = VN_ENOMEM; goto fail; }
                int32_t wv_last = -1;
                double dv_last = 0.0;
                for (int64_t al = 0; al < c->n_sft; al++) {
                    const int32_t wv = mwin > c->rn[al] ? c->rn[al] : mwin;
                    if (wv != wv_last) {
                        const double dv = vn__rm_unbiased_bias(wv, 2 * (int64_t)c->n_half + 1, NULL);
                        dv_last = (isfinite(dv) && dv > 0) ? dv : -bias;
                        wv_last = wv;
                    }
                    c->rm_div[al] = dv_last;
                }
            }
            /* the weights do not depend on prep.mask_fill (the floor sums run over all bins); the noise fill of masked bins
             * is done by k_prep_rm_run<1> (mask fill), exactly as the host path below */
            if (rm_kernel) {
                const size_t raw_bytes = ns * (size_t)c->n_read * sizeof(float2);
                const size_t rlo_b = (ns * sizeof(int32_t) + 15u) & ~15u;
                const size_t rn_b  = (ns * sizeof(int32_t) + 15u) & ~15u;
                const size_t kc_b  = (ns * sizeof(int64_t) + 15u) & ~15u;
                const size_t sw_b  = (ns * sizeof(double)  + 15u) & ~15u;
                const size_t dv_b  = c->rm_div ? ((ns * sizeof(double) + 15u) & ~15u) : 0;
                void *d_raw_rm = NULL, *d_rm_meta = NULL;
                if ((st = vn_gpu_scratch_get(0, raw_bytes, &d_raw_rm)) != VN_OK ||
                    (st = vn_gpu_scratch_get(2, rlo_b + rn_b + kc_b + sw_b + dv_b, &d_rm_meta)) != VN_OK) {
                    goto fail;
                }
                int32_t *d_rlo_rm = (int32_t *)d_rm_meta;
                int32_t *d_rn_rm  = (int32_t *)((char *)d_rm_meta + rlo_b);
                int64_t *d_kc_rm  = (int64_t *)((char *)d_rm_meta + rlo_b + rn_b);
                double  *d_sw_rm  = (double  *)((char *)d_rm_meta + rlo_b + rn_b + kc_b);
                double  *d_dv_rm  = c->rm_div ? (double *)((char *)d_rm_meta + rlo_b + rn_b + kc_b + sw_b) : NULL;
                if (d_dv_rm) cudaMemcpyAsync(d_dv_rm, c->rm_div, ns * sizeof(double), cudaMemcpyHostToDevice, stream);
                cudaMemcpyAsync(d_raw_rm, c->raw, raw_bytes, cudaMemcpyHostToDevice, stream);
                cudaMemcpyAsync(d_rlo_rm, c->rlo, ns * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
                cudaMemcpyAsync(d_rn_rm,  c->rn,  ns * sizeof(int32_t), cudaMemcpyHostToDevice, stream);
                cudaMemcpyAsync(d_kc_rm,  c->k_c, ns * sizeof(int64_t), cudaMemcpyHostToDevice, stream);
                const size_t smem = (size_t)32 * (size_t)mwin * sizeof(double);
                k_prep_rm_run<0><<<(unsigned)c->n_sft, 32, smem, stream>>>(
                    (const float2 *)d_raw_rm, c->n_read, d_rlo_rm, d_rn_rm, d_kc_rm, NULL,
                    NULL, 0, -1, NULL, 0, NULL, 0, X,
                    (int32_t)c->n_sft, c->n_half, c->mb, mwin,
                    c->n_fft, c->n_ext, c->T, bias, d_dv_rm, 0.0, d_sw_rm, NULL, 0, 0, NULL, NULL, 0u);
                cudaMemcpyAsync(c->sqrtw, d_sw_rm, ns * sizeof(double), cudaMemcpyDeviceToHost, stream);
                if (cudaStreamSynchronize(stream) != cudaSuccess) { st = VN_EINTERNAL; goto fail; }
                if (raw_bytes > (256ULL << 20)) vn_gpu_scratch_release_slot(0);
                for (int64_t al = 0; al < c->n_sft; al++) {
                    wsum += c->sqrtw[al];
                    wcount++;
                }
            } else {
                const size_t nfft = (size_t)c->n_fft;
                c->rm_fft_in = (cufftComplex *)vn_arena_alloc(arena, sizeof(cufftComplex) * ns * nfft, 0);
                double *p2   = (double *)malloc(sizeof(double) * (size_t)c->n_read * 3);
                if (!c->rm_fft_in || !p2) { free(p2); st = VN_ENOMEM; goto fail; }
                double *med = p2 + c->n_read, *work = med + c->n_read;
                memset(c->rm_fft_in, 0, sizeof(cufftComplex) * ns * nfft);
                const double inv_sqrt_n = 1.0 / sqrt((double)nfft);
                for (int64_t al = 0; al < c->n_sft; al++) {
                    const vn_cf32 *X0 = c->raw + (size_t)al * (size_t)c->n_read;
                    const int32_t nr = c->rn[al];
                    const int64_t kfirst = c->k_c[al] - c->n_half - c->mb + c->rlo[al];
                    for (int32_t j = 0; j < nr; j++)
                        p2[j] = (double)X0[j].re * X0[j].re + (double)X0[j].im * X0[j].im;
                    const double rm_div = vn__rm_floor(p2, nr, mwin, spec->median_bias, 2 * (int64_t)c->n_half + 1, med, work);
                    double inv_s_sum = 0.0;
                    cufftComplex *in = c->rm_fft_in + (size_t)al * nfft;
                    for (int64_t k = c->k_c[al] - c->n_half; k <= c->k_c[al] + c->n_half; k++) {
                        int64_t j = k - kfirst;
                        double e2 = med[j] / rm_div;
                        double sc = (e2 > 0.0) ? (1.0 / sqrt(e2)) : 0.0;
                        inv_s_sum += (e2 > 0.0) ? (0.5 * c->T / e2) : 0.0;
                        double fk = (double)k / c->T;
                        int masked = 0;
                        for (int64_t m = 0; m < d->n_masks; m++) {
                            const vn_line_mask *lm = &d->masks[m];
                            if (lm->det != X || fk < lm->f_lo || fk > lm->f_hi) continue;
                            if (lm->t_lo == 0 && lm->t_hi == 0) { masked = 1; break; }
                            if (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo) { masked = 1; break; }
                        }
                        if (!masked) {
                            size_t o_idx = (size_t)((k - c->k_c[al] + (int64_t)nfft) % (int64_t)nfft);
                            in[o_idx].x = (float)((double)X0[j].re * sc * inv_sqrt_n);
                            in[o_idx].y = (float)((double)X0[j].im * sc * inv_sqrt_n);
                        } else if (fill_mode) { /* prep.mask_fill = "noise" (mask_fill.h, as the CPU prep) */
                            size_t o_idx = (size_t)((k - c->k_c[al] + (int64_t)nfft) % (int64_t)nfft);
                            vn_mf_value(fill_seed, X, dd->t_start[al], k, inv_sqrt_n, &in[o_idx].x, &in[o_idx].y);
                        }
                    }
                    c->sqrtw[al] = inv_s_sum / (double)(2 * c->n_half + 1);
                    wsum += c->sqrtw[al];
                    wcount++;
                }
                free(p2);
            }
        }
    }

    if (!(wsum > 0.0) || wcount == 0) { st = VN_EINVAL; goto fail; }
    {
        const double wmean = wsum / (double)wcount;
        for (int X = 0; X < n_det; X++)
            for (int64_t al = 0; al < C[X].n_sft; al++)
                C[X].sqrtw[al] = sqrt(C[X].sqrtw[al] / wmean);
    }
    for (int X = 0; X < n_det; X++) {
        double s = 0.0;
        for (int64_t al = 0; al < C[X].n_sft; al++) s += C[X].sqrtw[al] * C[X].sqrtw[al];
        s /= (double)C[X].n_sft;
        double Sref;
        if (noise == VN_NOISE_KNOWN) {
            double inv = 0.0;
            for (int64_t al = 0; al < C[X].n_sft; al++) {
                double q = d->det[X].sqrt_sn ? d->det[X].sqrt_sn[al] : d->sqrt_sn_known[X];
                inv += 1.0 / (q * q);
            }
            Sref = (double)C[X].n_sft / inv;
        } else {
            Sref = 1.0 / (wsum / (double)wcount * s);
        }
        out->scale[X] = 1.0 / sqrt(0.5 * C[X].T * Sref);
    }

    /* Upload line masks once if present */
    if (d->n_masks > 0) {
        size_t mb = (size_t)d->n_masks * sizeof(vn_gpu_mask_t);
        if ((st = vn_gpu_scratch_get(7, mb, &d_masks)) != VN_OK) goto fail;
        vn_gpu_mask_t *hm = (vn_gpu_mask_t *)malloc(mb);
        if (!hm) { st = VN_ENOMEM; goto fail; }
        for (int64_t m = 0; m < d->n_masks; m++) {
            hm[m].det  = d->masks[m].det;
            hm[m].f_lo = d->masks[m].f_lo;
            hm[m].f_hi = d->masks[m].f_hi;
            hm[m].t_lo = d->masks[m].t_lo;
            hm[m].t_hi = d->masks[m].t_hi;
        }
        cudaMemcpyAsync(d_masks, hm, mb, cudaMemcpyHostToDevice, stream);
        cudaStreamSynchronize(stream);
        free(hm);
    }

    /* ---- GPU Stage 1 + Stage 2 per detector (double-buffered stream_xfer / stream_compute overlap) ---- */
    {
    cudaStream_t xfer = (cudaStream_t)vn_gpu_stream_xfer();
    size_t max_raw_b = 0, max_meta_b = 0;
    for (int X = 0; X < n_det; X++) {
        size_t ns = (size_t)C[X].n_sft;
        size_t rb = (noise == VN_NOISE_KNOWN) ? (ns * (size_t)C[X].n_read * sizeof(float2)) : 0;
        size_t mb = ((ns * sizeof(double) + 15) & ~15u) + ((ns * sizeof(int64_t) + 15) & ~15u) +
                    ((ns * sizeof(int32_t) + 15) & ~15u) + 3 * ((ns * sizeof(float) + 15) & ~15u) +
                    2 * (((size_t)C[X].dd->timing.n * sizeof(double) + 15) & ~15u) + 64;
        if (rb > max_raw_b) max_raw_b = rb;
        if (mb > max_meta_b) max_meta_b = mb;
    }
    size_t meta_stride = (max_meta_b + 63u) & ~63u;
    size_t raw_stride = (max_raw_b + 63u) & ~63u;
    size_t pin_slot_sz = meta_stride + raw_stride;
    int release_big = 0;
    for (int X = 0; X < n_det; X++) {
        size_t eb = (size_t)C[X].n_sft * (size_t)C[X].n_ext * sizeof(float2);
        size_t rb = (size_t)C[X].n_sft * (size_t)C[X].n_read * sizeof(float2);
        if (eb + rb > (256ULL << 20)) release_big = 1;
    }
    int n_slots = (n_det > 1 && noise == VN_NOISE_KNOWN && !release_big) ? 2 : 1;
    uint8_t *pin_base = (n_slots * pin_slot_sz <= (96ULL << 20)) ? (uint8_t *)vn_gpu_staging_get(n_slots * pin_slot_sz) : NULL;
    if (!pin_base && pin_slot_sz <= (96ULL << 20)) {
        n_slots = 1;
        pin_base = (uint8_t *)vn_gpu_staging_get(pin_slot_sz);
    }

    static cudaEvent_t s_ev_h2d[2] = {NULL, NULL};
    static cudaEvent_t s_ev_ing[2] = {NULL, NULL};
    static cudaEvent_t s_ev_half = NULL;
    void *d_meta_pool = NULL;
    if ((st = vn_gpu_scratch_get(3, (size_t)n_slots * meta_stride, &d_meta_pool)) != VN_OK) {
        goto fail;
    }
    if (!s_ev_h2d[0]) {
        cudaEventCreateWithFlags(&s_ev_h2d[0], cudaEventDisableTiming);
        cudaEventCreateWithFlags(&s_ev_h2d[1], cudaEventDisableTiming);
        cudaEventCreateWithFlags(&s_ev_ing[0], cudaEventDisableTiming);
        cudaEventCreateWithFlags(&s_ev_ing[1], cudaEventDisableTiming);
        cudaEventCreateWithFlags(&s_ev_half,   cudaEventDisableTiming);
    }

    for (int X = 0; X < n_det; X++) {
        gpu_det_ctx_t *c = &C[X];
        const vn_data_det *dd = c->dd;
        const size_t ns = (size_t)c->n_sft;
        const size_t nfft = (size_t)c->n_fft;
        const size_t next = (size_t)c->n_ext;
        const double inv_sqrt_n = 1.0 / sqrt((double)nfft);
        const double fs_det = (double)c->n_fft / c->T;

        int64_t D = (int64_t)ceil(2.0 * ((double)c->n_half + 0.5) / c->T / fs_out - 1.0e-9);
        if (D < 1) D = 1;
        if (D > 1 && !(spec->fs_over_band > 1.05)) { st = VN_EINVAL; break; }
        const double dt_mid = dt / (double)D;
        const double gain = sqrt(fs_det / fs_out);

        int slot = (n_slots == 2) ? (X & 1) : 0;
        if (n_slots == 2 && X >= 2) {
            cudaEventSynchronize(s_ev_ing[slot]);
        } else if (n_slots == 1 && X > 0) {
            cudaStreamSynchronize(stream);
        }

        size_t ts_b  = (ns * sizeof(double) + 15) & ~15u;
        size_t kc_b  = (ns * sizeof(int64_t) + 15) & ~15u;
        size_t rlo_b = (ns * sizeof(int32_t) + 15) & ~15u;
        size_t sa_b  = (ns * sizeof(float) + 15) & ~15u;
        size_t aw_b  = (ns * sizeof(float) + 15) & ~15u;
        size_t bw_b  = (ns * sizeof(float) + 15) & ~15u;
        size_t tt_b  = ((size_t)dd->timing.n * sizeof(double) + 15) & ~15u;

        void *d_meta = (char *)d_meta_pool + (size_t)slot * meta_stride;
        char *h_meta = pin_base ? (char *)(pin_base + (size_t)slot * pin_slot_sz) : (char *)malloc(meta_stride);
        if (!h_meta) { st = VN_ENOMEM; break; }

        size_t off = 0;
        double  *h_ts  = (double *)(h_meta + off);  double  *d_ts  = (double *)((char *)d_meta + off);  off += ts_b;
        int64_t *h_kc  = (int64_t *)(h_meta + off); int64_t *d_kc  = (int64_t *)((char *)d_meta + off); off += kc_b;
        int32_t *h_rlo = (int32_t *)(h_meta + off); int32_t *d_rlo = (int32_t *)((char *)d_meta + off); off += rlo_b;
        float   *h_sa  = (float *)(h_meta + off);   float   *d_sa  = (float *)((char *)d_meta + off);   off += sa_b;
        float   *h_aw  = (float *)(h_meta + off);   float   *d_aw  = (float *)((char *)d_meta + off);   off += aw_b;
        float   *h_bw  = (float *)(h_meta + off);   float   *d_bw  = (float *)((char *)d_meta + off);   off += bw_b;
        double  *h_dl  = (double *)(h_meta + off);  double  *d_dl  = (double *)((char *)d_meta + off);  off += tt_b;
        double  *h_ddl = (double *)(h_meta + off);  double  *d_ddl = (double *)((char *)d_meta + off);  off += tt_b;

        memcpy(h_ts,  dd->t_start, ns * sizeof(double));
        memcpy(h_kc,  c->k_c,      ns * sizeof(int64_t));
        memcpy(h_rlo, c->rlo,      ns * sizeof(int32_t));
        for (int64_t al = 0; al < c->n_sft; al++) {
            if (noise == VN_NOISE_KNOWN) {
                double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                h_sa[al] = (float)(inv_sqrt_n / sqrt(0.5 * c->T * s * s));
            } else {
                h_sa[al] = 0.0f;
            }
            h_aw[al] = (float)(c->a_mid[al] * c->sqrtw[al]);
            h_bw[al] = (float)(c->b_mid[al] * c->sqrtw[al]);
        }
        memcpy(h_dl,  dd->timing.delay,  (size_t)dd->timing.n * sizeof(double));
        memcpy(h_ddl, dd->timing.ddelay, (size_t)dd->timing.n * sizeof(double));

        cudaStream_t h2d_s = (n_slots == 2) ? xfer : stream;
        cudaMemcpyAsync(d_meta, h_meta, off, cudaMemcpyHostToDevice, h2d_s);

        /* Stage 1: upload raw bins on stream_xfer, then ingress + strided in-place cuFFT + 80-sample halos on compute! */
        size_t ext_bytes = ns * next * sizeof(float2);
        void *d_ext = NULL;
        if ((st = vn_gpu_scratch_get(1, ext_bytes, &d_ext)) != VN_OK) {
            if (!pin_base) { cudaStreamSynchronize(h2d_s); free(h_meta); }
            break;
        }

        /* Helper lambda: stream-copy SFT range [al0, al1) into pinned buffer and issue ~1 MiB H2D chunks on h2d_s */
        auto stream_upload_sfts = [&](int64_t al0, int64_t al1, vn_cf32 *h_buf, void *d_raw_dst, cudaStream_t s_up) {
            const size_t chunk_target = 1ULL << 20; /* 1 MiB chunks: starts PCIe DMA in ~50 us! */
            const size_t sft_bytes = (size_t)c->n_read * sizeof(vn_cf32);
            if (sft_bytes >= chunk_target) {
                for (int64_t al = al0; al < al1; al++) {
                    int64_t klo = c->k_c[al] - c->n_half + c->rlo[al];
                    const char *src_row = (const char *)(dd->bins + (size_t)al * (size_t)dd->n_bins + (size_t)(klo - dd->k0));
                    char *dst_row = (char *)(h_buf + (size_t)al * (size_t)c->n_read);
                    char *dev_row = (char *)d_raw_dst + (size_t)al * sft_bytes;
                    size_t row_b = sizeof(vn_cf32) * (size_t)c->rn[al];
                    for (size_t off_b = 0; off_b < row_b; off_b += chunk_target) {
                        size_t n_b = (off_b + chunk_target <= row_b) ? chunk_target : (row_b - off_b);
                        memcpy(dst_row + off_b, src_row + off_b, n_b);
                        cudaMemcpyAsync(dev_row + off_b, dst_row + off_b, n_b, cudaMemcpyHostToDevice, s_up);
                    }
                }
            } else {
                int64_t sft_per_chunk = (int64_t)(chunk_target / (sft_bytes > 0 ? sft_bytes : 1));
                if (sft_per_chunk < 1) sft_per_chunk = 1;
                for (int64_t a_ch = al0; a_ch < al1; a_ch += sft_per_chunk) {
                    int64_t a_end = (a_ch + sft_per_chunk <= al1) ? (a_ch + sft_per_chunk) : al1;
                    for (int64_t al = a_ch; al < a_end; al++) {
                        int64_t klo = c->k_c[al] - c->n_half + c->rlo[al];
                        memcpy(h_buf + (size_t)al * (size_t)c->n_read,
                               dd->bins + (size_t)al * (size_t)dd->n_bins + (size_t)(klo - dd->k0),
                               sizeof(vn_cf32) * (size_t)c->rn[al]);
                    }
                    size_t off_b = (size_t)a_ch * sft_bytes;
                    size_t n_b = (size_t)(a_end - a_ch) * sft_bytes;
                    cudaMemcpyAsync((char *)d_raw_dst + off_b, (const char *)h_buf + off_b, n_b,
                                    cudaMemcpyHostToDevice, s_up);
                }
            }
        };

        /* Check if we can pipeline the last detector's H2D with its own ingress + cuFFT + halos + WLS resampling! */
        const int od = merged ? 0 : X;
        float *d_xr = (float *)d_ore + (size_t)od * (size_t)n_chan * (size_t)stride;
        float *d_xi = (float *)d_oim + (size_t)od * (size_t)n_chan * (size_t)stride;
        float *d_wr = (float *)d_ow  + (size_t)od * (size_t)n_wrow * (size_t)stride;
        uint64_t *d_vb = (uint64_t *)d_ov + (size_t)od * (size_t)n_words;

        vn_gpu_timing_t gtt;
        gtt.delay = d_dl;
        gtt.ddelay = d_ddl;
        gtt.n = dd->timing.n;
        gtt.t0_gps = dd->timing.t0_gps;
        gtt.dt = dd->timing.dt;

        const int can_split_last = (X == n_det - 1 && noise == VN_NOISE_KNOWN && c->raw == NULL &&
                                    pin_base != NULL && !release_big && D == 1 && c->n_sft >= 2 &&
                                    (size_t)c->n_sft * (size_t)c->n_read * sizeof(float2) >= (2ULL << 20));
        int split_done = 0;

        if (can_split_last) {
            size_t raw_bytes = ns * (size_t)c->n_read * sizeof(float2);
            void *d_raw = NULL;
            int raw_scratch_slot = (slot == 0) ? 2 : 0;
            if ((st = vn_gpu_scratch_get(raw_scratch_slot, raw_bytes, &d_raw)) != VN_OK) {
                break;
            }
            vn_cf32 *pin_raw = (vn_cf32 *)(pin_base + (size_t)slot * pin_slot_sz + meta_stride);
            int32_t s_half = (c->n_sft >= 4) ? (int32_t)((c->n_sft * 3) / 4) : (int32_t)(c->n_sft / 2);
            int32_t s_rem = (int32_t)c->n_sft - s_half;

            /* Upload first [0, s_half) on xfer in 1 MiB chunks, signal stream_compute to start ingress+cuFFT! */
            stream_upload_sfts(0, s_half, pin_raw, d_raw, xfer);
            cudaEventRecord(s_ev_half, xfer);

            cudaStreamWaitEvent(stream, s_ev_half, 0);
            dim3 blk1(256);
            dim3 grd1a((unsigned)((nfft + 255) / 256), (unsigned)s_half);
            k_prep_sft_ingress_known<<<grd1a, blk1, 0, stream>>>(
                (const float2 *)d_raw, c->n_read, d_rlo, d_kc, d_sa, d_ts,
                (const vn_gpu_mask_t *)d_masks, (int32_t)d->n_masks, X,
                0, s_half, c->n_half, c->n_fft, c->n_ext, c->T, (cufftComplex *)d_ext, fill_mode, fill_seed);
            cufftHandle plan_a, plan_b;
            if ((st = vn_gpu_cufft_plan_get_strided(c->n_fft, s_half, c->n_ext, CUFFT_INVERSE, &plan_a)) != VN_OK) break;
            cufftComplex *d_ext_inner = (cufftComplex *)d_ext + VN_GPU_PAD;
            cufftResult cr_a = cufftExecC2C(plan_a, d_ext_inner, d_ext_inner, CUFFT_INVERSE);
            if (cr_a != CUFFT_SUCCESS) {
                st = vn_gpu_report_cufft_err("gpu_prep_wls/plan_a_cufftExecC2C", (int)cr_a);
                break;
            }

            /* Overlap early halos + WLS resampling for blocks safely inside [0, s_half - 1) while [s_half, n_sft) DMAs! */
            int64_t total_blk256 = (stride + 255) / 256;
            if (total_blk256 * 4 < n_words) total_blk256 = (n_words + 3) / 4;
            int64_t early_blk256 = 0;
            if (s_half >= 2) {
                double t_safe = dd->t_start[s_half - 1] - 600.0;
                if (t_safe > t0) {
                    int64_t j_safe = (int64_t)floor((t_safe - t0) / dt) - 256;
                    if (j_safe > 0) {
                        early_blk256 = j_safe / 256;
                        if (early_blk256 > total_blk256) early_blk256 = total_blk256;
                    }
                }
                if (early_blk256 > 0) {
                    k_prep_extend_halos<<<(unsigned)(s_half - 1), 128, 0, stream>>>(
                        d_ts, d_kc, 0, s_half - 1, (int32_t)c->n_sft, c->n_fft, c->n_ext, c->T, (float2 *)d_ext);
                    k_prep_wls_fused_d1<<<(unsigned)early_blk256, 256, 0, stream>>>(
                        (const float2 *)d_ext, c->n_fft, c->n_ext, d_ts, d_kc, d_aw, d_bw,
                        (int32_t)c->n_sft, c->T, fs_det, gtt, d_wls, ntap,
                        t0, dt, tref, fc, fd, fdd, (float)gain, n_samp, stride,
                        0, merged, X, d_xr, d_xi, d_wr, d_vb);
                }
            }

            /* Upload remaining [s_half, n_sft) on xfer concurrently with GPU compute above! */
            stream_upload_sfts(s_half, c->n_sft, pin_raw, d_raw, xfer);
            cudaEventRecord(s_ev_h2d[slot], xfer);
            cudaStreamWaitEvent(stream, s_ev_h2d[slot], 0);

            dim3 grd1b((unsigned)((nfft + 255) / 256), (unsigned)s_rem);
            k_prep_sft_ingress_known<<<grd1b, blk1, 0, stream>>>(
                (const float2 *)d_raw, c->n_read, d_rlo, d_kc, d_sa, d_ts,
                (const vn_gpu_mask_t *)d_masks, (int32_t)d->n_masks, X,
                s_half, s_rem, c->n_half, c->n_fft, c->n_ext, c->T, (cufftComplex *)d_ext, fill_mode, fill_seed);
            if ((st = vn_gpu_cufft_plan_get_strided(c->n_fft, s_rem, c->n_ext, CUFFT_INVERSE, &plan_b)) != VN_OK) break;
            cufftComplex *d_ext_inner_b = d_ext_inner + (size_t)s_half * next;
            cufftResult cr_b = cufftExecC2C(plan_b, d_ext_inner_b, d_ext_inner_b, CUFFT_INVERSE);
            if (cr_b != CUFFT_SUCCESS) {
                st = vn_gpu_report_cufft_err("gpu_prep_wls/plan_b_cufftExecC2C", (int)cr_b);
                break;
            }
            int32_t h_off = (early_blk256 > 0) ? (s_half - 1) : 0;
            int32_t h_cnt = (int32_t)c->n_sft - h_off;
            k_prep_extend_halos<<<(unsigned)h_cnt, 128, 0, stream>>>(
                d_ts, d_kc, h_off, h_cnt, (int32_t)c->n_sft, c->n_fft, c->n_ext, c->T, (float2 *)d_ext);
            if (cnt) vn_count(cnt, VN_U_SERIES_IN, (uint64_t)c->n_sft * (uint64_t)c->n_fft);

            int64_t rem_blk256 = total_blk256 - early_blk256;
            if (rem_blk256 > 0) {
                k_prep_wls_fused_d1<<<(unsigned)rem_blk256, 256, 0, stream>>>(
                    (const float2 *)d_ext, c->n_fft, c->n_ext, d_ts, d_kc, d_aw, d_bw,
                    (int32_t)c->n_sft, c->T, fs_det, gtt, d_wls, ntap,
                    t0, dt, tref, fc, fd, fdd, (float)gain, n_samp, stride,
                    early_blk256, merged, X, d_xr, d_xi, d_wr, d_vb);
            }
            if (cnt) vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_samp);
            split_done = 1;
        }

        if (!split_done) {
        if (noise == VN_NOISE_KNOWN) {
            size_t raw_bytes = ns * (size_t)c->n_read * sizeof(float2);
            void *d_raw = NULL;
            int raw_scratch_slot = (slot == 0) ? 2 : 0;
            if ((st = vn_gpu_scratch_get(raw_scratch_slot, raw_bytes, &d_raw)) != VN_OK) {
                if (!pin_base) { cudaStreamSynchronize(h2d_s); free(h_meta); }
                break;
            }
            vn_cf32 *pin_raw = pin_base ? (vn_cf32 *)(pin_base + (size_t)slot * pin_slot_sz + meta_stride) : NULL;
            if (c->raw == NULL) {
                if (pin_raw) {
                    stream_upload_sfts(0, c->n_sft, pin_raw, d_raw, h2d_s);
                } else {
                    vn_cf32 *tmp_alloc = (vn_cf32 *)malloc(raw_bytes);
                    if (!tmp_alloc) { if (!pin_base) { cudaStreamSynchronize(h2d_s); free(h_meta); } st = VN_ENOMEM; break; }
                    for (int64_t al = 0; al < c->n_sft; al++) {
                        int64_t klo = c->k_c[al] - c->n_half + c->rlo[al];
                        memcpy(tmp_alloc + (size_t)al * (size_t)c->n_read,
                               dd->bins + (size_t)al * (size_t)dd->n_bins + (size_t)(klo - dd->k0),
                               sizeof(vn_cf32) * (size_t)c->rn[al]);
                    }
                    cudaMemcpyAsync(d_raw, tmp_alloc, raw_bytes, cudaMemcpyHostToDevice, h2d_s);
                    cudaStreamSynchronize(h2d_s);
                    free(tmp_alloc);
                }
            } else if (pin_raw) {
                memcpy(pin_raw, c->raw, raw_bytes);
                cudaMemcpyAsync(d_raw, pin_raw, raw_bytes, cudaMemcpyHostToDevice, h2d_s);
            } else {
                cudaMemcpyAsync(d_raw, c->raw, raw_bytes, cudaMemcpyHostToDevice, h2d_s);
            }
            if (n_slots == 2) {
                cudaEventRecord(s_ev_h2d[slot], xfer);
                cudaStreamWaitEvent(stream, s_ev_h2d[slot], 0);
            }
            dim3 blk1(256);
            dim3 grd1((unsigned)((nfft + 255) / 256), (unsigned)c->n_sft);
            k_prep_sft_ingress_known<<<grd1, blk1, 0, stream>>>(
                (const float2 *)d_raw, c->n_read, d_rlo, d_kc, d_sa, d_ts,
                (const vn_gpu_mask_t *)d_masks, (int32_t)d->n_masks, X,
                0, (int32_t)c->n_sft, c->n_half, c->n_fft, c->n_ext, c->T, (cufftComplex *)d_ext, fill_mode, fill_seed);
            if (release_big) {
                cudaStreamSynchronize(stream);
                vn_gpu_scratch_release_slot(raw_scratch_slot);
            }
        } else if (c->rm_fft_in != NULL) {
            cudaMemcpy2DAsync((cufftComplex *)d_ext + VN_GPU_PAD, next * sizeof(cufftComplex),
                              c->rm_fft_in, nfft * sizeof(cufftComplex),
                              nfft * sizeof(cufftComplex), ns, cudaMemcpyHostToDevice, stream);
        } else {
            /* GPU running-median ingress directly into strided d_ext + O(1) static line-mask bitmap */
            const size_t raw_bytes = ns * (size_t)c->n_read * sizeof(float2);
            void *d_raw_rm = NULL;
            if ((st = vn_gpu_scratch_get(0, raw_bytes, &d_raw_rm)) != VN_OK) {
                if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); }
                break;
            }
            cudaMemsetAsync(d_ext, 0, ext_bytes, stream);
            cudaMemcpyAsync(d_raw_rm, c->raw, raw_bytes, cudaMemcpyHostToDevice, stream);

            /* Build compact O(1) static-mask bitmap over [k_min, k_max] and per-det time-limited list */
            int64_t k_min = INT64_MAX, k_max = INT64_MIN;
            for (int64_t al = 0; al < c->n_sft; al++) {
                int64_t a0 = c->k_c[al] - c->n_half, a1 = c->k_c[al] + c->n_half;
                if (a0 < k_min) k_min = a0;
                if (a1 > k_max) k_max = a1;
            }
            int64_t k_span = (k_max >= k_min) ? (k_max - k_min + 1) : 0;
            const int use_smap = (k_span > 0 && k_span <= (1 << 20));
            size_t rn_b = (ns * sizeof(int32_t) + 15u) & ~15u;
            size_t sm_b = use_smap ? (((size_t)k_span + 15u) & ~15u) : 0;
            int32_t n_tlim = 0;
            double f_lo_tile = (double)k_min / c->T, f_hi_tile = (double)k_max / c->T;
            if (use_smap && d->n_masks > 0) {
                for (int64_t m = 0; m < d->n_masks; m++) {
                    const vn_line_mask *lm = &d->masks[m];
                    if (lm->det != X || lm->f_hi < f_lo_tile || lm->f_lo > f_hi_tile) continue;
                    if (!(lm->t_lo == 0 && lm->t_hi == 0)) n_tlim++;
                }
            }
            size_t tl_b = ((size_t)n_tlim * sizeof(vn_gpu_mask_t) + 15u) & ~15u;
            const size_t dv_b = c->rm_div ? ((ns * sizeof(double) + 15u) & ~15u) : 0;
            /* Mask fill: fix-up counter (16 B, zeroed by the h_aux upload) + list; an entry is first a packed (al, idx), then
             * reused for the host value (vn_rm_fix_t, 16 B). The expected count is ~1e-5 per masked bin. */
            const int fix_all = fill_mode ? vn__rm_fill_fixall() : 0;
            const unsigned int fix_cap =
                !fill_mode ? 0u
                           : (fix_all ? 64u : (unsigned int)((ns * (size_t)(2 * c->n_half + 1)) / 1024u + 1024u));
            const size_t fx_b = fill_mode ? (16u + (size_t)fix_cap * sizeof(vn_rm_fix_t)) : 0;
            void *d_aux = NULL;
            if ((st = vn_gpu_scratch_get(2, rn_b + sm_b + tl_b + dv_b + fx_b + 16u, &d_aux)) != VN_OK) {
                if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); }
                break;
            }
            char *h_aux = (char *)calloc(1, rn_b + sm_b + tl_b + dv_b + fx_b + 16u);
            if (!h_aux) {
                if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); }
                st = VN_ENOMEM;
                break;
            }
            memcpy(h_aux, c->rn, ns * sizeof(int32_t));
            uint8_t *d_smap = NULL;
            vn_gpu_mask_t *d_tlim = NULL;
            if (use_smap) {
                uint8_t *h_smap = (uint8_t *)(h_aux + rn_b);
                vn_gpu_mask_t *h_tlim = (vn_gpu_mask_t *)(h_aux + rn_b + sm_b);
                int32_t ti = 0;
                for (int64_t m = 0; m < d->n_masks; m++) {
                    const vn_line_mask *lm = &d->masks[m];
                    if (lm->det != X || lm->f_hi < f_lo_tile || lm->f_lo > f_hi_tile) continue;
                    if (lm->t_lo == 0 && lm->t_hi == 0) {
                        int64_t ka = (int64_t)ceil(lm->f_lo * c->T);
                        int64_t kb = (int64_t)floor(lm->f_hi * c->T);
                        if (ka < k_min) ka = k_min;
                        if (kb > k_max) kb = k_max;
                        for (int64_t kk = ka; kk <= kb; kk++) {
                            double fk = (double)kk / c->T;
                            if (fk >= lm->f_lo && fk <= lm->f_hi) h_smap[kk - k_min] = 1;
                        }
                    } else if (ti < n_tlim) {
                        h_tlim[ti].det  = lm->det;
                        h_tlim[ti].f_lo = lm->f_lo;
                        h_tlim[ti].f_hi = lm->f_hi;
                        h_tlim[ti].t_lo = lm->t_lo;
                        h_tlim[ti].t_hi = lm->t_hi;
                        ti++;
                    }
                }
                d_smap = (uint8_t *)((char *)d_aux + rn_b);
                if (n_tlim > 0) d_tlim = (vn_gpu_mask_t *)((char *)d_aux + rn_b + sm_b);
            }
            const double *d_dv = NULL;
            if (c->rm_div) {
                memcpy(h_aux + rn_b + sm_b + tl_b, c->rm_div, ns * sizeof(double));
                d_dv = (const double *)((char *)d_aux + rn_b + sm_b + tl_b);
            }
            unsigned int *d_fix_cnt = fill_mode ? (unsigned int *)((char *)d_aux + rn_b + sm_b + tl_b + dv_b) : NULL;
            unsigned long long *d_fix = fill_mode ? (unsigned long long *)((char *)d_fix_cnt + 16u) : NULL;
            cudaMemcpyAsync(d_aux, h_aux, rn_b + sm_b + tl_b + dv_b + (fill_mode ? 16u : 0u), cudaMemcpyHostToDevice, stream);
            const double bias = vn__rngmed_bias(mwin);
            const size_t smem = (size_t)32 * (size_t)mwin * sizeof(double);
            k_prep_rm_run<1><<<(unsigned)c->n_sft, 32, smem, stream>>>(
                (const float2 *)d_raw_rm, c->n_read, d_rlo, (const int32_t *)d_aux, d_kc, d_ts,
                d_smap, k_min, k_max, d_tlim, n_tlim,
                (const vn_gpu_mask_t *)d_masks, (int32_t)d->n_masks, X,
                (int32_t)c->n_sft, c->n_half, c->mb, mwin,
                c->n_fft, c->n_ext, c->T, bias, d_dv, inv_sqrt_n, NULL, (cufftComplex *)d_ext,
                fill_mode ? (fix_all ? 2 : 1) : 0, fill_seed, d_fix_cnt, d_fix, fix_cap);
            if (fill_mode) {
                /* Mask fill: exact host values for the listed fill bins (vn_mf_value, as the CPU prep / host path) */
                unsigned int n_fix = 0;
                cudaMemcpyAsync(&n_fix, d_fix_cnt, sizeof(n_fix), cudaMemcpyDeviceToHost, stream);
                if (cudaStreamSynchronize(stream) != cudaSuccess) {
                    free(h_aux);
                    if (!pin_base) free(h_meta);
                    st = VN_EINTERNAL;
                    break;
                }
                void *d_big = NULL; /* list overflow (never expected outside the fix-all test mode): rerun with room */
                if (n_fix > fix_cap) {
                    const size_t big_b = 16u + (size_t)n_fix * sizeof(vn_rm_fix_t);
                    if (cudaMalloc(&d_big, big_b) != cudaSuccess) {
                        free(h_aux);
                        if (!pin_base) free(h_meta);
                        st = VN_ENOMEM;
                        break;
                    }
                    d_fix_cnt = (unsigned int *)d_big;
                    d_fix = (unsigned long long *)((char *)d_big + 16u);
                    cudaMemsetAsync(d_fix_cnt, 0, 16u, stream);
                    k_prep_rm_run<1><<<(unsigned)c->n_sft, 32, smem, stream>>>(
                        (const float2 *)d_raw_rm, c->n_read, d_rlo, (const int32_t *)d_aux, d_kc, d_ts,
                        d_smap, k_min, k_max, d_tlim, n_tlim,
                        (const vn_gpu_mask_t *)d_masks, (int32_t)d->n_masks, X,
                        (int32_t)c->n_sft, c->n_half, c->mb, mwin,
                        c->n_fft, c->n_ext, c->T, bias, d_dv, inv_sqrt_n, NULL, (cufftComplex *)d_ext,
                        fix_all ? 2 : 1, fill_seed, d_fix_cnt, d_fix, n_fix);
                }
                vn_status fst = VN_OK;
                if (n_fix > 0) fst = vn__rm_fill_fixup(c, X, dd->t_start, fill_seed, inv_sqrt_n, n_fix, d_fix,
                                                       (cufftComplex *)d_ext, stream);
                if (getenv("VN_GPU_DEBUG"))
                    fprintf(stderr, "[vn gpu_prep] rm kernel noise fill det %d: %u host fix-ups%s\n", X, n_fix,
                            fix_all ? " (fix-all test mode)" : "");
                if (cudaStreamSynchronize(stream) != cudaSuccess && fst == VN_OK) fst = VN_EINTERNAL;
                if (d_big) cudaFree(d_big);
                if (fst != VN_OK) {
                    free(h_aux);
                    if (!pin_base) free(h_meta);
                    st = fst;
                    break;
                }
            } else {
                cudaStreamSynchronize(stream);
            }
            free(h_aux);
            if (release_big) vn_gpu_scratch_release_slot(0);
        }

        /* Batched strided cuFFT inverse C2C directly in-place on d_ext + VN_GPU_PAD (0 full-array copy!) */
        cufftHandle plan;
        if ((st = vn_gpu_cufft_plan_get_strided(c->n_fft, (int32_t)c->n_sft, c->n_ext, CUFFT_INVERSE, &plan)) != VN_OK) {
            if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); }
            break;
        }
        cufftComplex *d_ext_inner = (cufftComplex *)d_ext + VN_GPU_PAD;
        cufftResult cr_p = cufftExecC2C(plan, d_ext_inner, d_ext_inner, CUFFT_INVERSE);
        if (cr_p != CUFFT_SUCCESS) {
            if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); }
            st = vn_gpu_report_cufft_err("gpu_prep_wls/plan_cufftExecC2C", (int)cr_p);
            break;
        }

        /* Fill ONLY the 2*PAD=80 halo samples per SFT */
        k_prep_extend_halos<<<(unsigned)c->n_sft, 128, 0, stream>>>(
            d_ts, d_kc, 0, (int32_t)c->n_sft, (int32_t)c->n_sft, c->n_fft, c->n_ext, c->T, (float2 *)d_ext);
        if (cnt) vn_count(cnt, VN_U_SERIES_IN, (uint64_t)c->n_sft * (uint64_t)c->n_fft);

        if (D == 1) {
            unsigned n_blk256 = (unsigned)((stride + 255) / 256);
            if ((int64_t)n_blk256 * 4 < n_words) n_blk256 = (unsigned)((n_words + 3) / 4);
            k_prep_wls_fused_d1<<<n_blk256, 256, 0, stream>>>(
                (const float2 *)d_ext, c->n_fft, c->n_ext, d_ts, d_kc, d_aw, d_bw,
                (int32_t)c->n_sft, c->T, fs_det, gtt, d_wls, ntap,
                t0, dt, tref, fc, fd, fdd, (float)gain, n_samp, stride,
                0, merged, X, d_xr, d_xi, d_wr, d_vb);
            if (cnt) vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_samp);
        } else {
            double tr = (fs_out - Wb) / (fs_out * (double)D);
            int32_t hL = vn__kaiser_halflen(VN_GPU_LP_ATTEN_DB, tr);
            double *lp = (double *)malloc(sizeof(double) * (size_t)(2 * hL + 1));
            float *lpf = (float *)malloc(sizeof(float) * (size_t)(2 * hL + 1));
            if (!lp || !lpf) { free(lp); free(lpf); if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); } st = VN_ENOMEM; break; }
            vn__kaiser_lowpass(hL, 0.5 / (double)D, vn__kaiser_beta(VN_GPU_LP_ATTEN_DB), lp);
            for (int32_t m = 0; m <= 2 * hL; m++) lpf[m] = (float)(lp[m] * gain);
            free(lp);

            const int64_t n_mid = (n_samp - 1) * D + 1 + 2 * (int64_t)hL;
            const vn_gps_t tm0 = t0 - (double)hL * dt_mid;

            void *d_z = NULL, *d_zs = NULL, *d_lpf = NULL;
            if ((st = vn_gpu_scratch_get(4, (size_t)n_mid * sizeof(float2), &d_z)) != VN_OK ||
                (st = vn_gpu_scratch_get(5, (size_t)n_mid * sizeof(int32_t), &d_zs)) != VN_OK ||
                (st = vn_gpu_scratch_get(6, (size_t)(2 * hL + 1) * sizeof(float), &d_lpf)) != VN_OK) {
                free(lpf);
                if (!pin_base) { cudaStreamSynchronize(stream); free(h_meta); }
                break;
            }
            cudaMemcpyAsync(d_lpf, lpf, (size_t)(2 * hL + 1) * sizeof(float), cudaMemcpyHostToDevice, stream);

            const int64_t n_blk = (n_mid + 255) / 256;
            k_prep_wls_mid<<<(unsigned)n_blk, 256, 0, stream>>>(
                (const float2 *)d_ext, c->n_fft, c->n_ext, d_ts, d_kc,
                (int32_t)c->n_sft, c->T, fs_det, gtt, d_wls, ntap,
                tm0, dt_mid, tref, fc, fd, fdd, n_mid, (float2 *)d_z, (int32_t *)d_zs);

            k_prep_decimate_kaiser<<<(unsigned)n_words, VN_GPU_BLK, 0, stream>>>(
                (const float2 *)d_z, (const int32_t *)d_zs, (const float *)d_lpf, hL, D,
                d_aw, d_bw, n_samp, stride, merged, X, d_xr, d_xi, d_wr, d_vb);

            cudaStreamSynchronize(stream);
            free(lpf);
            if (cnt) vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_mid);
        }
        } /* end !split_done */

        if (n_slots == 2) cudaEventRecord(s_ev_ing[slot], stream);
        if (!pin_base) {
            cudaError_t ce = cudaStreamSynchronize(stream);
            if (ce != cudaSuccess) {
                free(h_meta);
                st = vn_gpu_report_cuda_err("gpu_prep_wls/chunk_sync", (int)ce, VN_EINTERNAL);
                break;
            }
            free(h_meta);
        }

        if (cnt) {
            vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)n_samp);
            vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)n_samp / spec->fs_over_band));
        }
    }

    if (st == VN_OK) {
        cudaError_t ce = cudaStreamSynchronize(stream);
        if (ce != cudaSuccess) st = vn_gpu_report_cuda_err("gpu_prep_wls/final_sync", (int)ce, VN_EINTERNAL);
    }
    if (release_big) {
        vn_gpu_scratch_release_slot(0);
        vn_gpu_scratch_release_slot(1);
        vn_gpu_scratch_release_slot(2);
    }
    } /* end double-buffered detector stage scope */
    if (st != VN_OK) goto fail;

    {
        cudaError_t ce = cudaGetLastError();
        if (ce != cudaSuccess) {
            st = vn_gpu_report_cuda_err("gpu_prep_wls/kernel", (int)ce, VN_EINTERNAL);
            goto fail;
        }
    }

    /* Non-resident mode (unit tests / CPU downstream): copy outputs D2H. Resident mode: zero D2H! */
    if (!vn_gpu_is_resident_mode()) {
        cudaMemcpyAsync(ore, d_ore, re_bytes, cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(oim, d_oim, re_bytes, cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(ow,  d_ow,  w_bytes,  cudaMemcpyDeviceToHost, stream);
        cudaMemcpyAsync(ov,  d_ov,  v_bytes,  cudaMemcpyDeviceToHost, stream);
        cudaError_t ce_d2h = cudaStreamSynchronize(stream);
        if (ce_d2h != cudaSuccess) {
            st = vn_gpu_report_cuda_err("gpu_prep_wls/d2h_sync", (int)ce_d2h, VN_EINTERNAL);
            goto fail;
        }
    }
    vn_gpu_res_commit_out(ore, re_bytes, d_ore, !vn_gpu_is_resident_mode());
    vn_gpu_res_commit_out(oim, re_bytes, d_oim, !vn_gpu_is_resident_mode());
    vn_gpu_res_commit_out(ow,  w_bytes,  d_ow,  !vn_gpu_is_resident_mode());
    vn_gpu_res_commit_out(ov,  v_bytes,  d_ov,  !vn_gpu_is_resident_mode());

    out->n_det = n_out_det;
    out->n_chan = n_chan;
    out->merged = merged;
    out->n_samp = n_samp;
    out->stride = stride;
    out->t0_gps = t0;
    out->dt = dt;
    out->f_het = fc;
    out->ref_time_gps = tref;
    out->re = ore;
    out->im = oim;
    out->weight = ow;
    out->valid = ov;

    vn_arena_release(arena, mark0);
    if (cnt) cnt->ns[VN_P_RESAMPLE] += vn__now_ns() - t_prep0;
    return VN_OK;

fail:
    vn_arena_release(arena, mark0);
    memset(out, 0, sizeof *out);
    return st;
}

extern "C" vn_status vn_gpu_prep_bandseries(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                            const vn_tile_geom *tile, vn_arena *arena, vn_bandseries *out,
                                            vn_counters *cnt) {
    return vn_gpu_prep_bandseries_opts(d, spec, box, tile, 0, 0.0, 0, 0, arena, out, cnt);
}
