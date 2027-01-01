/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Noise fill of masked SFT bins (plan key prep.mask_fill = "noise").
 *
 * A masked bin is filled with unit-variance complex Gaussian noise (E[re^2] = E[im^2] = 1/2 after whitening) instead of
 * zero, so templates whose track crosses a mask keep the unit-noise normalisation the thresholds assume; the signal part
 * in masked bins stays removed. The value is a pure function of (seed, detector index, SFT start, absolute bin k):
 * identical in every tile, thread order, run and backend. The seed is derived from the plan's rng.seed by the plan
 * decoder (vn_prep_spec.mask_fill_seed). Shared by the CPU prep (bandseries.c) and the GPU prep (gpu_prep_wls.cu,
 * gpu_exec.cu): host and device evaluate the same fp64 expressions and round once to fp32. The GPU running-median
 * kernel (k_prep_rm_run) is exact: it recomputes on the host every value that vn_mf_round_safe does not clear. */
#ifndef VN_MASK_FILL_H
#define VN_MASK_FILL_H

#include <math.h>
#include <stdint.h>

#ifdef __CUDACC__
#define VN_MF_HD __host__ __device__
#else
#define VN_MF_HD
#endif

#define VN_MASK_FILL_ZERO 0
#define VN_MASK_FILL_NOISE 1

static inline VN_MF_HD uint64_t vn_mf_mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* seed of the fill from the plan rng seed (domain-separated from the other users of rng.seed) */
static inline VN_MF_HD uint64_t vn_mf_seed_from_rng(uint64_t rng_seed) {
    return vn_mf_mix(rng_seed ^ 0x6d61736b66696c6cULL /* "maskfill" */);
}

/* fp64 fill value of bin k of SFT (det X, start t_start [GPS s]) before the one rounding to fp32;
 * inv_sqrt_n = 1/sqrt(n_fft) (the prep's IFFT scaling) */
static inline VN_MF_HD void vn_mf_value_d(uint64_t seed, int X, double t_start, int64_t k, double inv_sqrt_n,
                                          double *re, double *im) {
    uint64_t h = vn_mf_mix(seed ^ vn_mf_mix(((uint64_t)(uint32_t)X << 40) ^ (uint64_t)llround(t_start * 16.0)));
    h = vn_mf_mix(h ^ (uint64_t)k);
    const uint64_t h2 = vn_mf_mix(h);
    const double two_m53 = 1.0 / 9007199254740992.0; /* 2^-53 */
    const double u1 = ((double)(h >> 11) + 0.5) * two_m53, u2 = (double)(h2 >> 11) * two_m53;
    const double r = sqrt(-log(u1)) * inv_sqrt_n; /* |z|^2 ~ Exp(1) */
    const double a = 6.283185307179586476925286766559 * u2;
    *re = r * cos(a);
    *im = r * sin(a);
}

/* fill value (fp32) of bin k of SFT (det X, start t_start [GPS s]): vn_mf_value_d rounded once to fp32 */
static inline VN_MF_HD void vn_mf_value(uint64_t seed, int X, double t_start, int64_t k, double inv_sqrt_n, float *re,
                                        float *im) {
    double dr, di;
    vn_mf_value_d(seed, X, t_start, k, inv_sqrt_n, &dr, &di);
    *re = (float)dr;
    *im = (float)di;
}

/* Exactness guard for device evaluation (GPU prep). The device fp64 log / sin / cos (CUDA: <= 1 / 2 / 2 ulp) are not the
 * glibc functions (<= 1 ulp), so the fp64 value v can differ from the host's by up to ~7 ulp (2^-49 relative: 0.5 ulp
 * from log through sqrt, three IEEE roundings, cos/sin, on each side). Both round to the same fp32 unless v lies within
 * that distance of an fp32 rounding midpoint. Returns 1 when v is at least 2^-42 x |v| (128x the bound) away from both
 * midpoints next to (float)v, i.e. its fp32 rounding is the same on host and device; 0 = recompute on the host. */
static inline VN_MF_HD int vn_mf_round_safe(double v) {
    const float f = (float)v;
    const double fd = (double)f;
    const double m_up = 0.5 * (fd + (double)nextafterf(f, INFINITY));
    const double m_dn = 0.5 * (fd + (double)nextafterf(f, -INFINITY));
    const double tol = fabs(v) * (1.0 / 4398046511104.0); /* 2^-42 */
    return (m_up - v > tol) && (v - m_dn > tol);
}

#endif
