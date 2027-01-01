/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * bandseries.c -- the barycentring pass: SFT bins -> band series of one tile (vn_prep_bandseries).
 *
 * Per detector X and SFT alpha (split-time barycentric WLS resampling, irregular resampling,
 * optional detector merge/dechirp, and running-median noise estimation):
 *  1. read the bins around the Doppler-shifted tile-centre track (bin k_alpha at the SFT midpoint, half-width
 *     n_half = ceil(u T) + halo bins with u = W/2 + |fdot_track| T/2 + 1/(2T) + 1e-6 f), rescale them in fp64 to unit
 *     noise (prec.h R3: known floor or running median), apply line masks;
 *  2. inverse FFT (n_fft >= max(n_r, u T / fmax)) -> piece y_alpha(t) = x(t) exp(-2 pi i k_alpha (t - ts_alpha)/T) at
 *     rate fs_det = n_fft / T, extended by `PAD` samples from contiguous neighbours (heterodyne-corrected) or zeros;
 *  3. barycentric resampling onto an SSB grid at fs_mid = D fs_out (D = ceil((2 n_half + 1) / (T fs_out))) with the WLS
 *     fractional-delay filter (12 or 16 taps, table rows interpolated linearly in the fractional delay), and the
 *     phase  theta = k_alpha (t_det - ts_alpha) / T - [f_c t + fd_c t^2 / 2 + fdd_c t^3 / 6],  t = tau - refTime
 *     (heterodyne to the tile centre and de-chirp along its track in one fp64 phase; quadratic in a block of 64
 *     samples, exact per sample in blocks that touch an SFT edge);
 *  4. if the read band (2 n_half + 1 bins) is wider than fs_out = fs_over_band W: Kaiser low-pass (passband W/2,
 *     stopband fs_out - W/2, 90 dB) and decimation by D; otherwise (the usual case) the resampler writes the output
 *     rate directly (D = 1): the pieces are band-limited to the read bins, so there is no aliasing;
 *  5. weights a sqrt(w_alpha), b sqrt(w_alpha) per output sample (w = per-SFT noise weight, mean 1 over all SFTs;
 *     a, b exact at the ends of each 64-sample word and linear in between),
 *     validity bitmask; merged mode sums detectors into (x_a, x_b) with per-sample norms (sum a~^2, b~^2, a~ b~).
 *
 * Normalisation: in the tile passband the series of a detector at its reference floor is white with two-sided PSD
 * dt (an n-sample DFT has E|Z_k|^2 = n), so with A = sum a~^2 etc. the F-statistic of x_a = a~ z, x_b = b~ z has
 * E[2F] = 4. Unmerged: n_chan = 1 holds the whitened z (unit PSD dt), the weights carry a sqrt(w) and b sqrt(w).
 * Merged: n_chan = 2 holds (x_a, x_b) = sum_X (a~_X z_X, b~_X z_X), weight rows (sum a~^2, sum b~^2, sum a~ b~).
 */
#include <limits.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#ifdef VN_HAVE_FFTW
#include <fftw3.h>

#include "../core/vn_fftw_lock.h"
#include "../core/vn_fftw_wisdom.h"
#endif
#if !defined(VN_SCALAR) && defined(__AVX2__)
#include <immintrin.h>
#define VN_PREP_AVX2 1
#if defined(__GNUC__) && !defined(VN_NO_AVX512)
#define VN_PREP_AVX512 1
#define VN_PREP_T512 __attribute__((target("avx512f,avx512dq,avx512vl,avx512bw,avx2,fma")))
#else
#define VN_PREP_AVX512 0
#endif
#else
#define VN_PREP_AVX512 0
#endif

#include "prep_internal.h"
#include "mask_fill.h"
#include "vernier/phase_model.h"
#include "../gpu/gpu_internal.h"

#define PAD 40               /* extension of each piece on both sides (>= 33 for the fp64 sinc reference) */
#define BLK 64               /* resampler block (mid-rate samples) */
#define SINC_REF_H 32        /* half-width of the fp64 reference interpolator */
#define LP_ATTEN_DB 90.0
#define FMAX12 0.25          /* WLS passband edge (cycles per input sample) for 12 and 16 taps: max response error 4e-5 */
#define FMAX16 0.30
#define SUPPORT_BINS 8

/* ------------------------------------------------------------------------------------------------------------------
 * helpers
 * ---------------------------------------------------------------------------------------------------------------- */
static int64_t nice_size(int64_t x) {
    /* For L1-resident sizes (<= 4096), power-of-2 / {1,3,5,9} FFTW codelets are fastest;
     * for larger sizes (> 4096), richer 5-smooth factors avoid 64 KB power-of-2 cache-set
     * aliasing and tighten oversampling (e.g. 7680 vs 8192, 55296 vs 65536, 5898240 vs 6291456). */
    static const int r4[4] = {1, 3, 5, 9};
    static const int r8[8] = {1, 3, 5, 9, 15, 25, 27, 45};
    const int *r = x <= 4096 ? r4 : r8;
    const int nr = x <= 4096 ? 4 : 8;
    int64_t best = INT64_MAX;
    for (int i = 0; i < nr; i++) {
        int64_t n = r[i];
        while (n < x) n *= 2;
        if (n < best) best = n;
    }
    return best;
}

/* Smooth AVX2-friendly FFT length >= n_min closest to n_target = T * fs_out for Zero-FIR (aligns
 * fs_det ~= fs_out, e.g. nb=2560 for I10N, 2688 for I10, 2240 for I40K, 448 for I100, 4608 for df=2.0).
 * Requires factor 2^6 (or 2^10 for >= 262144 Bailey) and small odd factor so FFTW uses full SIMD codelets. */
static int64_t nice_zerofir_size(int64_t n_min, double n_target) {
    if (n_target < (double)n_min) return nice_size(n_min);
    const int min_a = n_target >= 262144.0 ? 10 : (n_target >= 512.0 ? 6 : 4);
    const int64_t lo_lim = (int64_t)ceil(0.98 * n_target);
    const int64_t floor_n = n_min > lo_lim ? n_min : lo_lim;
    const int64_t hi_lim = (int64_t)(n_target * 1.15) + 64;
    int64_t best = nice_size(floor_n);
    double best_err = fabs((double)best - n_target);
    for (int d = 0; d <= 1; d++) {
        int64_t p7 = d ? 7 : 1;
        for (int c = 0; c <= 2; c++) {
            int64_t p5 = p7;
            for (int i = 0; i < c; i++) p5 *= 5;
            if (p5 > hi_lim) break;
            for (int b = 0; b <= 2; b++) {
                int64_t p3 = p5;
                for (int i = 0; i < b; i++) p3 *= 3;
                if (p3 > hi_lim) break;
                int64_t n = p3 << min_a;
                while (n < floor_n) n <<= 1;
                while (n <= hi_lim) {
                    double err = fabs((double)n - n_target);
                    if (err < best_err) { best_err = err; best = n; }
                    n <<= 1;
                }
            }
        }
    }
    return best;
}

/* Binary support: frac_prod and the isolated centre track are the phase model's (vernier/phase_model.h, identical
 * expressions). track_phase stays an out-of-line static wrapper so that the compiled pass is unchanged. */
#define frac_prod vn_pm_frac_prod

__attribute__((noinline)) static double track_phase(double fc, double fd, double fdd, double t) {
    /* f_c t + fd t^2 / 2 + fdd t^3 / 6, mod 1 (cycles) */
    return vn_pm_track_cycles_iso(fc, fd, fdd, t);
}

/* Noise fill of masked SFT bins is the plan key prep.mask_fill (vn_prep_spec.mask_fill,
 * mask_fill_seed from rng.seed; src/prep/mask_fill.h). The former environment switches VERNIER_MASK_FILL /
 * VERNIER_MASK_FILL_SEED were removed: a run that still sets one is refused (vn__mask_fill_env_check), so a script
 * written for the switch cannot silently run with zero fill. */
vn_status vn__mask_fill_env_check(void) {
    const char *e = getenv("VERNIER_MASK_FILL"), *sd = getenv("VERNIER_MASK_FILL_SEED");
    if ((e && *e) || (sd && *sd)) {
        vn_x_set_error("VERNIER_MASK_FILL / VERNIER_MASK_FILL_SEED were removed: set the plan key prep.mask_fill = "
                       "\"noise\" (seeded from rng.seed) and unset the environment variables");
        return VN_EINVAL;
    }
    return VN_OK;
}

int vn__mask_fill_active(const vn_data *d, const vn_prep_spec *spec) {
    return d && spec && d->n_masks > 0 && spec->mask_fill == VN_MASK_FILL_NOISE;
}

double vn__rngmed_bias(int32_t w) {
    /* E[median of w Exp(1)] for odd w = H_w - H_{(w-1)/2} = sum_{k=1}^{w} (-1)^{k+1} / k (LAL XLALRngMedBias) */
    double s = 0.0;
    for (int32_t k = w; k >= 1; k--) s += ((k & 1) ? 1.0 : -1.0) / (double)k;
    return s;
}

void vn__running_median(const double *x, int64_t n, int32_t w, double *out, double *work) {
    if (n <= 0) return;
    if (w > n) w = (int32_t)n;
    if (w < 1) w = 1;
    int64_t lo = 0;
    for (int64_t i = 0; i < w; i++) work[i] = x[i];
    /* insertion sort of the first window */
    for (int64_t i = 1; i < w; i++) {
        double v = work[i];
        int64_t j = i - 1;
        while (j >= 0 && work[j] > v) { work[j + 1] = work[j]; j--; }
        work[j + 1] = v;
    }
    for (int64_t k = 0; k < n; k++) {
        int64_t want = k - w / 2;
        if (want < 0) want = 0;
        if (want > n - w) want = n - w;
        while (lo < want) {
            /* remove x[lo], insert x[lo + w] with a single bounded memmove */
            double rm = x[lo], ad = x[lo + w];
            if (ad != rm) {
                int64_t a = 0, b = w - 1;
                while (a < b) { int64_t m = (a + b) >> 1; if (work[m] < rm) a = m + 1; else b = m; }
                if (ad > rm) {
                    int64_t l = a + 1, r = w;
                    while (l < r) { int64_t m = (l + r) >> 1; if (work[m] < ad) l = m + 1; else r = m; }
                    int64_t dst = l - 1;
                    if (dst > a) memmove(work + a, work + a + 1, sizeof(double) * (size_t)(dst - a));
                    work[dst] = ad;
                } else {
                    int64_t l = 0, r = a;
                    while (l < r) { int64_t m = (l + r) >> 1; if (work[m] < ad) l = m + 1; else r = m; }
                    if (a > l) memmove(work + l + 1, work + l, sizeof(double) * (size_t)(a - l));
                    work[l] = ad;
                }
            }
            lo++;
        }
        out[k] = (w & 1) ? work[w / 2] : 0.5 * (work[w / 2 - 1] + work[w / 2]);
    }
}

/* ---- Unbiased running-median floor (prep.median_bias = "unbiased") --------------------------------------------
 * Legacy ("lal"): S^_k = median of the W bins centred on k (bin k included) / E[median of W Exp(1)]. In Gaussian noise
 * E[|X_k|^2 / S^_k] = 1.010 (Jensen minus self-inclusion) and the per-SFT weight w = mean(1/S^) correlates with the
 * whitened powers, so the statistic is scaled by kappa = 1.011 (n_core 1001) .. 1.026 (n_core 1) (measured).
 * "unbiased": S^_k = (lower median of the W-1 other bins of the window) * c, c = E[1/X_(q:W-1)] for Exp(1), so that
 * E[S/S^_k] = 1 exactly and |X_k|^2 is independent of S^_k; the remaining weight correlation
 * Cov(w, mean |z|^2) = (1/n^2) sum_{|d|<=min(2m,n-1)} (n-|d|) c_d (n = n_core, c_d = Cov(1/S^_j, |z_{j+d}|^2), a
 * function of W only) is removed by scaling S^ by (1 + k_res). c_d comes from a deterministic Monte Carlo (2^22 Exp(1)
 * samples, splitmix64, computed once per W and cached; statistical error of k_res <= 1e-4 at n_core >= 31). */
static void loo_rank(int32_t w, int32_t *k1, int32_t *n_o) {
    /* order statistic (1-based) k1 of the n_o = w - 1 others: lower median */
    *n_o = w - 1;
    *k1 = (w - 2) / 2 + 1;
}

double vn__os_inv_mean(int32_t k, int32_t n) {
    /* E[1/X_(k:n)], X ~ Exp(1), 2 <= k <= n: composite Simpson of f_(k:n)(x)/x on (0, xmax] in log-density form */
    if (k < 2 || k > n) return INFINITY;
    const double lc = lgamma((double)n + 1.0) - lgamma((double)k) - lgamma((double)(n - k) + 1.0);
    const double xmax = log((double)n + 1.0) + 80.0 / (double)(n - k + 1);
    const int64_t N = 400000;               /* even */
    const double h = xmax / (double)N;
    double s = 0.0;
    for (int64_t i = 1; i <= N; i++) {
        double x = h * (double)i;
        double lf = lc + (double)(k - 1) * log(-expm1(-x)) - x * (double)(n - k + 1) - log(x);
        double f = exp(lf);
        s += (i == N) ? f : ((i & 1) ? 4.0 * f : 2.0 * f);
    }
    s += (k == 2) ? exp(lc) : 0.0;          /* integrand at x = 0: exp(lc) for k = 2, 0 for k > 2 */
    return s * h / 3.0;
}

void vn__running_median_loo(const double *x, int64_t n, int32_t w, double *out, double *work) {
    /* out[k] = lower median of the window of w bins containing k (centred, clamped at the ends) WITHOUT x[k] */
    if (n <= 0) return;
    if (w > n) w = (int32_t)n;
    if (w < 3) { for (int64_t k = 0; k < n; k++) out[k] = x[k]; return; }
    int32_t k1, n_o;
    loo_rank(w, &k1, &n_o);
    const int64_t q = k1 - 1;               /* 0-based rank among the others */
    int64_t lo = 0;
    for (int64_t i = 0; i < w; i++) work[i] = x[i];
    for (int64_t i = 1; i < w; i++) {
        double v = work[i];
        int64_t j = i - 1;
        while (j >= 0 && work[j] > v) { work[j + 1] = work[j]; j--; }
        work[j + 1] = v;
    }
    for (int64_t k = 0; k < n; k++) {
        int64_t want = k - w / 2;
        if (want < 0) want = 0;
        if (want > n - w) want = n - w;
        while (lo < want) {
            double rm = x[lo], ad = x[lo + w];
            if (ad != rm) {
                int64_t a = 0, b = w - 1;
                while (a < b) { int64_t m = (a + b) >> 1; if (work[m] < rm) a = m + 1; else b = m; }
                if (ad > rm) {
                    int64_t l = a + 1, r = w;
                    while (l < r) { int64_t m = (l + r) >> 1; if (work[m] < ad) l = m + 1; else r = m; }
                    int64_t dst = l - 1;
                    if (dst > a) memmove(work + a, work + a + 1, sizeof(double) * (size_t)(dst - a));
                    work[dst] = ad;
                } else {
                    int64_t l = 0, r = a;
                    while (l < r) { int64_t m = (l + r) >> 1; if (work[m] < ad) l = m + 1; else r = m; }
                    if (a > l) memmove(work + l + 1, work + l, sizeof(double) * (size_t)(a - l));
                    work[l] = ad;
                }
            }
            lo++;
        }
        /* position of (one copy of) x[k] in the sorted window: lower bound */
        const double self = x[k];
        int64_t a = 0, b = w;
        while (a < b) { int64_t m = (a + b) >> 1; if (work[m] < self) a = m + 1; else b = m; }
        out[k] = (a <= q) ? work[q + 1] : work[q];
    }
}

/* cache of (W -> c, lag covariances c_d) for the unbiased floor */
#define RM_CACHE 8
static struct { int32_t w; double c; int32_t m2; double *cd; } rm_cache[RM_CACHE];
static int rm_cache_n = 0;
#include <pthread.h>
static pthread_mutex_t rm_cache_mu = PTHREAD_MUTEX_INITIALIZER;

static inline uint64_t rm_splitmix(uint64_t *s) {
    uint64_t z = (*s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static int rm_cache_get(int32_t w, double *c_out, int32_t *m2_out, const double **cd_out) {
    int rc = -1;
    pthread_mutex_lock(&rm_cache_mu);
    for (int i = 0; i < rm_cache_n; i++)
        if (rm_cache[i].w == w) { *c_out = rm_cache[i].c; *m2_out = rm_cache[i].m2; *cd_out = rm_cache[i].cd; rc = 0; break; }
    if (rc != 0 && rm_cache_n < RM_CACHE) {
        int32_t k1, n_o;
        loo_rank(w, &k1, &n_o);
        const double c = vn__os_inv_mean(k1, n_o);
        const int32_t m = w / 2, m2 = 2 * m;      /* c_d = 0 for |d| > 2m (disjoint windows) */
        const int64_t L = (int64_t)1 << 22, n = L + 2 * (int64_t)m;
        double *P = (double *)malloc(sizeof(double) * (size_t)n);
        double *S = (double *)malloc(sizeof(double) * (size_t)n);
        double *wk = (double *)malloc(sizeof(double) * (size_t)w);
        double *cd = (double *)calloc((size_t)(2 * m2 + 1), sizeof(double));
        if (P && S && wk && cd && isfinite(c) && c > 0) {
            uint64_t st = 0x5EA1F1C5ULL ^ (uint64_t)w;
            for (int64_t i = 0; i < n; i++) {
                double u = ((double)(rm_splitmix(&st) >> 11) + 1.0) * 0x1.0p-53;   /* (0, 1] */
                P[i] = -log(u);
            }
            vn__running_median_loo(P, n, w, S, wk);
            /* interior samples [m, m + L): y = 1/S^ - 1, z = P/S^ - 1 (S^ = med * c); stored in S (y) and P (z) */
            for (int64_t i = m; i < m + L; i++) {
                double inv = 1.0 / (S[i] * c);
                S[i] = inv - 1.0;
                P[i] = P[i] * inv - 1.0;
            }
            for (int32_t d = -m2; d <= m2; d++) {
                const int64_t j0 = m + (d < 0 ? -d : 0), j1 = m + L - (d > 0 ? d : 0);
                double acc = 0.0;
                for (int64_t j = j0; j < j1; j++) acc += S[j] * P[j + d];
                cd[d + m2] = acc / (double)(j1 - j0);
            }
            rm_cache[rm_cache_n].w = w;
            rm_cache[rm_cache_n].c = c;
            rm_cache[rm_cache_n].m2 = m2;
            rm_cache[rm_cache_n].cd = cd;
            rm_cache_n++;
            cd = NULL;
            *c_out = c; *m2_out = m2; *cd_out = rm_cache[rm_cache_n - 1].cd;
            rc = 0;
        }
        free(P); free(S); free(wk); free(cd);
    }
    pthread_mutex_unlock(&rm_cache_mu);
    return rc;
}

double vn__rm_unbiased_bias(int32_t w, int64_t n_core, double *k_res_out) {
    /* divisor of the order statistic so that e2 = med / divisor: 1 / (c (1 + k_res(n_core))) */
    double c;
    int32_t m2;
    const double *cd;
    if (w < 5 || rm_cache_get(w, &c, &m2, &cd) != 0) { if (k_res_out) *k_res_out = NAN; return NAN; }
    const double nn = (double)(n_core > 0 ? n_core : 1);
    const int64_t dmax = n_core - 1 < m2 ? n_core - 1 : m2;
    double kr = 0.0;
    for (int64_t d = -dmax; d <= dmax; d++) kr += (nn - fabs((double)d)) * cd[d + m2];
    kr /= nn * nn;
    if (k_res_out) *k_res_out = kr;
    return 1.0 / (c * (1.0 + kr));
}

/* Floor of a read window for running-median noise: fills med[] and returns the divisor (e2 = med[j] / divisor). */
double vn__rm_floor(const double *p2, int32_t nr, int32_t mwin, int32_t mode, int64_t n_core, double *med, double *work) {
    if (mode == 1) {
        const int32_t wv = mwin > nr ? nr : mwin;
        double div = vn__rm_unbiased_bias(wv, n_core, NULL);
        if (isfinite(div) && div > 0) {
            vn__running_median_loo(p2, nr, mwin, med, work);
            return div;
        }
    }
    vn__running_median(p2, nr, mwin, med, work);
    return vn__rngmed_bias(mwin);
}

/* Dot product of 16 fp32 real taps with 16 interleaved complex64 samples. */
static inline void dot16(const vn_cf32 *e, const float *k, float *outr, float *outi) {
    float sr = 0.0f, si = 0.0f;
    for (int l = 0; l < 16; l++) { sr += e[l].re * k[l]; si += e[l].im * k[l]; }
    *outr = sr;
    *outi = si;
}

#ifdef VN_HAVE_FFTW
/* Thread-safe backward FFTW3f plan cache for Pass 1 piece IFFTs (guarded by vn_x_fftw_lock, decision I6).
 * mode: 0 = out-of-place FFTW_PRESERVE_INPUT, 1 = in-place, 2 = out-of-place FFTW_DESTROY_INPUT (scratch). */
#define PREP_FFT_CACHE_MAX 128
typedef struct {
    int64_t n;
    int mode;
    fftwf_plan plan;
} prep_fft_entry;
static prep_fft_entry g_prep_fft[PREP_FFT_CACHE_MAX];
static int g_prep_fft_n = 0;
static int g_prep_fft_inited = 0;
static unsigned g_prep_fft_flags = FFTW_ESTIMATE;

static vn_status prep_fft_plan_get(int64_t n, int mode, fftwf_plan *out, int *is_cached) {
    if (!out || n < 1 || n > (int64_t)INT_MAX) return VN_EINVAL;
    int in_place = (mode == 1);
    vn_x_fftw_lock();
    if (!g_prep_fft_inited) {
        const char *m = getenv("VERNIER_FFTW_MODE");
        if (m && strcmp(m, "measure") == 0) g_prep_fft_flags = FFTW_MEASURE;
        else if (m && strcmp(m, "patient") == 0) g_prep_fft_flags = FFTW_PATIENT;
        else g_prep_fft_flags = FFTW_ESTIMATE;
        /* Process-wide wisdom file (VERNIER_FFTW_WISDOM or the per-machine default); an ESTIMATE
         * request of a problem the wisdom covers returns its PATIENT plan. */
        (void)vn_x_fftw_wisdom_init_locked();
        g_prep_fft_inited = 1;
    }
    for (int i = 0; i < g_prep_fft_n; i++) {
        if (g_prep_fft[i].n == n && g_prep_fft[i].mode == mode) {
            *out = g_prep_fft[i].plan;
            *is_cached = 1;
            vn_x_fftw_unlock();
            return VN_OK;
        }
    }
    void *pin = NULL, *pout = NULL;
    size_t bytes = sizeof(fftwf_complex) * (size_t)n;
    if (posix_memalign(&pin, VN_ALIGN, bytes) != 0 ||
        (!in_place && posix_memalign(&pout, VN_ALIGN, bytes) != 0)) {
        free(pin);
        free(pout);
        vn_x_fftw_unlock();
        return VN_ENOMEM;
    }
    unsigned pflags = g_prep_fft_flags;
    if (mode == 0) pflags |= (unsigned)FFTW_PRESERVE_INPUT;
    else if (mode == 2) pflags |= (unsigned)FFTW_DESTROY_INPUT;
    (void)vn_x_fftw_wisdom_has_locked((int)n, FFTW_BACKWARD, in_place, pflags); /* counts, VERNIER_FFTW_RECORD */
    fftwf_plan plan = fftwf_plan_dft_1d((int)n, (fftwf_complex *)pin,
                                        in_place ? (fftwf_complex *)pin : (fftwf_complex *)pout,
                                        FFTW_BACKWARD, pflags);
    free(pin);
    free(pout);
    if (!plan) {
        vn_x_fftw_unlock();
        return VN_EBACKEND;
    }
    if (g_prep_fft_n < PREP_FFT_CACHE_MAX) {
        g_prep_fft[g_prep_fft_n].n = n;
        g_prep_fft[g_prep_fft_n].mode = mode;
        g_prep_fft[g_prep_fft_n].plan = plan;
        g_prep_fft_n++;
        *is_cached = 1;
    } else {
        *is_cached = 0;
    }
    *out = plan;
    vn_x_fftw_unlock();
    return VN_OK;
}

/* Factor n in [16384, 262144) into L1-resident R * C (128 <= R, C <= 512, multiples of 16, 5-smooth) for
 * fused 4-step Bailey IFFT (EXACT). Splitting odd factors (e.g. 9 -> 3x3: 73728 = 192x384,
 * 36864 = 192x192, 46080 = 192x240) avoids slow FFTW_ESTIMATE radices and eliminates planning overhead. */
static int is_5smooth(int64_t v) {
    while ((v & 1) == 0) v >>= 1;
    while (v % 3 == 0) v /= 3;
    while (v % 5 == 0) v /= 5;
    return v == 1;
}

/* Prefer one plain FFTW plan over the 4-step shell when the loaded wisdom holds a PATIENT plan for the
 * per-SFT IFFT (n, backward, out-of-place, FFTW_PRESERVE_INPUT = prep_fft_plan_get mode 0): ~81 us against the
 * shell's ~153 us at n = 81920 on the reference core. The answer per n is cached for the
 * process, so the sizing pass and the execution pass of bandseries agree. The probe also records the plain problem
 * (VERNIER_FFTW_RECORD) so the wisdom generator learns it while the shell is still in use. */
#define PREP_PLAIN_MEMO 16
static int64_t g_plain_n[PREP_PLAIN_MEMO];
static int g_plain_v[PREP_PLAIN_MEMO];
static int g_plain_cnt = 0;

static int prep_plain_in_wisdom(int64_t n) {
    vn_x_fftw_lock();
    int v = -1;
    for (int i = 0; i < g_plain_cnt; i++)
        if (g_plain_n[i] == n) { v = g_plain_v[i]; break; }
    if (v < 0) {
        v = vn_x_fftw_wisdom_has_locked((int)n, FFTW_BACKWARD, 0, (unsigned)FFTW_PRESERVE_INPUT);
        if (g_plain_cnt < PREP_PLAIN_MEMO) {
            g_plain_n[g_plain_cnt] = n;
            g_plain_v[g_plain_cnt] = v;
            g_plain_cnt++;
        }
    }
    vn_x_fftw_unlock();
    return v;
}

static int bailey_small_factor(int64_t n, int *R_out, int *C_out) {
    if (n < 16384 || n >= 262144) return 0;
    /* VERNIER_PREP_SMALL_BAILEY: "0" never the 4-step shell, "1" always, unset: the shell unless the wisdom has
     * the plain plan. */
    static int s_en = -1;
    if (s_en < 0) {
        const char *e = getenv("VERNIER_PREP_SMALL_BAILEY");
        int v = (e && e[0] && strcmp(e, "0") == 0) ? 0 : ((e && e[0]) ? 1 : 2);
        __atomic_store_n(&s_en, v, __ATOMIC_RELAXED);
    }
    const int en = __atomic_load_n(&s_en, __ATOMIC_RELAXED);
    if (!en) return 0;
    if (en == 2 && prep_plain_in_wisdom(n)) return 0;
    int best_R = 0, best_C = 0;
    int best_score = INT_MAX;
    for (int R = 128; R <= 512; R += 16) {
        if ((n % R) != 0) continue;
        int64_t C64 = n / R;
        if (C64 < 128 || C64 > 512 || (C64 & 15) != 0) continue;
        int C = (int)C64;
        if (!is_5smooth(R) || !is_5smooth(C)) continue;
        int pen = ((R % 9 == 0) ? 10000 : 0) + ((C % 9 == 0) ? 10000 : 0) +
                  ((R % 25 == 0) ? 2000 : 0) + ((C % 25 == 0) ? 2000 : 0);
        int mx = R > C ? R : C;
        int diff = R > C ? (R - C) : (C - R);
        int score = pen + mx * 4 + diff + (R > C ? 1 : 0);
        if (score < best_score) {
            best_score = score;
            best_R = R;
            best_C = C;
        }
    }
    if (best_R == 0) return 0;
    *R_out = best_R;
    *C_out = best_C;
    return 1;
}

#define BAILEY_SMALL_TW_MAX 32
typedef struct {
    int R, C;
    fftwf_complex *tw;
} bailey_small_tw_entry;
static bailey_small_tw_entry g_bsmall_tw[BAILEY_SMALL_TW_MAX];
static int g_bsmall_tw_n = 0;

static vn_status bailey_small_twiddle_get(int R, int C, const fftwf_complex **tw_out) {
    vn_x_fftw_lock();
    for (int i = 0; i < g_bsmall_tw_n; i++) {
        if (g_bsmall_tw[i].R == R && g_bsmall_tw[i].C == C) {
            *tw_out = g_bsmall_tw[i].tw;
            vn_x_fftw_unlock();
            return VN_OK;
        }
    }
    void *mem = NULL;
    if (posix_memalign(&mem, VN_ALIGN, sizeof(fftwf_complex) * (size_t)C * (size_t)R) != 0 || !mem) {
        vn_x_fftw_unlock();
        return VN_ENOMEM;
    }
    fftwf_complex *tw = (fftwf_complex *)mem;
    const double inv_n = 2.0 * M_PI / ((double)R * (double)C);
    int c_done = 0;
#ifdef VN_PREP_AVX2
    const char *tw_env = getenv("VERNIER_PREP_TW_SIMD");   /* "0": scalar rows (tests: bit-identity of both paths) */
    const int tw_simd = !(tw_env && strcmp(tw_env, "0") == 0);
    /* Low-pass resampler: the per-row fp64 rotation recurrence is a serial latency chain (~8 cycles per entry, 0.2-0.4 ms per
     * process for 256 x 320); run 8 rows at once in two AVX2 lanes groups. Same IEEE operations per row in the same
     * order (mul, mul, sub / mul, mul, add; no FMA; cvtpd_ps = (float) rounding), same libm anchors -> bit-identical. */
    for (; tw_simd && c_done + 8 <= C; c_done += 8) {
        double dph8[8], sr8[8], si8[8], an_r[8], an_i[8];
        for (int j = 0; j < 8; j++) {
            dph8[j] = inv_n * (double)(c_done + j);
            sr8[j] = cos(dph8[j]);
            si8[j] = sin(dph8[j]);
        }
        const __m256d srA = _mm256_loadu_pd(sr8), siA = _mm256_loadu_pd(si8);
        const __m256d srB = _mm256_loadu_pd(sr8 + 4), siB = _mm256_loadu_pd(si8 + 4);
        __m256d prA = _mm256_set1_pd(1.0), piA = _mm256_set1_pd(0.0);
        __m256d prB = _mm256_set1_pd(1.0), piB = _mm256_set1_pd(0.0);
        float *row0 = (float *)(tw + (size_t)c_done * (size_t)R);
        for (int r = 0; r < R; r++) {
            if ((r & 63) == 0 && r > 0) {
                for (int j = 0; j < 8; j++) {
                    double a = dph8[j] * (double)r;
                    an_r[j] = cos(a);
                    an_i[j] = sin(a);
                }
                prA = _mm256_loadu_pd(an_r);
                piA = _mm256_loadu_pd(an_i);
                prB = _mm256_loadu_pd(an_r + 4);
                piB = _mm256_loadu_pd(an_i + 4);
            }
            _Alignas(32) float fr[8], fi[8];
            _mm_store_ps(fr, _mm256_cvtpd_ps(prA));
            _mm_store_ps(fr + 4, _mm256_cvtpd_ps(prB));
            _mm_store_ps(fi, _mm256_cvtpd_ps(piA));
            _mm_store_ps(fi + 4, _mm256_cvtpd_ps(piB));
            for (int j = 0; j < 8; j++) {
                float *e = row0 + 2 * ((size_t)j * (size_t)R + (size_t)r);
                e[0] = fr[j];
                e[1] = fi[j];
            }
            __m256d nprA = _mm256_sub_pd(_mm256_mul_pd(prA, srA), _mm256_mul_pd(piA, siA));
            piA = _mm256_add_pd(_mm256_mul_pd(prA, siA), _mm256_mul_pd(piA, srA));
            prA = nprA;
            __m256d nprB = _mm256_sub_pd(_mm256_mul_pd(prB, srB), _mm256_mul_pd(piB, siB));
            piB = _mm256_add_pd(_mm256_mul_pd(prB, siB), _mm256_mul_pd(piB, srB));
            prB = nprB;
        }
    }
#endif
    for (int c = c_done; c < C; c++) {
        fftwf_complex *row = tw + (size_t)c * (size_t)R;
        const double dph = inv_n * (double)c;
        const double sr = cos(dph), si = sin(dph);
        double pr = 1.0, pi = 0.0;
        for (int r = 0; r < R; r++) {
            if ((r & 63) == 0 && r > 0) {
                double a = dph * (double)r;
                pr = cos(a);
                pi = sin(a);
            }
            row[r][0] = (float)pr;
            row[r][1] = (float)pi;
            double npr = pr * sr - pi * si;
            pi = pr * si + pi * sr;
            pr = npr;
        }
    }
    if (g_bsmall_tw_n < BAILEY_SMALL_TW_MAX) {
        g_bsmall_tw[g_bsmall_tw_n].R = R;
        g_bsmall_tw[g_bsmall_tw_n].C = C;
        g_bsmall_tw[g_bsmall_tw_n].tw = tw;
        g_bsmall_tw_n++;
        *tw_out = tw;
        vn_x_fftw_unlock();
        return VN_OK;
    }
    /* cache full: cannot leak; caller should not happen for <=32 nice sizes */
    free(tw);
    vn_x_fftw_unlock();
    return VN_ENOMEM;
}

/* Factor n >= 262144 into N1 * N2 with N1 a power of 2 in [512, 4096] near sqrt(n) for L1/L2-resident
 * 4-step strip-fused Bailey cache-blocked IFFT (2x-3x faster than 1D FFTW_ESTIMATE beyond L2 cache). */
static int bailey_factor(int64_t n, int *N1_out, int *N2_out) {
    if (n < 262144 || n > (int64_t)INT_MAX) return 0;
    int m = 0;
    int64_t t = n;
    while ((t & 1) == 0) { t >>= 1; m++; }
    if (m < 9) return 0;
    int64_t target = (int64_t)sqrt((double)n);
    int N1 = 512;
    int max_n1 = n > 16777216 ? 4096 : 2048;
    while (N1 * 2 <= max_n1 && (1LL << m) >= (int64_t)N1 * 2 && llabs((int64_t)N1 * 2 - target) < llabs((int64_t)N1 - target))
        N1 *= 2;
    int64_t N2 = n / (int64_t)N1;
    if ((int64_t)N1 * N2 != n || N2 < 256 || N2 > 16384) return 0;
    *N1_out = N1;
    *N2_out = (int)N2;
    return 1;
}

#ifdef VN_PREP_AVX2
static inline void transpose4x4_cf32_avx2(const double *src, size_t ss, double *dst, size_t ds) {
    __m256d r0 = _mm256_loadu_pd(src + 0 * ss);
    __m256d r1 = _mm256_loadu_pd(src + 1 * ss);
    __m256d r2 = _mm256_loadu_pd(src + 2 * ss);
    __m256d r3 = _mm256_loadu_pd(src + 3 * ss);
    __m256d t0 = _mm256_unpacklo_pd(r0, r1);
    __m256d t1 = _mm256_unpackhi_pd(r0, r1);
    __m256d t2 = _mm256_unpacklo_pd(r2, r3);
    __m256d t3 = _mm256_unpackhi_pd(r2, r3);
    _mm256_storeu_pd(dst + 0 * ds, _mm256_permute2f128_pd(t0, t2, 0x20));
    _mm256_storeu_pd(dst + 1 * ds, _mm256_permute2f128_pd(t1, t3, 0x20));
    _mm256_storeu_pd(dst + 2 * ds, _mm256_permute2f128_pd(t0, t2, 0x31));
    _mm256_storeu_pd(dst + 3 * ds, _mm256_permute2f128_pd(t1, t3, 0x31));
}

/* Fused fp64 ingress rescaling (R3 denormal-safe) + 4x4 cf32 transpose: avoids writing intermediate `in` buffer. */
static inline __m256d load_scale4_cf32_fp64(const float *p, __m256d vsc) {
    __m128 lo = _mm256_cvtpd_ps(_mm256_mul_pd(_mm256_cvtps_pd(_mm_loadu_ps(p)), vsc));
    __m128 hi = _mm256_cvtpd_ps(_mm256_mul_pd(_mm256_cvtps_pd(_mm_loadu_ps(p + 4)), vsc));
    return _mm256_castps_pd(_mm256_insertf128_ps(_mm256_castps128_ps256(lo), hi, 1));
}

static inline void transpose4x4_scale_cf32_avx2(const float *src_f, size_t ss_cf32, double *dst, size_t ds,
                                                __m256d vsc) {
    const size_t ss_f = 2 * ss_cf32;
    __m256d r0 = load_scale4_cf32_fp64(src_f + 0 * ss_f, vsc);
    __m256d r1 = load_scale4_cf32_fp64(src_f + 1 * ss_f, vsc);
    __m256d r2 = load_scale4_cf32_fp64(src_f + 2 * ss_f, vsc);
    __m256d r3 = load_scale4_cf32_fp64(src_f + 3 * ss_f, vsc);
    __m256d t0 = _mm256_unpacklo_pd(r0, r1);
    __m256d t1 = _mm256_unpackhi_pd(r0, r1);
    __m256d t2 = _mm256_unpacklo_pd(r2, r3);
    __m256d t3 = _mm256_unpackhi_pd(r2, r3);
    _mm256_storeu_pd(dst + 0 * ds, _mm256_permute2f128_pd(t0, t2, 0x20));
    _mm256_storeu_pd(dst + 1 * ds, _mm256_permute2f128_pd(t1, t3, 0x20));
    _mm256_storeu_pd(dst + 2 * ds, _mm256_permute2f128_pd(t0, t2, 0x31));
    _mm256_storeu_pd(dst + 3 * ds, _mm256_permute2f128_pd(t1, t3, 0x31));
}

/* 16x4 cf32 transpose writing 128 bytes (2 full 64-byte cache lines) back-to-back per column directly into
 * interleaved complex64 piece buffer (only 4 output streams, zero deinterleave shuffles, NT streaming when aligned). */
static inline void transpose_16x4_cf32_avx2(const double *src, size_t ss, double *dst, size_t ds, int nt) {
    __m256d out[4][4];
    for (int q = 0; q < 4; q++) {
        const double *s = src + (size_t)(q * 4) * ss;
        __m256d r0 = _mm256_loadu_pd(s + 0 * ss), r1 = _mm256_loadu_pd(s + 1 * ss);
        __m256d r2 = _mm256_loadu_pd(s + 2 * ss), r3 = _mm256_loadu_pd(s + 3 * ss);
        __m256d t0 = _mm256_unpacklo_pd(r0, r1), t1 = _mm256_unpackhi_pd(r0, r1);
        __m256d t2 = _mm256_unpacklo_pd(r2, r3), t3 = _mm256_unpackhi_pd(r2, r3);
        out[0][q] = _mm256_permute2f128_pd(t0, t2, 0x20);
        out[1][q] = _mm256_permute2f128_pd(t1, t3, 0x20);
        out[2][q] = _mm256_permute2f128_pd(t0, t2, 0x31);
        out[3][q] = _mm256_permute2f128_pd(t1, t3, 0x31);
    }
    if (nt) {
        for (int c = 0; c < 4; c++) {
            double *d = dst + (size_t)c * ds;
            _mm256_stream_pd(d + 0,  out[c][0]);
            _mm256_stream_pd(d + 4,  out[c][1]);
            _mm256_stream_pd(d + 8,  out[c][2]);
            _mm256_stream_pd(d + 12, out[c][3]);
        }
    } else {
        for (int c = 0; c < 4; c++) {
            double *d = dst + (size_t)c * ds;
            _mm256_storeu_pd(d + 0,  out[c][0]);
            _mm256_storeu_pd(d + 4,  out[c][1]);
            _mm256_storeu_pd(d + 8,  out[c][2]);
            _mm256_storeu_pd(d + 12, out[c][3]);
        }
    }
}
#endif

/* Fused fp64 scale + tiled 16x16 transpose of src[0..nrows-1, 0..C-1] -> dst[0..C-1, dst_col0..dst_col0+nrows-1]. */
static void transpose_scale_cf32_rows(const vn_cf32 *src, void *dst_v, size_t ds,
                                      int nrows, int dst_col0, int C, double sc, int use_omp) {
    if (nrows <= 0) return;
    const float *sf = (const float *)src;
#ifdef VN_PREP_AVX2
    double *dst = (double *)dst_v;
#endif
    const int n_tiles = (nrows + 15) / 16;
#pragma omp parallel for schedule(static) if (use_omp)
    for (int ti = 0; ti < n_tiles; ti++) {
        vn_prec_thread_init();
        int r0 = ti * 16;
        int r1 = r0 + 16 < nrows ? r0 + 16 : nrows;
#ifdef VN_PREP_AVX2
        const __m256d vsc = _mm256_set1_pd(sc);
#endif
        for (int c0 = 0; c0 < C; c0 += 16) {
            int c1 = c0 + 16 < C ? c0 + 16 : C;
#ifdef VN_PREP_AVX2
            if (r1 - r0 == 16 && c1 - c0 == 16) {
                for (int r = r0; r < r1; r += 4)
                    for (int c = c0; c < c1; c += 4)
                        transpose4x4_scale_cf32_avx2(sf + 2 * ((size_t)r * (size_t)C + (size_t)c), (size_t)C,
                                                     dst + (size_t)c * ds + (size_t)(dst_col0 + r), ds, vsc);
                continue;
            }
#endif
            float *df = (float *)dst_v;
            for (int r = r0; r < r1; r++)
                for (int c = c0; c < c1; c++) {
                    size_t si = 2 * ((size_t)r * (size_t)C + (size_t)c);
                    size_t di = 2 * ((size_t)c * ds + (size_t)(dst_col0 + r));
                    df[di] = (float)((double)sf[si] * sc);
                    df[di + 1] = (float)((double)sf[si + 1] * sc);
                }
        }
    }
}

/* Tiled 16x16 transpose of rows [row_lo, row_hi) of src (stride ss cf32) -> dst[:, row_lo..row_hi) (stride ds cf32). */
static void transpose_cf32_rows(const void *src_v, size_t ss, void *dst_v, size_t ds,
                                int row_lo, int row_hi, int C, int use_omp) {
    const double *src = (const double *)src_v;
    double *dst = (double *)dst_v;
    const int n_tiles = (row_hi - row_lo + 15) / 16;
#pragma omp parallel for schedule(static) if (use_omp)
    for (int ti = 0; ti < n_tiles; ti++) {
        int r0 = row_lo + ti * 16;
        int r1 = r0 + 16 < row_hi ? r0 + 16 : row_hi;
        for (int c0 = 0; c0 < C; c0 += 16) {
            int c1 = c0 + 16 < C ? c0 + 16 : C;
#ifdef VN_PREP_AVX2
            if (r1 - r0 == 16 && c1 - c0 == 16) {
                for (int r = r0; r < r1; r += 4)
                    for (int c = c0; c < c1; c += 4)
                        transpose4x4_cf32_avx2(src + (size_t)r * ss + c, ss, dst + (size_t)c * ds + r, ds);
                continue;
            }
#endif
            for (int r = r0; r < r1; r++)
                for (int c = c0; c < c1; c++)
                    dst[(size_t)c * ds + r] = src[(size_t)r * ss + c];
        }
    }
}

/* Tiled transpose of a single strip of rows [0, nrows) directly into interleaved cf32 dst[:, r0..r0+nrows). */
static inline void transpose_cf32_strip(const void *strip_v, size_t ss, vn_cf32 *dst_cf,
                                        int r0, int nrows, int R_total, int C, int use_nt) {
    const double *src = (const double *)strip_v;
    double *dst = (double *)dst_cf;
#ifdef VN_PREP_AVX2
    const int nt = use_nt && (((uintptr_t)dst & 31u) == 0) && ((R_total & 3) == 0) && ((r0 & 3) == 0);
    if (nrows == 16) {
        int c = 0;
        for (; c + 4 <= C; c += 4)
            transpose_16x4_cf32_avx2(src + c, ss, dst + (size_t)c * (size_t)R_total + (size_t)r0, (size_t)R_total, nt);
        for (int r = 0; r < 16; r++)
            for (int cc = c; cc < C; cc++)
                dst[(size_t)cc * (size_t)R_total + (size_t)(r0 + r)] = src[(size_t)r * ss + (size_t)cc];
        return;
    }
#else
    (void)use_nt;
#endif
    for (int c0 = 0; c0 < C; c0 += 16) {
        int c1 = c0 + 16 < C ? c0 + 16 : C;
        for (int r = 0; r < nrows; r++)
            for (int c = c0; c < c1; c++)
                dst[(size_t)c * (size_t)R_total + (size_t)(r0 + r)] = src[(size_t)r * ss + (size_t)c];
    }
}

/* Apply Bailey twiddle exp(+i * t1 * dph) for t1 = 0..N1-1 (src may alias dst; both 32B-aligned).
 * Uses ONLY ONE (cos, sin) pair per row (squaring dph -> 2 -> 4 -> 64 in fp64) and fp64 64-sample block
 * re-anchoring (error < 3e-7, eliminates 128x libm trig calls vs per-block cos/sin). */
static inline void apply_bailey_twiddle(const fftwf_complex *src, fftwf_complex *dst, int N1, double dph) {
    const float *sp = (const float *)src;
    float *dp = (float *)dst;
    const double d1r = cos(dph), d1i = sin(dph);
    int t1 = 0;
#ifdef VN_PREP_AVX2
    const double d2r = d1r * d1r - d1i * d1i, d2i = 2.0 * d1r * d1i;
    const double d3r = d2r * d1r - d2i * d1i, d3i = d2r * d1i + d2i * d1r;
    const double d4r = d2r * d2r - d2i * d2i, d4i = 2.0 * d2r * d2i;
    const double d8r = d4r * d4r - d4i * d4i, d8i = 2.0 * d4r * d4i;
    const double d16r = d8r * d8r - d8i * d8i, d16i = 2.0 * d8r * d8i;
    const double d32r = d16r * d16r - d16i * d16i, d32i = 2.0 * d16r * d16i;
    const double d64r = d32r * d32r - d32i * d32i, d64i = 2.0 * d32r * d32i;
    const __m256 vsr = _mm256_set1_ps((float)d4r);
    const __m256 vsi = _mm256_set1_ps((float)d4i);
    double br = 1.0, bi = 0.0;
    for (; t1 + 4 <= N1; t1 += 64) {
        int tend = t1 + 64 <= N1 ? t1 + 64 : (N1 & ~3);
        const double q0r = br, q0i = bi;
        const double q1r = q0r * d1r - q0i * d1i, q1i = q0r * d1i + q0i * d1r;
        const double q2r = q0r * d2r - q0i * d2i, q2i = q0r * d2i + q0i * d2r;
        const double q3r = q0r * d3r - q0i * d3i, q3i = q0r * d3i + q0i * d3r;
        __m256 vwr = _mm256_set_ps((float)q3r, (float)q3r, (float)q2r, (float)q2r,
                                   (float)q1r, (float)q1r, (float)q0r, (float)q0r);
        __m256 vwi = _mm256_set_ps((float)q3i, (float)q3i, (float)q2i, (float)q2i,
                                   (float)q1i, (float)q1i, (float)q0i, (float)q0i);
        for (int i = t1; i < tend; i += 4) {
            __m256 z = _mm256_load_ps(sp + 2 * i);
            __m256 zs = _mm256_permute_ps(z, 0xB1);
            /* fmaddsub: even lanes z_re*wr - z_im*wi, odd lanes z_im*wr + z_re*wi */
            _mm256_store_ps(dp + 2 * i, _mm256_fmaddsub_ps(z, vwr, _mm256_mul_ps(zs, vwi)));
            if (i + 4 < tend) {
                __m256 nwr = _mm256_fmsub_ps(vwr, vsr, _mm256_mul_ps(vwi, vsi));
                vwi = _mm256_fmadd_ps(vwr, vsi, _mm256_mul_ps(vwi, vsr));
                vwr = nwr;
            }
        }
        double nbr = br * d64r - bi * d64i;
        bi = br * d64i + bi * d64r;
        br = nbr;
    }
    t1 = N1 & ~3;
#endif
    if (t1 < N1) {
        double pr = cos((double)t1 * dph), pi = sin((double)t1 * dph);
        for (; t1 < N1; t1++) {
            float xr = sp[2 * t1], xi = sp[2 * t1 + 1];
            float fr = (float)pr, fi = (float)pi;
            dp[2 * t1] = xr * fr - xi * fi;
            dp[2 * t1 + 1] = xr * fi + xi * fr;
            double npr = pr * d1r - pi * d1i;
            pi = pr * d1i + pi * d1r;
            pr = npr;
        }
    }
}

/* 4-step cache-blocked Bailey IFFT v3 on N1 * N2 = n (100% EXACT):
 * - Step 1: when X_pos != NULL (known noise, no mask), fuses fp64 ingress scaling directly into tr1 (`X -> buf`,
 *   skipping middle zero rows!). Otherwise transposes populated rows of `wrk` into `buf`.
 * - Step 2+3 (strip-fused): 16-row L1/L2-resident strip `buf -> p1_oop -> strip1 -> in-place AVX2 fmaddsub twiddle
 *   -> 16x4 transpose (NT when n >= 2M) directly into `wrk` (eliminates buf writeback, buf re-read, and wrk RFO!).
 * - Step 4+5 (strip-fused): 16-row out-of-place p2 (`wrk -> L2 strip in buf`) + 16x4 cf32 transpose (NT when n >= 1M)
 *   directly into interleaved `e_dst` (4 output streams, zero deinterleave shuffles). */
static inline void scale_cf32_fp64(const vn_cf32 *src, fftwf_complex *dst, int64_t n, double sc);

static void bailey_ifft_cf32(fftwf_complex *wrk, fftwf_complex *buf, const vn_cf32 *X_pos, const vn_cf32 *X_neg,
                             double sc_tot, int64_t n_pos, int64_t n_neg, vn_cf32 *e_dst,
                             fftwf_plan p1_oop, fftwf_plan p2_oop, int N1, int N2, size_t s1, size_t s2,
                             int r_pos, int r_neg, int use_omp, int nthr_avail) {
    const int64_t n = (int64_t)N1 * (int64_t)N2;
    const int has_gap = (r_pos + 1 < r_neg);
    if (X_pos != NULL) {
        if (has_gap) {
            /* Interior positive rows [0..r_pos-1]: fused scale+transpose directly from X_pos */
            transpose_scale_cf32_rows(X_pos, buf, s1, r_pos, 0, N2, sc_tot, use_omp);
            /* Boundary row r_pos: scale tail + zero pad in wrk[r_pos*N2..], then transpose 1 row */
            int64_t pos_off = (int64_t)r_pos * (int64_t)N2;
            int64_t pos_rem = n_pos - pos_off;
            fftwf_complex *rp_buf = wrk + (size_t)pos_off;
            scale_cf32_fp64(X_pos + pos_off, rp_buf, pos_rem, sc_tot);
            if (pos_rem < N2) memset(rp_buf + pos_rem, 0, sizeof(fftwf_complex) * (size_t)(N2 - pos_rem));
            transpose_cf32_rows(wrk, (size_t)N2, buf, s1, r_pos, r_pos + 1, N2, 0);
            if (r_neg < N1) {
                /* Boundary row r_neg: zero head + scale tail in wrk[r_neg*N2..], then transpose 1 row */
                int64_t neg_k0 = n - n_neg;
                int64_t neg_row_start = (int64_t)r_neg * (int64_t)N2;
                int64_t zlead = neg_k0 - neg_row_start;
                int64_t ntail = (int64_t)N2 - zlead;
                fftwf_complex *rn_buf = wrk + (size_t)neg_row_start;
                if (zlead > 0) memset(rn_buf, 0, sizeof(fftwf_complex) * (size_t)zlead);
                scale_cf32_fp64(X_neg, rn_buf + zlead, ntail, sc_tot);
                transpose_cf32_rows(wrk, (size_t)N2, buf, s1, r_neg, r_neg + 1, N2, 0);
                /* Interior negative rows [r_neg+1..N1-1]: fused scale+transpose directly from X_neg */
                int rem_neg_rows = N1 - (r_neg + 1);
                if (rem_neg_rows > 0)
                    transpose_scale_cf32_rows(X_neg + ntail, buf, s1, rem_neg_rows, r_neg + 1, N2, sc_tot, use_omp);
            }
        } else {
            if (n - n_pos - n_neg > 0) memset(wrk + n_pos, 0, sizeof(fftwf_complex) * (size_t)(n - n_pos - n_neg));
            scale_cf32_fp64(X_pos, wrk, n_pos, sc_tot);
            if (n_neg > 0) scale_cf32_fp64(X_neg, wrk + (size_t)(n - n_neg), n_neg, sc_tot);
            transpose_cf32_rows(wrk, (size_t)N2, buf, s1, 0, N1, N2, use_omp);
        }
    } else if (has_gap) {
        transpose_cf32_rows(wrk, (size_t)N2, buf, s1, 0, r_pos + 1, N2, use_omp);
        transpose_cf32_rows(wrk, (size_t)N2, buf, s1, r_neg, N1, N2, use_omp);
    } else {
        transpose_cf32_rows(wrk, (size_t)N2, buf, s1, 0, N1, N2, use_omp);
    }

    const double inv_n = 2.0 * M_PI / (double)n;
    const size_t s1_strip = VN_ROUND_UP((size_t)N1, 8) + 8;
    const int can_fuse_23 = (s1_strip <= 2064);
    const int use_nt_wrk = (n >= 2097152);
    if (can_fuse_23) {
        const int n_strips2 = (N2 + 15) / 16;
#pragma omp parallel if (use_omp)
        {
            vn_prec_thread_init();
            _Alignas(64) fftwf_complex strip1[16 * 2064];
#pragma omp for schedule(static)
            for (int ti = 0; ti < n_strips2; ti++) {
                int c0 = ti * 16;
                int nrows = c0 + 16 < N2 ? 16 : (N2 - c0);
                for (int r = 0; r < nrows; r++) {
                    int k2 = c0 + r;
                    fftwf_complex *row = buf + (size_t)k2 * s1;
                    fftwf_complex *st_row = strip1 + (size_t)r * s1_strip;
                    if (has_gap)
                        memset(row + (size_t)(r_pos + 1), 0, sizeof(fftwf_complex) * (size_t)(r_neg - (r_pos + 1)));
                    fftwf_execute_dft(p1_oop, row, st_row);
                    if (k2 > 0) apply_bailey_twiddle(st_row, st_row, N1, inv_n * (double)k2);
                }
                transpose_cf32_strip(strip1, s1_strip, (vn_cf32 *)wrk, c0, nrows, (int)s2, N1, use_nt_wrk);
            }
#ifdef VN_PREP_AVX2
            if (use_nt_wrk) _mm_sfence();
#endif
        }
    } else {
#pragma omp parallel if (use_omp)
        {
            vn_prec_thread_init();
            _Alignas(64) fftwf_complex tmp1[4096];
#pragma omp for schedule(static)
            for (int k2 = 0; k2 < N2; k2++) {
                fftwf_complex *row = buf + (size_t)k2 * s1;
                if (has_gap)
                    memset(row + (size_t)(r_pos + 1), 0, sizeof(fftwf_complex) * (size_t)(r_neg - (r_pos + 1)));
                fftwf_execute_dft(p1_oop, row, tmp1);
                if (k2 == 0) memcpy(row, tmp1, sizeof(fftwf_complex) * (size_t)N1);
                else apply_bailey_twiddle(tmp1, row, N1, inv_n * (double)k2);
            }
        }
        transpose_cf32_rows(buf, s1, wrk, s2, 0, N2, N1, use_omp);
    }

    /* Step 4+5: 16-row strip-fused out-of-place p2 + AVX2 16x4 full-line NT transpose+deinterleave reusing `buf`. */
    const int n_strips = (N1 + 15) / 16;
    const int strip_thr = use_omp ? nthr_avail : 1;
    const size_t strip_cx = 16u * s2;
    const int can_strip_in_buf = ((size_t)strip_thr * strip_cx <= (size_t)N2 * s1);
    const int use_nt = (n >= 1048576);
    if (can_strip_in_buf) {
#pragma omp parallel if (use_omp)
        {
            vn_prec_thread_init();
            int th = 0;
#ifdef _OPENMP
            th = use_omp ? omp_get_thread_num() : 0;
#endif
            fftwf_complex *strip = buf + (size_t)th * strip_cx;
#pragma omp for schedule(static)
            for (int ti = 0; ti < n_strips; ti++) {
                int r0 = ti * 16;
                int nrows = r0 + 16 < N1 ? 16 : (N1 - r0);
                for (int r = 0; r < nrows; r++)
                    fftwf_execute_dft(p2_oop, wrk + (size_t)(r0 + r) * s2, strip + (size_t)r * s2);
                transpose_cf32_strip(strip, s2, e_dst, r0, nrows, N1, N2, use_nt);
            }
#ifdef VN_PREP_AVX2
            if (use_nt) _mm_sfence();
#endif
        }
    } else {
        for (int ti = 0; ti < n_strips; ti++) {
            int r0 = ti * 16;
            int nrows = r0 + 16 < N1 ? 16 : (N1 - r0);
            for (int r = 0; r < nrows; r++)
                fftwf_execute_dft(p2_oop, wrk + (size_t)(r0 + r) * s2, buf + (size_t)r * s2);
            transpose_cf32_strip(buf, s2, e_dst, r0, nrows, N1, N2, use_nt);
        }
#ifdef VN_PREP_AVX2
        if (use_nt) _mm_sfence();
#endif
    }
}

/* Ingress fp64 rescaling (prec.h R3: denormal-safe) for contiguous complex64 bins. */
static inline void scale_cf32_fp64(const vn_cf32 *src, fftwf_complex *dst, int64_t n, double sc) {
    const float *s = (const float *)src;
    float *d = (float *)dst;
    const int64_t nf = 2 * n;
    int64_t i = 0;
#ifdef VN_PREP_AVX2
    const __m256d vsc = _mm256_set1_pd(sc);
    for (; i + 8 <= nf; i += 8) {
        __m256d d0 = _mm256_mul_pd(_mm256_cvtps_pd(_mm_loadu_ps(s + i)), vsc);
        __m256d d1 = _mm256_mul_pd(_mm256_cvtps_pd(_mm_loadu_ps(s + i + 4)), vsc);
        _mm_storeu_ps(d + i, _mm256_cvtpd_ps(d0));
        _mm_storeu_ps(d + i + 4, _mm256_cvtpd_ps(d1));
    }
    for (; i + 4 <= nf; i += 4) {
        __m256d d4 = _mm256_mul_pd(_mm256_cvtps_pd(_mm_loadu_ps(s + i)), vsc);
        _mm_storeu_ps(d + i, _mm256_cvtpd_ps(d4));
    }
#endif
    for (; i < nf; i++) d[i] = (float)((double)s[i] * sc);
}

/* L1-tiled fused 4-step Bailey IFFT for medium sizes n = R * C in [16384, 262144) (R, C <= 512, multiples of 16).
 * When X_pos != NULL (known noise, no mask, disjoint boundary rows r_pos < r_neg), scales directly from X_pos/X_neg
 * into L1 strips and skips the middle zero band with zero write/read of an intermediate `in` array.
 * Otherwise reads from `in_fb` (already scaled/masked). 100% EXACT (fp32 rounding ~1.5e-7). */
static void bailey_small_ifft_cf32(const vn_cf32 *X_pos, const vn_cf32 *X_neg, double sc, int64_t n_pos, int64_t n_neg,
                                   const fftwf_complex *in_fb, vn_cf32 *e_dst, fftwf_complex *work,
                                   const fftwf_complex *tw, fftwf_plan pR, fftwf_plan pC, int R, int C, size_t C_pad) {
    const int n = R * C;
    const int r_pos = (int)((n_pos - 1) / (int64_t)C);
    const int r_neg = n_neg > 0 ? (int)(((int64_t)n - n_neg) / (int64_t)C) : R;
    const int R_pad = ((R + 7) & ~7) + 8;
    _Alignas(64) fftwf_complex sA[16 * 520];
    _Alignas(64) fftwf_complex sB[16 * 520];
    _Alignas(64) fftwf_complex row_pos[520];
    _Alignas(64) fftwf_complex row_neg[520];
    const int direct = (X_pos != NULL && r_pos < r_neg);
    const float *Xp = (const float *)X_pos;
    const float *Xn_int = NULL;
    if (direct) {
        const int pos_rem = (int)(n_pos - (int64_t)r_pos * (int64_t)C);
        scale_cf32_fp64(X_pos + (size_t)r_pos * (size_t)C, row_pos, pos_rem, sc);
        if (pos_rem < C) memset(row_pos + pos_rem, 0, sizeof(fftwf_complex) * (size_t)(C - pos_rem));
        if (r_neg < R) {
            const int neg_zlead = (int)(((int64_t)n - n_neg) - (int64_t)r_neg * (int64_t)C);
            if (neg_zlead > 0) memset(row_neg, 0, sizeof(fftwf_complex) * (size_t)neg_zlead);
            scale_cf32_fp64(X_neg, row_neg + neg_zlead, C - neg_zlead, sc);
            Xn_int = (const float *)(X_neg + (size_t)(C - neg_zlead));
        }
    }
#ifdef VN_PREP_AVX2
    const __m256d vsc = _mm256_set1_pd(sc);
#endif
    for (int c0 = 0; c0 < C; c0 += 16) {
        if (direct) {
            int r = 0;
#ifdef VN_PREP_AVX2
            const int rp4 = r_pos & ~3;
            for (; r < rp4; r += 4)
                for (int cc = 0; cc < 16; cc += 4)
                    transpose4x4_scale_cf32_avx2(Xp + 2 * ((size_t)r * (size_t)C + (size_t)(c0 + cc)), (size_t)C,
                                                 (double *)(sA + (size_t)cc * (size_t)R_pad + (size_t)r),
                                                 (size_t)R_pad, vsc);
#endif
            for (; r < r_pos; r++)
                for (int cc = 0; cc < 16; cc++) {
                    size_t si = 2 * ((size_t)r * (size_t)C + (size_t)(c0 + cc));
                    sA[(size_t)cc * (size_t)R_pad + (size_t)r][0] = (float)((double)Xp[si] * sc);
                    sA[(size_t)cc * (size_t)R_pad + (size_t)r][1] = (float)((double)Xp[si + 1] * sc);
                }
            for (int cc = 0; cc < 16; cc++) {
                sA[(size_t)cc * (size_t)R_pad + (size_t)r_pos][0] = row_pos[c0 + cc][0];
                sA[(size_t)cc * (size_t)R_pad + (size_t)r_pos][1] = row_pos[c0 + cc][1];
            }
            if (r_pos + 1 < r_neg) {
                const size_t zlen = sizeof(fftwf_complex) * (size_t)(r_neg - r_pos - 1);
                for (int cc = 0; cc < 16; cc++)
                    memset(sA + (size_t)cc * (size_t)R_pad + (size_t)(r_pos + 1), 0, zlen);
            }
            if (r_neg < R) {
                for (int cc = 0; cc < 16; cc++) {
                    sA[(size_t)cc * (size_t)R_pad + (size_t)r_neg][0] = row_neg[c0 + cc][0];
                    sA[(size_t)cc * (size_t)R_pad + (size_t)r_neg][1] = row_neg[c0 + cc][1];
                }
                int rn = r_neg + 1;
#ifdef VN_PREP_AVX2
                while (rn < R && (rn & 3)) {
                    int ir = rn - (r_neg + 1);
                    for (int cc = 0; cc < 16; cc++) {
                        size_t si = 2 * ((size_t)ir * (size_t)C + (size_t)(c0 + cc));
                        sA[(size_t)cc * (size_t)R_pad + (size_t)rn][0] = (float)((double)Xn_int[si] * sc);
                        sA[(size_t)cc * (size_t)R_pad + (size_t)rn][1] = (float)((double)Xn_int[si + 1] * sc);
                    }
                    rn++;
                }
                for (; rn + 4 <= R; rn += 4) {
                    int ir = rn - (r_neg + 1);
                    for (int cc = 0; cc < 16; cc += 4)
                        transpose4x4_scale_cf32_avx2(Xn_int + 2 * ((size_t)ir * (size_t)C + (size_t)(c0 + cc)),
                                                     (size_t)C,
                                                     (double *)(sA + (size_t)cc * (size_t)R_pad + (size_t)rn),
                                                     (size_t)R_pad, vsc);
                }
#endif
                for (; rn < R; rn++) {
                    int ir = rn - (r_neg + 1);
                    for (int cc = 0; cc < 16; cc++) {
                        size_t si = 2 * ((size_t)ir * (size_t)C + (size_t)(c0 + cc));
                        sA[(size_t)cc * (size_t)R_pad + (size_t)rn][0] = (float)((double)Xn_int[si] * sc);
                        sA[(size_t)cc * (size_t)R_pad + (size_t)rn][1] = (float)((double)Xn_int[si + 1] * sc);
                    }
                }
            }
        } else {
            const double *ins = (const double *)in_fb;
#ifdef VN_PREP_AVX2
            for (int r0 = 0; r0 < R; r0 += 4)
                for (int cc = 0; cc < 16; cc += 4)
                    transpose4x4_cf32_avx2(ins + (size_t)r0 * (size_t)C + (size_t)(c0 + cc), (size_t)C,
                                           (double *)(sA + (size_t)cc * (size_t)R_pad + (size_t)r0), (size_t)R_pad);
#else
            for (int r0 = 0; r0 < R; r0++)
                for (int cc = 0; cc < 16; cc++)
                    ((double *)sA)[(size_t)cc * (size_t)R_pad + (size_t)r0] =
                        ins[(size_t)r0 * (size_t)C + (size_t)(c0 + cc)];
#endif
        }
        for (int cc = 0; cc < 16; cc++) {
            const int col = c0 + cc;
            fftwf_execute_dft(pR, sA + (size_t)cc * (size_t)R_pad, sB + (size_t)cc * (size_t)R_pad);
            if (col > 0) {
                float *dp = (float *)(sB + (size_t)cc * (size_t)R_pad);
                const float *tp = (const float *)(tw + (size_t)col * (size_t)R);
                int r = 0;
#ifdef VN_PREP_AVX2
                for (; r + 4 <= R; r += 4) {
                    __m256 z = _mm256_loadu_ps(dp + 2 * r);
                    __m256 w = _mm256_loadu_ps(tp + 2 * r);
                    __m256 wr = _mm256_moveldup_ps(w), wi = _mm256_movehdup_ps(w);
                    __m256 zs = _mm256_permute_ps(z, 0xB1);
                    _mm256_storeu_ps(dp + 2 * r, _mm256_fmaddsub_ps(z, wr, _mm256_mul_ps(zs, wi)));
                }
#endif
                for (; r < R; r++) {
                    float xr = dp[2 * r], xi = dp[2 * r + 1], wr = tp[2 * r], wi = tp[2 * r + 1];
                    dp[2 * r] = xr * wr - xi * wi;
                    dp[2 * r + 1] = xr * wi + xi * wr;
                }
            }
        }
#ifdef VN_PREP_AVX2
        for (int r0 = 0; r0 < R; r0 += 4)
            transpose_16x4_cf32_avx2((const double *)(sB + (size_t)r0), (size_t)R_pad,
                                     (double *)(work + (size_t)r0 * C_pad + (size_t)c0), C_pad, 0);
#else
        for (int cc = 0; cc < 16; cc++)
            for (int r0 = 0; r0 < R; r0++)
                ((double *)work)[(size_t)r0 * C_pad + (size_t)(c0 + cc)] =
                    ((const double *)sB)[(size_t)cc * (size_t)R_pad + (size_t)r0];
#endif
    }
    for (int r0 = 0; r0 < R; r0 += 16) {
        for (int rr = 0; rr < 16; rr++)
            fftwf_execute_dft(pC, work + (size_t)(r0 + rr) * C_pad, sA + (size_t)rr * C_pad);
#ifdef VN_PREP_AVX2
        for (int c0 = 0; c0 < C; c0 += 4)
            transpose_16x4_cf32_avx2((const double *)(sA + (size_t)c0), C_pad,
                                     (double *)((double *)e_dst + (size_t)c0 * (size_t)R + (size_t)r0),
                                     (size_t)R, 0);
#else
        for (int c0 = 0; c0 < C; c0++)
            for (int rr = 0; rr < 16; rr++)
                ((double *)e_dst)[(size_t)c0 * (size_t)R + (size_t)(r0 + rr)] =
                    ((const double *)sA)[(size_t)rr * C_pad + (size_t)c0];
#endif
    }
}

#endif /* VN_HAVE_FFTW */

/* ------------------------------------------------------------------------------------------------------------------
 * per-detector context
 * ---------------------------------------------------------------------------------------------------------------- */
typedef struct {
    const vn_data_det *dd;
    const vn_timing_table *tt;
    int64_t n_sft;
    double T;
    int64_t *k_c;           /* [n_sft] heterodyne bin of the piece */
    double *t_mid, *tau_mid, *tdot, *a_mid, *b_mid; /* [n_sft] (LAL mode and weights) */
    double *sqrtw;          /* [n_sft] sqrt of the noise weight */
    int64_t n_fft, n_ext;
    int32_t n_half;
    vn_cf32 *e;             /* [n_sft][n_ext] interleaved complex64 pieces, sample m at index m + PAD */
} det_ctx;

static int sft_index(const det_ctx *c, vn_gps_t t_det, int64_t hint) {
    /* SFT containing detector time t_det, -1 if none; hint = previous index (monotone scans) */
    const vn_gps_t *ts = c->dd->t_start;
    int64_t i = hint;
    if (i < 0 || i >= c->n_sft || ts[i] > t_det) {
        int64_t a = 0, b = c->n_sft;   /* last i with ts[i] <= t_det */
        while (a < b) { int64_t m = (a + b) / 2; if (ts[m] <= t_det) a = m + 1; else b = m; }
        i = a - 1;
    } else {
        while (i + 1 < c->n_sft && ts[i + 1] <= t_det) i++;
    }
    if (i < 0 || t_det >= ts[i] + c->T) return -1;
    return (int)i;
}

/* Low-pass resampler: first r in [lo, hi) whose detector time te0 + (c1t + c2t r) r reaches `target`, hi if none. The block
 * quadratic is strictly increasing in r (c1t ~ dt >= 1e-4 s up to 8 kHz bands, |2 c2t r| < 1e-8 s per sample over a <= 2048-sample block,
 * GPS ulp 2.4e-7 s), so the binary search returns the sample at which the former one-sample-at-a-time scans stopped:
 * the end of an SFT's data run, and in a gap the first sample inside the next SFT (bit-identical, O(log nb)). */
static int g_gap_bsearch = -1;   /* VERNIER_PREP_GAP_BSEARCH=0: the former linear scans (tests, A/B) */
static inline int64_t first_r_reaching(double te0, double c1t, double c2t, int64_t lo, int64_t hi, double target) {
    int en = __atomic_load_n(&g_gap_bsearch, __ATOMIC_RELAXED);
    if (en < 0) {
        const char *e = getenv("VERNIER_PREP_GAP_BSEARCH");
        en = (e && strcmp(e, "0") == 0) ? 0 : 1;
        __atomic_store_n(&g_gap_bsearch, en, __ATOMIC_RELAXED);
    }
    if (!en) {
        while (lo < hi) {
            double ur = (double)lo;
            if (te0 + (c1t + c2t * ur) * ur >= target) break;
            lo++;
        }
        return lo;
    }
    while (lo < hi) {
        int64_t m = lo + ((hi - lo) >> 1);
        double um = (double)m;
        if (te0 + (c1t + c2t * um) * um >= target) hi = m;
        else lo = m + 1;
    }
    return lo;
}

/* First SFT starting after t_det (n_sft if none). */
static inline int64_t sft_next_after(const det_ctx *c, vn_gps_t t_det) {
    const vn_gps_t *ts = c->dd->t_start;
    int64_t a = 0, b = c->n_sft;
    while (a < b) { int64_t m = (a + b) / 2; if (ts[m] <= t_det) a = m + 1; else b = m; }
    return a;
}

/* Interpolated value of piece alpha at position x (input samples from ts_alpha), WLS or fp64 sinc. */
static inline void interp(const det_ctx *c, int64_t al, double x, int ntap, const float *wls, int sinc_ref,
                          double *vr, double *vi) {
    const vn_cf32 *ep = c->e + (size_t)al * (size_t)c->n_ext + PAD;
    if (sinc_ref >= 2) {
        /* LAL XLALSincInterpolateCOMPLEX8TimeSeries: Hamming window of 2 D + 1 points centred on the nearest
         * sample j*, sinc centred on x (D = sinc_ref - 1) */
        const int Dt = sinc_ref - 1;
        int64_t js = (int64_t)llround(x);
        if (fabs(x - (double)js) < 2.0e-4) { *vr = ep[js].re; *vi = ep[js].im; return; }
        double sr = 0.0, si = 0.0;
        for (int64_t j = js - Dt; j <= js + Dt; j++) {
            double y = (double)(j - js) / (double)Dt;   /* in [-1, 1] */
            double w = 0.54 + 0.46 * cos(M_PI * y);
            double dlt = x - (double)j;
            double h = w * sin(M_PI * dlt) / (M_PI * dlt);
            sr += h * ep[j].re;
            si += h * ep[j].im;
        }
        *vr = sr; *vi = si;
        return;
    }
    double fl = floor(x);
    int64_t n0 = (int64_t)fl;
    double u = x - fl;
    if (n0 < -PAD + SINC_REF_H || n0 > c->n_fft + PAD - SINC_REF_H - 1) { *vr = *vi = 0.0; return; }
    if (sinc_ref) {
        /* Kaiser(beta 9) windowed sinc, half-width SINC_REF_H, fp64 (reference only) */
        double sr = 0.0, si = 0.0;
        for (int m = -SINC_REF_H + 1; m <= SINC_REF_H; m++) {
            double d = (double)m - u, r = d / (double)SINC_REF_H;
            double s = fabs(d) < 1e-12 ? 1.0 : sin(M_PI * d) / (M_PI * d);
            double w2 = 1.0 - r * r;
            if (w2 <= 0) continue;
            /* I0(9 sqrt(1 - r^2)) / I0(9), series */
            double xb = 9.0 * sqrt(w2), t = 1.0, i0 = 1.0, t9 = 1.0, i09 = 1.0;
            for (int k = 1; k < 40; k++) {
                t *= (xb / (2.0 * k)) * (xb / (2.0 * k)); i0 += t;
                t9 *= (9.0 / (2.0 * k)) * (9.0 / (2.0 * k)); i09 += t9;
            }
            double h = s * i0 / i09;
            sr += h * ep[n0 + m].re;
            si += h * ep[n0 + m].im;
        }
        *vr = sr; *vi = si;
        return;
    }
    const int W = ntap / 2;
    double qf = u * VN_WLS_QT;
    int q = (int)qf;
    if (q >= VN_WLS_QT) q = VN_WLS_QT - 1;
    float nu = (float)(qf - q), om = 1.0f - nu;
    const float *k0 = wls + (size_t)q * VN_WLS_MAXTAP, *k1 = k0 + VN_WLS_MAXTAP;
    float kk[VN_WLS_MAXTAP];
    for (int m = 0; m < VN_WLS_MAXTAP; m++) kk[m] = om * k0[m] + nu * k1[m];
    float r, i;
    dot16(ep + n0 - W + 1, kk, &r, &i);
    *vr = r; *vi = i;
}

static inline void zero_gap_run(int merged, int X, int64_t j_start, int64_t len, int64_t stride,
                                float *xr, float *xi, float *wrow) {
    if (merged && X > 0) return;
    const size_t nbytes = sizeof(float) * (size_t)len;
    memset(xr + j_start, 0, nbytes);
    memset(xi + j_start, 0, nbytes);
    memset(wrow + j_start, 0, nbytes);
    memset(wrow + stride + j_start, 0, nbytes);
    if (merged) {
        memset(xr + stride + j_start, 0, nbytes);
        memset(xi + stride + j_start, 0, nbytes);
        memset(wrow + 2 * stride + j_start, 0, nbytes);
    }
}

/* Fast stateless timing inversion returning delay d = tau - t_det (~500 s, ULP ~1e-13 s vs 2.4e-7 s for absolute
 * GPS ~1.4e9 s), eliminating GPS-epoch catastrophic cancellation in block finite differences. */
static inline double timing_delay_start(const vn_timing_table *tt, vn_gps_t tau, double *ddelay_out) {
    double d;
    vn__timing_eval(tt, tau, &d, NULL, NULL, NULL);
    vn_gps_t t = tau - d;
    vn__timing_eval(tt, t, &d, NULL, NULL, NULL);
    t = tau - d;
    vn__timing_eval(tt, t, &d, ddelay_out, NULL, NULL);
    return d;
}

static inline double timing_delay_1step(const vn_timing_table *tt, vn_gps_t guess) {
    double d;
    vn__timing_eval(tt, guess, &d, NULL, NULL, NULL);
    return d;
}

#if VN_PREP_AVX512
static int vn_prep_avx512_enabled(void) {
    static int hw = -1;
    int h = __atomic_load_n(&hw, __ATOMIC_RELAXED);
    if (h < 0) {
        __builtin_cpu_init();
        h = (__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512dq") &&
             __builtin_cpu_supports("avx512vl") && __builtin_cpu_supports("avx512bw")) ? 1 : 0;
        __atomic_store_n(&hw, h, __ATOMIC_RELAXED);
    }
    if (!h) return 0;
    /* Switch: VERNIER_WLS512=0 keeps the AVX2 resampler / weight rows (bit-identical; leave-one-out audit). */
    const char *w = getenv("VERNIER_WLS512");
    if (w && w[0] == '0' && w[1] == '\0') return 0;
    const char *e = getenv("VERNIER_AVX512");
    return !(e && e[0] == '0');
}

/* Non-temporal store threshold (floats/row): 65536 floats = 256 KB/row -> 1 MB across (xr, xi, w0, w1),
 * matching Zen 5 L2 capacity so streaming outputs avoid RFO traffic and L1D/L2 eviction of the WLS table. */
#define VN_PREP_NT_MIN 65536

static VN_PREP_T512 __attribute__((noinline)) void write_wrow_run_avx512(
    int merged, int X, int64_t j_start, int64_t len, int64_t stride,
    float aw, float bw, float wa2, float wb2, float wab, float *wrow, int use_nt) {
    float *w0 = wrow + j_start;
    float *w1 = wrow + stride + j_start;
    int64_t i = 0;
    if (!merged) {
        __m512 v0 = _mm512_set1_ps(aw), v1 = _mm512_set1_ps(bw);
        if (use_nt && ((stride & 15) == 0)) {
            while (i < len && (((uintptr_t)(w0 + i) & 63u) != 0)) { w0[i] = aw; w1[i] = bw; i++; }
            for (; i + 16 <= len; i += 16) {
                _mm512_stream_ps(w0 + i, v0);
                _mm512_stream_ps(w1 + i, v1);
            }
            _mm_sfence();
        } else {
            for (; i + 16 <= len; i += 16) {
                _mm512_storeu_ps(w0 + i, v0);
                _mm512_storeu_ps(w1 + i, v1);
            }
        }
        for (; i < len; i++) { w0[i] = aw; w1[i] = bw; }
    } else if (X == 0) {
        float *w2 = wrow + 2 * stride + j_start;
        __m512 v0 = _mm512_set1_ps(wa2), v1 = _mm512_set1_ps(wb2), v2 = _mm512_set1_ps(wab);
        if (use_nt && ((stride & 15) == 0)) {
            while (i < len && (((uintptr_t)(w0 + i) & 63u) != 0)) { w0[i] = wa2; w1[i] = wb2; w2[i] = wab; i++; }
            for (; i + 16 <= len; i += 16) {
                _mm512_stream_ps(w0 + i, v0);
                _mm512_stream_ps(w1 + i, v1);
                _mm512_stream_ps(w2 + i, v2);
            }
            _mm_sfence();
        } else {
            for (; i + 16 <= len; i += 16) {
                _mm512_storeu_ps(w0 + i, v0);
                _mm512_storeu_ps(w1 + i, v1);
                _mm512_storeu_ps(w2 + i, v2);
            }
        }
        for (; i < len; i++) { w0[i] = wa2; w1[i] = wb2; w2[i] = wab; }
    } else {
        float *w2 = wrow + 2 * stride + j_start;
        __m512 v0 = _mm512_set1_ps(wa2), v1 = _mm512_set1_ps(wb2), v2 = _mm512_set1_ps(wab);
        for (; i + 16 <= len; i += 16) {
            _mm512_storeu_ps(w0 + i, _mm512_add_ps(_mm512_loadu_ps(w0 + i), v0));
            _mm512_storeu_ps(w1 + i, _mm512_add_ps(_mm512_loadu_ps(w1 + i), v1));
            _mm512_storeu_ps(w2 + i, _mm512_add_ps(_mm512_loadu_ps(w2 + i), v2));
        }
        for (; i < len; i++) { w0[i] += wa2; w1[i] += wb2; w2[i] += wab; }
    }
}
#endif

/* Stream constant per-SFT weight rows for [j_start, j_start + len) using 8-wide AVX2. */
static inline void write_wrow_run(int merged, int X, int64_t j_start, int64_t len, int64_t stride,
                                  float aw, float bw, float wa2, float wb2, float wab, float *wrow) {
#if VN_PREP_AVX512
    if (vn_prep_avx512_enabled()) {
        write_wrow_run_avx512(merged, X, j_start, len, stride, aw, bw, wa2, wb2, wab, wrow, stride >= VN_PREP_NT_MIN);
        return;
    }
#endif
    float *w0 = wrow + j_start;
    float *w1 = wrow + stride + j_start;
    int64_t i = 0;
    if (!merged) {
#ifdef VN_PREP_AVX2
        __m256 v0 = _mm256_set1_ps(aw), v1 = _mm256_set1_ps(bw);
        if (stride >= 4194304 && (((uintptr_t)w0 & 31u) == 0) && ((stride & 7) == 0)) {
            for (; i + 8 <= len; i += 8) {
                _mm256_stream_ps(w0 + i, v0);
                _mm256_stream_ps(w1 + i, v1);
            }
            _mm_sfence();
        } else {
            for (; i + 8 <= len; i += 8) {
                _mm256_storeu_ps(w0 + i, v0);
                _mm256_storeu_ps(w1 + i, v1);
            }
        }
#endif
        for (; i < len; i++) { w0[i] = aw; w1[i] = bw; }
    } else if (X == 0) {
        float *w2 = wrow + 2 * stride + j_start;
#ifdef VN_PREP_AVX2
        __m256 v0 = _mm256_set1_ps(wa2), v1 = _mm256_set1_ps(wb2), v2 = _mm256_set1_ps(wab);
        if (stride >= 4194304 && (((uintptr_t)w0 & 31u) == 0) && ((stride & 7) == 0)) {
            for (; i + 8 <= len; i += 8) {
                _mm256_stream_ps(w0 + i, v0);
                _mm256_stream_ps(w1 + i, v1);
                _mm256_stream_ps(w2 + i, v2);
            }
            _mm_sfence();
        } else {
            for (; i + 8 <= len; i += 8) {
                _mm256_storeu_ps(w0 + i, v0);
                _mm256_storeu_ps(w1 + i, v1);
                _mm256_storeu_ps(w2 + i, v2);
            }
        }
#endif
        for (; i < len; i++) { w0[i] = wa2; w1[i] = wb2; w2[i] = wab; }
    } else {
        float *w2 = wrow + 2 * stride + j_start;
#ifdef VN_PREP_AVX2
        __m256 v0 = _mm256_set1_ps(wa2), v1 = _mm256_set1_ps(wb2), v2 = _mm256_set1_ps(wab);
        for (; i + 8 <= len; i += 8) {
            _mm256_storeu_ps(w0 + i, _mm256_add_ps(_mm256_loadu_ps(w0 + i), v0));
            _mm256_storeu_ps(w1 + i, _mm256_add_ps(_mm256_loadu_ps(w1 + i), v1));
            _mm256_storeu_ps(w2 + i, _mm256_add_ps(_mm256_loadu_ps(w2 + i), v2));
        }
#endif
        for (; i < len; i++) { w0[i] += wa2; w1[i] += wb2; w2[i] += wab; }
    }
}

/* Set bits [j_lo, j_hi) in validity bitmask vb[]. */
static inline void set_valid_bits(uint64_t *vb, int64_t j_lo, int64_t j_hi) {
    if (j_lo >= j_hi) return;
    int64_t w0 = j_lo >> 6, w1 = (j_hi - 1) >> 6;
    int b0 = (int)(j_lo & 63), b1 = (int)((j_hi - 1) & 63);
    if (w0 == w1) {
        int n = b1 - b0 + 1;
        vb[w0] |= (n == 64) ? ~0ULL : (((1ULL << n) - 1ULL) << b0);
        return;
    }
    vb[w0] |= (~0ULL << b0);
    for (int64_t w = w0 + 1; w < w1; w++) vb[w] = ~0ULL;
    int n1 = b1 + 1;
    vb[w1] |= (n1 == 64) ? ~0ULL : ((1ULL << n1) - 1ULL);
}

#ifdef VN_PREP_AVX2
/* Fixed-point 32.32 (n0, q, nu) + interleaved single-stream fused WLS AVX2 loop (100% EXACT):
 * Hybrid 192 B/row (24 KB contiguous L1D, Gauss-Legendre L2-optimal fit) cache-line-paired taps:
 * - 12-tap: all 3 chunks pre-duplicated (9 loads, 0 unpacks);
 * - 16-tap: chunks 0..1 pre-duplicated, chunk 2 compact involution (10 loads, 2 unpacks -> balanced loads & P5). */
#define WLS_INTER_ONE(NTAP_, x_, sout_) do {                                                                           \
    const vn_wls_row *rw_ = &rows[((x_) >> 25) & 127];                                                                 \
    const float *ef_ = (const float *)(e_base + ((x_) >> 32));                                                         \
    __m256 nu_ = _mm256_set1_ps((float)(uint32_t)((x_) & 0x1FFFFFF) * inv25);                                          \
    __m256 w0_ = _mm256_fmadd_ps(nu_, _mm256_load_ps(rw_->c[0].dk), _mm256_load_ps(rw_->c[0].k0));                     \
    __m256 acc_ = _mm256_mul_ps(_mm256_loadu_ps(ef_), w0_);                                                            \
    __m256 w1_ = _mm256_fmadd_ps(nu_, _mm256_load_ps(rw_->c[1].dk), _mm256_load_ps(rw_->c[1].k0));                     \
    acc_ = _mm256_fmadd_ps(_mm256_loadu_ps(ef_ + 8), w1_, acc_);                                                       \
    __m256 w2_ = _mm256_fmadd_ps(nu_, _mm256_load_ps(rw_->c[2].dk), _mm256_load_ps(rw_->c[2].k0));                     \
    if ((NTAP_) == 12) {                                                                                               \
        acc_ = _mm256_fmadd_ps(_mm256_loadu_ps(ef_ + 16), w2_, acc_);                                                  \
    } else {                                                                                                           \
        acc_ = _mm256_fmadd_ps(_mm256_loadu_ps(ef_ + 16), _mm256_unpacklo_ps(w2_, w2_), acc_);                         \
        acc_ = _mm256_fmadd_ps(_mm256_loadu_ps(ef_ + 24), _mm256_unpackhi_ps(w2_, w2_), acc_);                         \
    }                                                                                                                  \
    (sout_) = _mm_add_ps(_mm256_castps256_ps128(acc_), _mm256_extractf128_ps(acc_, 1));                                \
} while (0)

#define WLS_EVAL4(NTAP_, zr_out_, zi_out_) do {                                                                        \
    const int64_t x0_ = xf; xf += dxf; dxf += ddxf;                                                                    \
    const int64_t x1_ = xf; xf += dxf; dxf += ddxf;                                                                    \
    const int64_t x2_ = xf; xf += dxf; dxf += ddxf;                                                                    \
    const int64_t x3_ = xf; xf += dxf; dxf += ddxf;                                                                    \
    __m128 s0_, s1_, s2_, s3_;                                                                                         \
    WLS_INTER_ONE(NTAP_, x0_, s0_);                                                                                    \
    WLS_INTER_ONE(NTAP_, x1_, s1_);                                                                                    \
    WLS_INTER_ONE(NTAP_, x2_, s2_);                                                                                    \
    WLS_INTER_ONE(NTAP_, x3_, s3_);                                                                                    \
    __m128 p01_ = _mm_add_ps(_mm_movelh_ps(s0_, s1_), _mm_movehl_ps(s1_, s0_));                                        \
    __m128 p23_ = _mm_add_ps(_mm_movelh_ps(s2_, s3_), _mm_movehl_ps(s3_, s2_));                                        \
    __m128 vr4_ = _mm_shuffle_ps(p01_, p23_, 0x88);                                                                    \
    __m128 vi4_ = _mm_shuffle_ps(p01_, p23_, 0xDD);                                                                    \
    __m128 pr4_ = _mm256_cvtpd_ps(vpr);                                                                                \
    __m128 pi4_ = _mm256_cvtpd_ps(vpi);                                                                                \
    (zr_out_) = _mm_fmsub_ps(vr4_, pr4_, _mm_mul_ps(vi4_, pi4_));                                                      \
    (zi_out_) = _mm_fmadd_ps(vr4_, pi4_, _mm_mul_ps(vi4_, pr4_));                                                      \
} while (0)

#define WLS_ADVANCE4() do {                                                                                            \
    __m256d npr_ = _mm256_fmsub_pd(vpr, vrr, _mm256_mul_pd(vpi, vri));                                                 \
    vpi = _mm256_fmadd_pd(vpr, vri, _mm256_mul_pd(vpi, vrr));                                                          \
    vpr = npr_;                                                                                                        \
    __m256d nrr_ = _mm256_fmsub_pd(vrr, vqr, _mm256_mul_pd(vri, vqi));                                                 \
    vri = _mm256_fmadd_pd(vrr, vqi, _mm256_mul_pd(vri, vqr));                                                          \
    vrr = nrr_;                                                                                                        \
} while (0)

#define DEFINE_WLS_FIXED_LOOP(NAME, NTAP, OUT_MODE)                                                                    \
static __attribute__((noinline)) void NAME(const vn_cf32 *e_base, const vn_wls_row *rows,                              \
                                           int64_t xf, int64_t dxf, int64_t ddxf,                                      \
                                           double *p_re, double *p_im, const double *rr_re, const double *rr_im,       \
                                           double q16r, double q16i, float aw, float bw,                               \
                                           int64_t jbase, int64_t len, int64_t stride, float *xr, float *xi,           \
                                           int64_t *m_out) {                                                           \
    __m256d vpr = _mm256_loadu_pd(p_re), vpi = _mm256_loadu_pd(p_im);                                                  \
    __m256d vrr = _mm256_loadu_pd(rr_re), vri = _mm256_loadu_pd(rr_im);                                                \
    const __m256d vqr = _mm256_set1_pd(q16r), vqi = _mm256_set1_pd(q16i);                                              \
    const __m128 vaw = _mm_set1_ps(aw), vbw = _mm_set1_ps(bw);                                                         \
    const float inv25 = 1.0f / 33554432.0f;                                                                            \
    int64_t m = 0;                                                                                                     \
    /* Use 32-byte non-temporal stores when writing large bandseries (> 8 MB/row) to avoid RFO DRAM reads and L2/L3   \
     * eviction of chunk_e and the 24 KB WLS table (bit-identical: identical FP ops and rounding). */                  \
    if (((OUT_MODE) == 0 || (OUT_MODE) == 1) && stride >= 2097152 && (stride & 7) == 0 && (jbase & 3) == 0 &&          \
        (((uintptr_t)xr & 31u) == 0) && (((uintptr_t)xi & 31u) == 0) && len >= 12) {                                   \
        if (((jbase + m) & 7) != 0 && m + 4 <= len) {                                                                  \
            __m128 zr4, zi4;                                                                                           \
            WLS_EVAL4(NTAP, zr4, zi4);                                                                                 \
            const int64_t j = jbase + m;                                                                               \
            if ((OUT_MODE) == 0) {                                                                                     \
                _mm_storeu_ps(xr + j, zr4);                                                                            \
                _mm_storeu_ps(xi + j, zi4);                                                                            \
            } else {                                                                                                   \
                _mm_storeu_ps(xr + j, _mm_mul_ps(vaw, zr4));                                                           \
                _mm_storeu_ps(xi + j, _mm_mul_ps(vaw, zi4));                                                           \
                _mm_storeu_ps(xr + stride + j, _mm_mul_ps(vbw, zr4));                                                  \
                _mm_storeu_ps(xi + stride + j, _mm_mul_ps(vbw, zi4));                                                  \
            }                                                                                                          \
            m += 4;                                                                                                    \
            if (m < len) { WLS_ADVANCE4(); }                                                                           \
        }                                                                                                              \
        int did_stream = 0;                                                                                            \
        for (; m + 8 <= len; m += 8) {                                                                                 \
            __m128 zr0, zi0, zr1, zi1;                                                                                 \
            WLS_EVAL4(NTAP, zr0, zi0);                                                                                 \
            WLS_ADVANCE4();                                                                                            \
            WLS_EVAL4(NTAP, zr1, zi1);                                                                                 \
            const int64_t j = jbase + m;                                                                               \
            if ((OUT_MODE) == 0) {                                                                                     \
                _mm256_stream_ps(xr + j, _mm256_insertf128_ps(_mm256_castps128_ps256(zr0), zr1, 1));                   \
                _mm256_stream_ps(xi + j, _mm256_insertf128_ps(_mm256_castps128_ps256(zi0), zi1, 1));                   \
            } else {                                                                                                   \
                __m128 ar0 = _mm_mul_ps(vaw, zr0), ar1 = _mm_mul_ps(vaw, zr1);                                         \
                __m128 ai0 = _mm_mul_ps(vaw, zi0), ai1 = _mm_mul_ps(vaw, zi1);                                         \
                __m128 br0 = _mm_mul_ps(vbw, zr0), br1 = _mm_mul_ps(vbw, zr1);                                         \
                __m128 bi0 = _mm_mul_ps(vbw, zi0), bi1 = _mm_mul_ps(vbw, zi1);                                         \
                _mm256_stream_ps(xr + j, _mm256_insertf128_ps(_mm256_castps128_ps256(ar0), ar1, 1));                   \
                _mm256_stream_ps(xi + j, _mm256_insertf128_ps(_mm256_castps128_ps256(ai0), ai1, 1));                   \
                _mm256_stream_ps(xr + stride + j, _mm256_insertf128_ps(_mm256_castps128_ps256(br0), br1, 1));          \
                _mm256_stream_ps(xi + stride + j, _mm256_insertf128_ps(_mm256_castps128_ps256(bi0), bi1, 1));          \
            }                                                                                                          \
            did_stream = 1;                                                                                            \
            if (m + 8 < len) { WLS_ADVANCE4(); }                                                                       \
        }                                                                                                              \
        if (did_stream) _mm_sfence();                                                                                  \
    }                                                                                                                  \
    for (; m + 4 <= len; m += 4) {                                                                                     \
        __m128 zr4, zi4;                                                                                               \
        WLS_EVAL4(NTAP, zr4, zi4);                                                                                     \
        const int64_t j = jbase + m;                                                                                   \
        if ((OUT_MODE) == 0) {                                                                                         \
            _mm_storeu_ps(xr + j, zr4);                                                                                \
            _mm_storeu_ps(xi + j, zi4);                                                                                \
        } else if ((OUT_MODE) == 1) {                                                                                  \
            _mm_storeu_ps(xr + j, _mm_mul_ps(vaw, zr4));                                                               \
            _mm_storeu_ps(xi + j, _mm_mul_ps(vaw, zi4));                                                               \
            _mm_storeu_ps(xr + stride + j, _mm_mul_ps(vbw, zr4));                                                      \
            _mm_storeu_ps(xi + stride + j, _mm_mul_ps(vbw, zi4));                                                      \
        } else {                                                                                                       \
            _mm_storeu_ps(xr + j, _mm_fmadd_ps(vaw, zr4, _mm_loadu_ps(xr + j)));                                       \
            _mm_storeu_ps(xi + j, _mm_fmadd_ps(vaw, zi4, _mm_loadu_ps(xi + j)));                                       \
            _mm_storeu_ps(xr + stride + j, _mm_fmadd_ps(vbw, zr4, _mm_loadu_ps(xr + stride + j)));                     \
            _mm_storeu_ps(xi + stride + j, _mm_fmadd_ps(vbw, zi4, _mm_loadu_ps(xi + stride + j)));                     \
        }                                                                                                              \
        if (m + 4 < len) { WLS_ADVANCE4(); }                                                                           \
    }                                                                                                                  \
    if (m < len) {                                                                                                     \
        _mm256_storeu_pd(p_re, vpr);                                                                                   \
        _mm256_storeu_pd(p_im, vpi);                                                                                   \
    }                                                                                                                  \
    *m_out = m;                                                                                                        \
}

DEFINE_WLS_FIXED_LOOP(wls_fixed_12_m0, 12, 0)
DEFINE_WLS_FIXED_LOOP(wls_fixed_12_m1, 12, 1)
DEFINE_WLS_FIXED_LOOP(wls_fixed_12_m2, 12, 2)
DEFINE_WLS_FIXED_LOOP(wls_fixed_16_m0, 16, 0)
DEFINE_WLS_FIXED_LOOP(wls_fixed_16_m1, 16, 1)
DEFINE_WLS_FIXED_LOOP(wls_fixed_16_m2, 16, 2)
#undef DEFINE_WLS_FIXED_LOOP
#undef WLS_ADVANCE4
#undef WLS_EVAL4
#undef WLS_INTER_ONE

#if VN_PREP_AVX512
/* AVX-512 12-tap WLS fixed-point loop (100% BIT-IDENTICAL to wls_fixed_12_m{0,1,2}):
 *  - Compact 128 B/row table (16 KB L1D, power-of-2 row stride) with vmovsldup / vmovshdup;
 *  - Vectorized 32-bit modular phase-fraction nu (8 samples/iter, zero scalar-to-vector stalls);
 *  - Identical 256-bit FMA tap accumulation order ((c0 + c1) + c2) and identical 4-wide fp64 phasor
 *    recurrence (two exact 4-wide steps per 8-sample iter), plus 512-bit pair horizontal reduction;
 *  - Optional 32-byte non-temporal streaming stores (_mm256_stream_ps) for large strides (no RFO/L1D eviction). */
#define WLS512_BITID_ONE(x_, nu_z_, aout_) do {                                                                        \
    const vn_wls_row512 *rw_ = &rows[((uint32_t)(x_)) >> 25];                                                          \
    const float *ef_ = (const float *)(e_base + ((x_) >> 32));                                                         \
    __m512 w_ = _mm512_fmadd_ps((nu_z_), _mm512_load_ps(rw_->dk), _mm512_load_ps(rw_->k0));                            \
    __m512 wl_ = _mm512_moveldup_ps(w_);                                                                               \
    __m256 wh_ = _mm256_movehdup_ps(_mm512_castps512_ps256(w_));                                                       \
    __m256 acc_ = _mm256_mul_ps(_mm256_loadu_ps(ef_), _mm512_castps512_ps256(wl_));                                    \
    acc_ = _mm256_fmadd_ps(_mm256_loadu_ps(ef_ + 8), _mm512_extractf32x8_ps(wl_, 1), acc_);                            \
    (aout_) = _mm256_fmadd_ps(_mm256_loadu_ps(ef_ + 16), wh_, acc_);                                                   \
} while (0)

#define WLS512_BITID_PAIR(xa_, nua_, xb_, nub_, zout_) do {                                                            \
    __m256 aa_, ab_;                                                                                                   \
    WLS512_BITID_ONE((xa_), (nua_), aa_);                                                                              \
    WLS512_BITID_ONE((xb_), (nub_), ab_);                                                                              \
    (zout_) = _mm512_insertf32x8(_mm512_castps256_ps512(aa_), ab_, 1);                                                 \
} while (0)

#define DEFINE_WLS512_LOOP(NAME, ROWTYPE, PAIR_MAC, ONE_MAC, OUT_MODE)                                                 \
static VN_PREP_T512 __attribute__((noinline)) void NAME(                                                               \
    const vn_cf32 *e_base, const ROWTYPE *rows, int64_t xf, int64_t dxf, int64_t ddxf,                                 \
    double *p_re, double *p_im, const double *rr_re, const double *rr_im,                                              \
    double q16r, double q16i, float aw, float bw,                                                                      \
    int64_t jbase, int64_t len, int64_t stride, float *xr, float *xi, int use_nt, int64_t *m_out) {                    \
    __m256d vpr = _mm256_loadu_pd(p_re), vpi = _mm256_loadu_pd(p_im);                                                  \
    __m256d vrr = _mm256_loadu_pd(rr_re), vri = _mm256_loadu_pd(rr_im);                                                \
    const __m256d vqr = _mm256_set1_pd(q16r), vqi = _mm256_set1_pd(q16i);                                              \
    const __m256 vaw8 = _mm256_set1_ps(aw), vbw8 = _mm256_set1_ps(bw);                                                 \
    const __m128 vaw4 = _mm_set1_ps(aw), vbw4 = _mm_set1_ps(bw);                                                       \
    const float inv25 = 1.0f / 33554432.0f;                                                                            \
    const __m256 v_inv25 = _mm256_set1_ps(inv25);                                                                      \
    const __m256i v_mask25 = _mm256_set1_epi32(0x1FFFFFF);                                                             \
    const __m512i idx_re = _mm512_setr_epi32(0, 4, 8, 12, 2, 6, 10, 14, 0, 0, 0, 0, 0, 0, 0, 0);                       \
    const __m512i idx_im = _mm512_setr_epi32(1, 5, 9, 13, 3, 7, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0);                       \
    (void)vaw8; (void)vbw8; (void)vaw4; (void)vbw4; (void)use_nt;                                                      \
    int64_t m = 0;                                                                                                     \
    if (len >= 8) {                                                                                                    \
        uint32_t x32[8], dx32[8];                                                                                      \
        int64_t xt = xf, dxt = dxf;                                                                                    \
        for (int k = 0; k < 8; k++) { x32[k] = (uint32_t)xt; xt += dxt; dxt += ddxf; }                                 \
        for (int k = 0; k < 8; k++) { dx32[k] = (uint32_t)(8 * (dxf + k * ddxf) + 28 * ddxf); }                        \
        __m256i vxf32 = _mm256_loadu_si256((const __m256i *)x32);                                                      \
        __m256i vdxf32 = _mm256_loadu_si256((const __m256i *)dx32);                                                    \
        const __m256i vddxf32 = _mm256_set1_epi32((int32_t)(64 * ddxf));                                               \
        const int do_nt = ((OUT_MODE) != 2) && use_nt && ((stride & 7) == 0) &&                                        \
                          ((((uintptr_t)(xr + jbase) | (uintptr_t)(xi + jbase)) & 31u) == 0);                          \
        for (; m + 8 <= len; m += 8) {                                                                                 \
            __m256 v_nu8 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_and_si256(vxf32, v_mask25)), v_inv25);              \
            vxf32 = _mm256_add_epi32(vxf32, vdxf32);                                                                   \
            vdxf32 = _mm256_add_epi32(vdxf32, vddxf32);                                                                \
            __m512 zlo = _mm512_broadcast_f32x4(_mm256_castps256_ps128(v_nu8));                                        \
            __m512 zhi = _mm512_broadcast_f32x4(_mm256_extractf128_ps(v_nu8, 1));                                      \
            const int64_t x0 = xf; xf += dxf; dxf += ddxf;                                                             \
            const int64_t x1 = xf; xf += dxf; dxf += ddxf;                                                             \
            __m512 z01; PAIR_MAC(x0, _mm512_permute_ps(zlo, 0x00), x1, _mm512_permute_ps(zlo, 0x55), z01);             \
            const int64_t x2 = xf; xf += dxf; dxf += ddxf;                                                             \
            const int64_t x3 = xf; xf += dxf; dxf += ddxf;                                                             \
            __m512 z23; PAIR_MAC(x2, _mm512_permute_ps(zlo, 0xAA), x3, _mm512_permute_ps(zlo, 0xFF), z23);             \
            const int64_t x4 = xf; xf += dxf; dxf += ddxf;                                                             \
            const int64_t x5 = xf; xf += dxf; dxf += ddxf;                                                             \
            __m512 z45; PAIR_MAC(x4, _mm512_permute_ps(zhi, 0x00), x5, _mm512_permute_ps(zhi, 0x55), z45);             \
            const int64_t x6 = xf; xf += dxf; dxf += ddxf;                                                             \
            const int64_t x7 = xf; xf += dxf; dxf += ddxf;                                                             \
            __m512 z67; PAIR_MAC(x6, _mm512_permute_ps(zhi, 0xAA), x7, _mm512_permute_ps(zhi, 0xFF), z67);             \
            __m512 s0123 = _mm512_add_ps(_mm512_shuffle_f32x4(z01, z23, 0x88), _mm512_shuffle_f32x4(z01, z23, 0xDD));  \
            __m512 s4567 = _mm512_add_ps(_mm512_shuffle_f32x4(z45, z67, 0x88), _mm512_shuffle_f32x4(z45, z67, 0xDD));  \
            __m512 p_a = _mm512_add_ps(_mm512_shuffle_ps(s0123, s4567, 0x44), _mm512_shuffle_ps(s0123, s4567, 0xEE));  \
            __m256 vr8 = _mm512_castps512_ps256(_mm512_permutexvar_ps(idx_re, p_a));                                   \
            __m256 vi8 = _mm512_castps512_ps256(_mm512_permutexvar_ps(idx_im, p_a));                                   \
            /* Exact 4-wide fp64 phasor sequence (bit-identical to AVX2): lo = m..m+3, advance -> hi = m+4..m+7 */     \
            __m128 pr_lo = _mm256_cvtpd_ps(vpr);                                                                       \
            __m128 pi_lo = _mm256_cvtpd_ps(vpi);                                                                       \
            {                                                                                                          \
                __m256d npr = _mm256_fmsub_pd(vpr, vrr, _mm256_mul_pd(vpi, vri));                                      \
                vpi = _mm256_fmadd_pd(vpr, vri, _mm256_mul_pd(vpi, vrr));                                              \
                vpr = npr;                                                                                             \
                __m256d nrr = _mm256_fmsub_pd(vrr, vqr, _mm256_mul_pd(vri, vqi));                                      \
                vri = _mm256_fmadd_pd(vrr, vqi, _mm256_mul_pd(vri, vqr));                                              \
                vrr = nrr;                                                                                             \
            }                                                                                                          \
            __m256 pr8 = _mm256_insertf128_ps(_mm256_castps128_ps256(pr_lo), _mm256_cvtpd_ps(vpr), 1);                 \
            __m256 pi8 = _mm256_insertf128_ps(_mm256_castps128_ps256(pi_lo), _mm256_cvtpd_ps(vpi), 1);                 \
            __m256 zr8 = _mm256_fmsub_ps(vr8, pr8, _mm256_mul_ps(vi8, pi8));                                           \
            __m256 zi8 = _mm256_fmadd_ps(vr8, pi8, _mm256_mul_ps(vi8, pr8));                                           \
            const int64_t j = jbase + m;                                                                               \
            if ((OUT_MODE) == 0) {                                                                                     \
                if (do_nt) {                                                                                           \
                    _mm256_stream_ps(xr + j, zr8);                                                                     \
                    _mm256_stream_ps(xi + j, zi8);                                                                     \
                } else {                                                                                               \
                    _mm256_storeu_ps(xr + j, zr8);                                                                     \
                    _mm256_storeu_ps(xi + j, zi8);                                                                     \
                }                                                                                                      \
            } else if ((OUT_MODE) == 1) {                                                                              \
                if (do_nt) {                                                                                           \
                    _mm256_stream_ps(xr + j, _mm256_mul_ps(vaw8, zr8));                                                \
                    _mm256_stream_ps(xi + j, _mm256_mul_ps(vaw8, zi8));                                                \
                    _mm256_stream_ps(xr + stride + j, _mm256_mul_ps(vbw8, zr8));                                       \
                    _mm256_stream_ps(xi + stride + j, _mm256_mul_ps(vbw8, zi8));                                       \
                } else {                                                                                               \
                    _mm256_storeu_ps(xr + j, _mm256_mul_ps(vaw8, zr8));                                                \
                    _mm256_storeu_ps(xi + j, _mm256_mul_ps(vaw8, zi8));                                                \
                    _mm256_storeu_ps(xr + stride + j, _mm256_mul_ps(vbw8, zr8));                                       \
                    _mm256_storeu_ps(xi + stride + j, _mm256_mul_ps(vbw8, zi8));                                       \
                }                                                                                                      \
            } else {                                                                                                   \
                _mm256_storeu_ps(xr + j, _mm256_fmadd_ps(vaw8, zr8, _mm256_loadu_ps(xr + j)));                         \
                _mm256_storeu_ps(xi + j, _mm256_fmadd_ps(vaw8, zi8, _mm256_loadu_ps(xi + j)));                         \
                _mm256_storeu_ps(xr + stride + j, _mm256_fmadd_ps(vbw8, zr8, _mm256_loadu_ps(xr + stride + j)));       \
                _mm256_storeu_ps(xi + stride + j, _mm256_fmadd_ps(vbw8, zi8, _mm256_loadu_ps(xi + stride + j)));       \
            }                                                                                                          \
            if (m + 8 < len) {                                                                                         \
                __m256d npr = _mm256_fmsub_pd(vpr, vrr, _mm256_mul_pd(vpi, vri));                                      \
                vpi = _mm256_fmadd_pd(vpr, vri, _mm256_mul_pd(vpi, vrr));                                              \
                vpr = npr;                                                                                             \
                __m256d nrr = _mm256_fmsub_pd(vrr, vqr, _mm256_mul_pd(vri, vqi));                                      \
                vri = _mm256_fmadd_pd(vrr, vqi, _mm256_mul_pd(vri, vqr));                                              \
                vrr = nrr;                                                                                             \
            }                                                                                                          \
        }                                                                                                              \
        if (do_nt) _mm_sfence();                                                                                       \
    }                                                                                                                  \
    /* Optional 4-sample tail (when len % 8 >= 4) so *m_out == (len & ~3) identically to AVX2 */                       \
    if (m + 4 <= len) {                                                                                                \
        const int64_t x0 = xf; xf += dxf; dxf += ddxf;                                                                 \
        const int64_t x1 = xf; xf += dxf; dxf += ddxf;                                                                 \
        const int64_t x2 = xf; xf += dxf; dxf += ddxf;                                                                 \
        const int64_t x3 = xf; xf += dxf; dxf += ddxf;                                                                 \
        __m256 a0, a1, a2, a3;                                                                                         \
        ONE_MAC(x0, _mm512_set1_ps((float)((uint32_t)x0 & 0x1FFFFFFu) * inv25), a0);                                   \
        ONE_MAC(x1, _mm512_set1_ps((float)((uint32_t)x1 & 0x1FFFFFFu) * inv25), a1);                                   \
        ONE_MAC(x2, _mm512_set1_ps((float)((uint32_t)x2 & 0x1FFFFFFu) * inv25), a2);                                   \
        ONE_MAC(x3, _mm512_set1_ps((float)((uint32_t)x3 & 0x1FFFFFFu) * inv25), a3);                                   \
        __m128 s0 = _mm_add_ps(_mm256_castps256_ps128(a0), _mm256_extractf128_ps(a0, 1));                              \
        __m128 s1 = _mm_add_ps(_mm256_castps256_ps128(a1), _mm256_extractf128_ps(a1, 1));                              \
        __m128 s2 = _mm_add_ps(_mm256_castps256_ps128(a2), _mm256_extractf128_ps(a2, 1));                              \
        __m128 s3 = _mm_add_ps(_mm256_castps256_ps128(a3), _mm256_extractf128_ps(a3, 1));                              \
        __m128 p01 = _mm_add_ps(_mm_movelh_ps(s0, s1), _mm_movehl_ps(s1, s0));                                         \
        __m128 p23 = _mm_add_ps(_mm_movelh_ps(s2, s3), _mm_movehl_ps(s3, s2));                                         \
        __m128 vr4 = _mm_shuffle_ps(p01, p23, 0x88);                                                                   \
        __m128 vi4 = _mm_shuffle_ps(p01, p23, 0xDD);                                                                   \
        __m128 pr4 = _mm256_cvtpd_ps(vpr);                                                                             \
        __m128 pi4 = _mm256_cvtpd_ps(vpi);                                                                             \
        __m128 zr4 = _mm_fmsub_ps(vr4, pr4, _mm_mul_ps(vi4, pi4));                                                     \
        __m128 zi4 = _mm_fmadd_ps(vr4, pi4, _mm_mul_ps(vi4, pr4));                                                     \
        const int64_t j = jbase + m;                                                                                   \
        if ((OUT_MODE) == 0) {                                                                                         \
            _mm_storeu_ps(xr + j, zr4);                                                                                \
            _mm_storeu_ps(xi + j, zi4);                                                                                \
        } else if ((OUT_MODE) == 1) {                                                                                  \
            _mm_storeu_ps(xr + j, _mm_mul_ps(vaw4, zr4));                                                              \
            _mm_storeu_ps(xi + j, _mm_mul_ps(vaw4, zi4));                                                              \
            _mm_storeu_ps(xr + stride + j, _mm_mul_ps(vbw4, zr4));                                                     \
            _mm_storeu_ps(xi + stride + j, _mm_mul_ps(vbw4, zi4));                                                     \
        } else {                                                                                                       \
            _mm_storeu_ps(xr + j, _mm_fmadd_ps(vaw4, zr4, _mm_loadu_ps(xr + j)));                                      \
            _mm_storeu_ps(xi + j, _mm_fmadd_ps(vaw4, zi4, _mm_loadu_ps(xi + j)));                                      \
            _mm_storeu_ps(xr + stride + j, _mm_fmadd_ps(vbw4, zr4, _mm_loadu_ps(xr + stride + j)));                    \
            _mm_storeu_ps(xi + stride + j, _mm_fmadd_ps(vbw4, zi4, _mm_loadu_ps(xi + stride + j)));                    \
        }                                                                                                              \
        if (m + 4 < len) {                                                                                             \
            __m256d npr = _mm256_fmsub_pd(vpr, vrr, _mm256_mul_pd(vpi, vri));                                          \
            vpi = _mm256_fmadd_pd(vpr, vri, _mm256_mul_pd(vpi, vrr));                                                  \
            vpr = npr;                                                                                                 \
        }                                                                                                              \
        m += 4;                                                                                                        \
    }                                                                                                                  \
    if (m < len) {                                                                                                     \
        _mm256_storeu_pd(p_re, vpr);                                                                                   \
        _mm256_storeu_pd(p_im, vpi);                                                                                   \
    }                                                                                                                  \
    *m_out = m;                                                                                                        \
}

DEFINE_WLS512_LOOP(wls_fixed_12_m0_avx512, vn_wls_row512, WLS512_BITID_PAIR, WLS512_BITID_ONE, 0)
DEFINE_WLS512_LOOP(wls_fixed_12_m1_avx512, vn_wls_row512, WLS512_BITID_PAIR, WLS512_BITID_ONE, 1)
DEFINE_WLS512_LOOP(wls_fixed_12_m2_avx512, vn_wls_row512, WLS512_BITID_PAIR, WLS512_BITID_ONE, 2)
#undef DEFINE_WLS512_LOOP
#undef WLS512_BITID_PAIR
#undef WLS512_BITID_ONE
#endif
#endif

/* Fused WLS resampling + fp64 quadratic phasor + gain + antenna weights + merge for a contiguous run [r0, r0 + len)
 * inside a super-block starting at j0 belonging to SFT `al` (D == 1, !sinc_ref, !lal_mode). */
static void resamp_run_wls_fused_eptr(const vn_cf32 *e_piece, const det_ctx *c, int al, int ntap, const vn_wls_row *rows,
                                      const vn_wls_row512 *rows512,
                                      double dl0, double c1t, double c2t,
                                      vn_gps_t t0, double dt, double tref, double fc, double fd, double fdd,
                                      double fsd, double gain, int64_t j0, int64_t r0, int64_t len,
                                      int merged, int X, int64_t stride, float *xr, float *xi, float *wrow) {
    (void)rows512;
    const int W = ntap / 2;
    const vn_cf32 *e_base = e_piece + PAD - (W - 1);
    const int64_t n0_min = -PAD + W;
    const int64_t n0_max = c->n_fft + PAD - W - 1;
    const double tsa = c->dd->t_start[al];
    const double fa = (double)c->k_c[al] / c->T;
    /* Keep all epoch differences small before adding j*dt to avoid 1.4e9-s GPS-epoch ULP rounding (2.4e-7 s). */
    const double t0_minus_tsa = t0 - tsa;
    const double t0_minus_tref = t0 - tref;
    const double dt0_sft = (t0_minus_tsa + (double)j0 * dt) - dl0;

    const double ad = c->a_mid[al] * c->sqrtw[al];
    const double bd = c->b_mid[al] * c->sqrtw[al];
    const float aw = (float)ad, bw = (float)bd;
    const float wa2 = (float)(ad * ad), wb2 = (float)(bd * bd), wab = (float)(ad * bd);

    /* x(r0 + m) = x_cur + dx * m + 0.5 * ddx2 * m^2, exact from block quadratic tdet_rel(j) = dt0_sft + c1t*j + c2t*j^2 */
    const double r0d = (double)r0;
    double x_cur = (dt0_sft + (c1t + c2t * r0d) * r0d) * fsd;
    double dx = (c1t + c2t * (2.0 * r0d + 1.0)) * fsd;
    const double ddx2 = 2.0 * c2t * fsd;

    /* Quadratic phase theta(m) = th0 + c1p * m + c2p * m^2 (cycles) over m in [0, len) */
    double p_re[4] = {0}, p_im[4] = {0};
    double rr_re[4] = {1, 1, 1, 1}, rr_im[4] = {0, 0, 0, 0};
    double q16r = 1.0, q16i = 0.0;
    if (len <= 2) {
        for (int64_t k = 0; k < len; k++) {
            double u = r0d + (double)k;
            double tdet_rel = dt0_sft + (c1t + c2t * u) * u;
            double t_ref = t0_minus_tref + (double)(j0 + r0 + k) * dt;
            double v = frac_prod(fa, tdet_rel) - track_phase(fc, fd, fdd, t_ref);
            double ph = 2.0 * M_PI * (v - floor(v));
            p_re[k] = gain * cos(ph);
            p_im[k] = gain * sin(ph);
        }
    } else {
        const double h = 0.5 * (double)len;
        double th[3];
        for (int k = 0; k < 3; k++) {
            double u = r0d + (double)k * h;
            double tdet_rel = dt0_sft + (c1t + c2t * u) * u;
            double t_ref = t0_minus_tref + ((double)(j0 + r0) + (double)k * h) * dt;
            double v = frac_prod(fa, tdet_rel) - track_phase(fc, fd, fdd, t_ref);
            th[k] = v - floor(v);
        }
        for (int k = 1; k < 3; k++) th[k] -= nearbyint(th[k] - th[k - 1]);
        const double c2p = (th[2] - 2.0 * th[1] + th[0]) / (2.0 * h * h);
        const double c1p = (th[1] - th[0]) / h - c2p * h;

        double pr = gain * cos(2.0 * M_PI * th[0]), pi_ = gain * sin(2.0 * M_PI * th[0]);
        const double s0r = cos(2.0 * M_PI * (c1p + c2p)), s0i = sin(2.0 * M_PI * (c1p + c2p));
        const double ang_q = 2.0 * M_PI * 2.0 * c2p;
        double qr, qi;
        if (fabs(ang_q) < 1e-3) {
            double q2 = ang_q * ang_q;
            qr = 1.0 - q2 * (0.5 - q2 * (1.0 / 24.0));
            qi = ang_q * (1.0 - q2 * (1.0 / 6.0 - q2 * (1.0 / 120.0)));
        } else {
            qr = cos(ang_q);
            qi = sin(ang_q);
        }
        double sr = s0r, si = s0i;
        for (int k = 0; k < 4; k++) {
            p_re[k] = pr;
            p_im[k] = pi_;
            double npr = pr * sr - pi_ * si;
            pi_ = pr * si + pi_ * sr;
            pr = npr;
            double nsr = sr * qr - si * qi;
            si = sr * qi + si * qr;
            sr = nsr;
        }
        if (len > 4) {
            const double q2r = qr * qr - qi * qi, q2i = 2.0 * qr * qi;
            const double q4r = q2r * q2r - q2i * q2i, q4i = 2.0 * q2r * q2i;
            const double q6r = q4r * q2r - q4i * q2i, q6i = q4r * q2i + q4i * q2r;
            const double q8r = q4r * q4r - q4i * q4i, q8i = 2.0 * q4r * q4i;
            q16r = q8r * q8r - q8i * q8i;
            q16i = 2.0 * q8r * q8i;
            const double s2r = s0r * s0r - s0i * s0i, s2i = 2.0 * s0r * s0i;
            const double s4r = s2r * s2r - s2i * s2i, s4i = 2.0 * s2r * s2i;
            double rkr = s4r * q6r - s4i * q6i, rki = s4r * q6i + s4i * q6r;
            for (int k = 0; k < 4; k++) {
                rr_re[k] = rkr;
                rr_im[k] = rki;
                double nr = rkr * q4r - rki * q4i;
                rki = rkr * q4i + rki * q4r;
                rkr = nr;
            }
        }
    }

    int64_t m = 0;
#ifdef VN_PREP_AVX2
    const double u_last = r0d + (double)(len - 1);
    const double x_last = (dt0_sft + (c1t + c2t * u_last) * u_last) * fsd;
    if (len >= 4 && x_cur >= (double)(n0_min + 1) && x_cur <= (double)(n0_max - 1) &&
        x_last >= (double)(n0_min + 1) && x_last <= (double)(n0_max - 1) && n0_max < (int64_t)1073741824) {
        const double scale32 = 4294967296.0;
        const int64_t xf = (int64_t)floor(x_cur * scale32);
        const int64_t dxf = (int64_t)llround(dx * scale32);
        const int64_t ddxf = (int64_t)llround(ddx2 * scale32);
        const int64_t jbase = j0 + r0;
        if (ntap == 12) {
#if VN_PREP_AVX512
            if (rows512 && vn_prep_avx512_enabled()) {
                const int use_nt = (stride >= VN_PREP_NT_MIN);
                if (!merged)      wls_fixed_12_m0_avx512(e_base, rows512, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, use_nt, &m);
                else if (X == 0)  wls_fixed_12_m1_avx512(e_base, rows512, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, use_nt, &m);
                else              wls_fixed_12_m2_avx512(e_base, rows512, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, 0, &m);
            } else
#endif
            {
                if (!merged)      wls_fixed_12_m0(e_base, rows, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, &m);
                else if (X == 0)  wls_fixed_12_m1(e_base, rows, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, &m);
                else              wls_fixed_12_m2(e_base, rows, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, &m);
            }
        } else {
            if (!merged)      wls_fixed_16_m0(e_base, rows, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, &m);
            else if (X == 0)  wls_fixed_16_m1(e_base, rows, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, &m);
            else              wls_fixed_16_m2(e_base, rows, xf, dxf, ddxf, p_re, p_im, rr_re, rr_im, q16r, q16i, aw, bw, jbase, len, stride, xr, xi, &m);
        }
        if (m < len) {
            double um = r0d + (double)m;
            x_cur = (dt0_sft + (c1t + c2t * um) * um) * fsd;
            dx = (c1t + c2t * (2.0 * um + 1.0)) * fsd;
        }
    } else
#endif
    {
        /* Scalar twin (or out-of-bounds safe fallback) */
        for (; m + 4 <= len; m += 4) {
            for (int s = 0; s < 4; s++) {
                double fl = floor(x_cur);
                int64_t n0 = (int64_t)fl;
                double qf = (x_cur - fl) * (double)VN_WLS_FAST_QT;
                x_cur += dx;
                dx += ddx2;
                float vr = 0.0f, vi = 0.0f;
                if (n0 >= n0_min && n0 <= n0_max) {
                    int q = (int)qf;
                    if (q >= VN_WLS_FAST_QT) q = VN_WLS_FAST_QT - 1;
                    float nu = (float)(qf - (double)q);
                    const vn_wls_row *rw = &rows[q];
                    const vn_cf32 *ep = e_base + n0;
                    static const int p8[8] = {0, 1, 4, 5, 2, 3, 6, 7};
                    for (int t = 0; t < ntap; t++) {
                        float kk;
                        if (t < 8) {
                            int g = t >> 2, jj = (t & 3) << 1;
                            kk = rw->c[g].k0[jj] + nu * rw->c[g].dk[jj];
                        } else if (ntap <= 12) {
                            int jj = (t - 8) << 1;
                            kk = rw->c[2].k0[jj] + nu * rw->c[2].dk[jj];
                        } else {
                            int pi = p8[t - 8];
                            kk = rw->c[2].k0[pi] + nu * rw->c[2].dk[pi];
                        }
                        vr += ep[t].re * kk;
                        vi += ep[t].im * kk;
                    }
                }
                float prf = (float)p_re[s], pif = (float)p_im[s];
                float zr = vr * prf - vi * pif;
                float zi = vr * pif + vi * prf;
                const int64_t j = j0 + r0 + m + s;
                if (!merged) {
                    xr[j] = zr; xi[j] = zi;
                } else if (X == 0) {
                    xr[j] = aw * zr; xi[j] = aw * zi;
                    xr[stride + j] = bw * zr; xi[stride + j] = bw * zi;
                } else {
                    xr[j] += aw * zr; xi[j] += aw * zi;
                    xr[stride + j] += bw * zr; xi[stride + j] += bw * zi;
                }
            }
            if (m + 4 < len) {
                for (int s = 0; s < 4; s++) {
                    double npr = p_re[s] * rr_re[s] - p_im[s] * rr_im[s];
                    p_im[s] = p_re[s] * rr_im[s] + p_im[s] * rr_re[s];
                    p_re[s] = npr;
                    double nrr = rr_re[s] * q16r - rr_im[s] * q16i;
                    rr_im[s] = rr_re[s] * q16i + rr_im[s] * q16r;
                    rr_re[s] = nrr;
                }
            }
        }
    }
    /* Scalar tail (0..3 samples): p_re[k], p_im[k] already hold the exact fp64 phasors for m + k */
    for (int64_t k = 0; m + k < len; k++) {
        double fl = floor(x_cur);
        int64_t n0 = (int64_t)fl;
        double qf = (x_cur - fl) * (double)VN_WLS_FAST_QT;
        x_cur += dx;
        dx += ddx2;
        float vr = 0.0f, vi = 0.0f;
        if (n0 >= n0_min && n0 <= n0_max) {
            int q = (int)qf;
            if (q >= VN_WLS_FAST_QT) q = VN_WLS_FAST_QT - 1;
            float nu = (float)(qf - (double)q);
            const vn_wls_row *rw = &rows[q];
            const vn_cf32 *ep = e_base + n0;
            static const int p8[8] = {0, 1, 4, 5, 2, 3, 6, 7};
            for (int t = 0; t < ntap; t++) {
                float kk;
                if (t < 8) {
                    int g = t >> 2, jj = (t & 3) << 1;
                    kk = rw->c[g].k0[jj] + nu * rw->c[g].dk[jj];
                } else if (ntap <= 12) {
                    int jj = (t - 8) << 1;
                    kk = rw->c[2].k0[jj] + nu * rw->c[2].dk[jj];
                } else {
                    int pi = p8[t - 8];
                    kk = rw->c[2].k0[pi] + nu * rw->c[2].dk[pi];
                }
                vr += ep[t].re * kk;
                vi += ep[t].im * kk;
            }
        }
        float prf = (float)p_re[k], pif = (float)p_im[k];
        float zr = vr * prf - vi * pif;
        float zi = vr * pif + vi * prf;
        const int64_t j = j0 + r0 + m + k;
        if (!merged) {
            xr[j] = zr; xi[j] = zi;
        } else if (X == 0) {
            xr[j] = aw * zr; xi[j] = aw * zi;
            xr[stride + j] = bw * zr; xi[stride + j] = bw * zi;
        } else {
            xr[j] += aw * zr; xi[j] += aw * zi;
            xr[stride + j] += bw * zr; xi[stride + j] += bw * zi;
        }
    }
    /* Stream constant weight rows separately at full 8-wide AVX2 throughput (keeps WLS to <= 4 data streams). */
    write_wrow_run(merged, X, j0 + r0, len, stride, aw, bw, wa2, wb2, wab, wrow);
}

static inline void resamp_run_wls_fused(const det_ctx *c, int al, int ntap, const vn_wls_row *rows,
                                        const vn_wls_row512 *rows512,
                                        double dl0, double c1t, double c2t,
                                        vn_gps_t t0, double dt, double tref, double fc, double fd, double fdd,
                                        double fsd, double gain, int64_t j0, int64_t r0, int64_t len,
                                        int merged, int X, int64_t stride, float *xr, float *xi, float *wrow) {
    resamp_run_wls_fused_eptr(c->e + (size_t)al * (size_t)c->n_ext, c, al, ntap, rows, rows512, dl0, c1t, c2t,
                              t0, dt, tref, fc, fd, fdd, fsd, gain, j0, r0, len, merged, X, stride, xr, xi, wrow);
}

/* I10N-style Zero-FIR carrier-phase demodulator (APPROXIMATE, resampler_impl == 2):
 * For slip-free contiguous sub-chunks where nearest-sample n_j = n_base + k (unit stride, |dx - 1| small),
 * loads 8 contiguous detector samples and multiplies by an 8-wide carrier-exact quadratic phasor evaluated at
 * the exact detector sample times t_actual = ts_alpha + (n_base + k) / fsd (zero FIR taps, exact unit noise PSD). */
static void resamp_run_zerofir_fused(const det_ctx *c, int al, double dl0, double c1t, double c2t,
                                     vn_gps_t t0, double dt, double tref, double fc, double fd, double fdd,
                                     double fsd, double gain, int64_t j0, int64_t r0, int64_t len,
                                     int merged, int X, int64_t stride, float *xr, float *xi, float *wrow) {
    const vn_cf32 *e_base = c->e + (size_t)al * (size_t)c->n_ext + PAD;
    const int64_t n_min = -PAD;
    const int64_t n_max = c->n_fft + PAD - 1;
    const double tsa = c->dd->t_start[al];
    const double fa = (double)c->k_c[al] / c->T;
    const double inv_fsd = 1.0 / fsd;
    const double t0_minus_tsa = t0 - tsa;
    const double t0_minus_tref = t0 - tref;
    const double dt0_sft = (t0_minus_tsa + (double)j0 * dt) - dl0;
    const double tsa_minus_tref = tsa - tref;
    const double ddelay = 1.0 - c1t / dt; /* d(tau)/d(t_det) - 1 ~= v/c */

    const double ad = c->a_mid[al] * c->sqrtw[al];
    const double bd = c->b_mid[al] * c->sqrtw[al];
    const float aw = (float)ad, bw = (float)bd;
    const float wa2 = (float)(ad * ad), wb2 = (float)(bd * bd), wab = (float)(ad * bd);

    const double r0d = (double)r0;
    const double dx0 = (c1t + c2t * (2.0 * r0d + 1.0)) * fsd;
    const int unit_stride_ok = (fabs(dx0 - 1.0) < 0.05);

    int64_t m = 0;
    while (m < len) {
        double um = r0d + (double)m;
        double xm = (dt0_sft + (c1t + c2t * um) * um) * fsd;
        int64_t n_base = (int64_t)llround(xm);
        int64_t clen = 1;
        if (unit_stride_ok) {
            /* O(1) endpoint check: x(m+k) is monotone with dx ~= 1 and tiny curvature; if the endpoint matches
             * n_base + max_c - 1, the entire chunk is slip-free without any per-sample loop! */
            const int64_t max_c = (len - m < 256) ? (len - m) : 256;
            double ue = um + (double)(max_c - 1);
            double xe = (dt0_sft + (c1t + c2t * ue) * ue) * fsd;
            if ((int64_t)llround(xe) == n_base + (max_c - 1)) {
                clen = max_c;
            } else {
                /* O(log max_c) binary search for the exact first slip sample */
                int64_t lo = 1, hi = max_c;
                while (lo < hi) {
                    int64_t mid = (lo + hi) >> 1;
                    double ui = um + (double)mid;
                    double xi_ = (dt0_sft + (c1t + c2t * ui) * ui) * fsd;
                    if ((int64_t)llround(xi_) == n_base + mid) lo = mid + 1;
                    else hi = mid;
                }
                clen = lo;
            }
        }
        if (clen >= 8 && n_base >= n_min && n_base + clen - 1 <= n_max) {
            /* Quadratic carrier phase at exact detector sample times t_actual(k) = tsa + (n_base + k) / fsd */
            const double h = 0.5 * (double)clen;
            double th[3];
            for (int k = 0; k < 3; k++) {
                double td_rel = ((double)n_base + (double)k * h) * inv_fsd;
                double dl_k = 0.0;
                vn__timing_eval(c->tt, tsa + td_rel, &dl_k, NULL, NULL, NULL);
                double t_ref = tsa_minus_tref + td_rel + dl_k;
                double v = frac_prod(fa, td_rel) - track_phase(fc, fd, fdd, t_ref);
                th[k] = v - floor(v);
            }
            for (int k = 1; k < 3; k++) th[k] -= nearbyint(th[k] - th[k - 1]);
            const double c2p = (th[2] - 2.0 * th[1] + th[0]) / (2.0 * h * h);
            const double c1p = (th[1] - th[0]) / h - c2p * h;

            double pr = gain * cos(2.0 * M_PI * th[0]), pi_ = gain * sin(2.0 * M_PI * th[0]);
            const double s0r = cos(2.0 * M_PI * (c1p + c2p)), s0i = sin(2.0 * M_PI * (c1p + c2p));
            const double ang_q = 2.0 * M_PI * 2.0 * c2p;
        double qr, qi;
        if (fabs(ang_q) < 1e-3) {
            double q2 = ang_q * ang_q;
            qr = 1.0 - q2 * (0.5 - q2 * (1.0 / 24.0));
            qi = ang_q * (1.0 - q2 * (1.0 / 6.0 - q2 * (1.0 / 120.0)));
        } else {
            qr = cos(ang_q);
            qi = sin(ang_q);
        }
            double sr = s0r, si = s0i;
            float p8r[8], p8i[8];
            for (int k = 0; k < 8; k++) {
                p8r[k] = (float)pr;
                p8i[k] = (float)pi_;
                double npr = pr * sr - pi_ * si;
                pi_ = pr * si + pi_ * sr;
                pr = npr;
                double nsr = sr * qr - si * qi;
                si = sr * qi + si * qr;
                sr = nsr;
            }
            /* Step-by-8 recurrence in fp32 (error < 1e-6 over <= 32 steps of 8 = 256 samples) */
            const double q2r = qr * qr - qi * qi, q2i = 2.0 * qr * qi;
            const double q4r = q2r * q2r - q2i * q2i, q4i = 2.0 * q2r * q2i;
            const double q8r = q4r * q4r - q4i * q4i, q8i = 2.0 * q4r * q4i;
            const double q16r = q8r * q8r - q8i * q8i, q16i = 2.0 * q8r * q8i;
            const double q32r = q16r * q16r - q16i * q16i, q32i = 2.0 * q16r * q16i;
            const double q64r = q32r * q32r - q32i * q32i, q64i = 2.0 * q32r * q32i;
            /* R_k(0) = s0^8 * q^(8*k + 28) */
            const double s2r = s0r * s0r - s0i * s0i, s2i = 2.0 * s0r * s0i;
            const double s4r = s2r * s2r - s2i * s2i, s4i = 2.0 * s2r * s2i;
            const double s8r = s4r * s4r - s4i * s4i, s8i = 2.0 * s4r * s4i;
            const double q12r = q8r * q4r - q8i * q4i, q12i = q8r * q4i + q8i * q4r;
            const double q28r = q16r * q12r - q16i * q12i, q28i = q16r * q12i + q16i * q12r;
            float r8r[8], r8i[8];
            double rkr = s8r * q28r - s8i * q28i, rki = s8r * q28i + s8i * q28r;
            for (int k = 0; k < 8; k++) {
                r8r[k] = (float)rkr;
                r8i[k] = (float)rki;
                double nr = rkr * q8r - rki * q8i;
                rki = rkr * q8i + rki * q8r;
                rkr = nr;
            }
            const float fq64r = (float)q64r, fq64i = (float)q64i;
            const vn_cf32 *ep = e_base + n_base;
            const int64_t jbase = j0 + r0 + m;
            int64_t k = 0;
#ifdef VN_PREP_AVX2
            const float *epf = (const float *)ep;
            __m256 vpr = _mm256_loadu_ps(p8r), vpi = _mm256_loadu_ps(p8i);
            __m256 vrr = _mm256_loadu_ps(r8r), vri = _mm256_loadu_ps(r8i);
            const __m256 vqr = _mm256_set1_ps(fq64r), vqi = _mm256_set1_ps(fq64i);
            const __m256 vaw = _mm256_set1_ps(aw), vbw = _mm256_set1_ps(bw);
            for (; k + 8 <= clen; k += 8) {
                __m256 z0 = _mm256_loadu_ps(epf + 2 * k);
                __m256 z1 = _mm256_loadu_ps(epf + 2 * k + 8);
                __m256 lo = _mm256_permute2f128_ps(z0, z1, 0x20);
                __m256 hi = _mm256_permute2f128_ps(z0, z1, 0x31);
                __m256 ar = _mm256_shuffle_ps(lo, hi, 0x88);
                __m256 ai = _mm256_shuffle_ps(lo, hi, 0xDD);
                __m256 zr = _mm256_fmsub_ps(ar, vpr, _mm256_mul_ps(ai, vpi));
                __m256 zi = _mm256_fmadd_ps(ar, vpi, _mm256_mul_ps(ai, vpr));
                const int64_t j = jbase + k;
                if (!merged) {
                    _mm256_storeu_ps(xr + j, zr);
                    _mm256_storeu_ps(xi + j, zi);
                } else if (X == 0) {
                    _mm256_storeu_ps(xr + j, _mm256_mul_ps(vaw, zr));
                    _mm256_storeu_ps(xi + j, _mm256_mul_ps(vaw, zi));
                    _mm256_storeu_ps(xr + stride + j, _mm256_mul_ps(vbw, zr));
                    _mm256_storeu_ps(xi + stride + j, _mm256_mul_ps(vbw, zi));
                } else {
                    _mm256_storeu_ps(xr + j, _mm256_fmadd_ps(vaw, zr, _mm256_loadu_ps(xr + j)));
                    _mm256_storeu_ps(xi + j, _mm256_fmadd_ps(vaw, zi, _mm256_loadu_ps(xi + j)));
                    _mm256_storeu_ps(xr + stride + j, _mm256_fmadd_ps(vbw, zr, _mm256_loadu_ps(xr + stride + j)));
                    _mm256_storeu_ps(xi + stride + j, _mm256_fmadd_ps(vbw, zi, _mm256_loadu_ps(xi + stride + j)));
                }
                if (k + 8 < clen) {
                    __m256 npr = _mm256_fmsub_ps(vpr, vrr, _mm256_mul_ps(vpi, vri));
                    vpi = _mm256_fmadd_ps(vpr, vri, _mm256_mul_ps(vpi, vrr));
                    vpr = npr;
                    __m256 nrr = _mm256_fmsub_ps(vrr, vqr, _mm256_mul_ps(vri, vqi));
                    vri = _mm256_fmadd_ps(vrr, vqi, _mm256_mul_ps(vri, vqr));
                    vrr = nrr;
                }
            }
            if (k < clen) {
                _mm256_storeu_ps(p8r, vpr);
                _mm256_storeu_ps(p8i, vpi);
            }
#else
            for (; k + 8 <= clen; k += 8) {
                for (int q = 0; q < 8; q++) {
                    float ar = ep[k + q].re, ai = ep[k + q].im;
                    float zr = ar * p8r[q] - ai * p8i[q];
                    float zi = ar * p8i[q] + ai * p8r[q];
                    const int64_t j = jbase + k + q;
                    if (!merged) {
                        xr[j] = zr; xi[j] = zi;
                    } else if (X == 0) {
                        xr[j] = aw * zr; xi[j] = aw * zi;
                        xr[stride + j] = bw * zr; xi[stride + j] = bw * zi;
                    } else {
                        xr[j] += aw * zr; xi[j] += aw * zi;
                        xr[stride + j] += bw * zr; xi[stride + j] += bw * zi;
                    }
                    if (k + 8 < clen) {
                        float npr = p8r[q] * r8r[q] - p8i[q] * r8i[q];
                        p8i[q] = p8r[q] * r8i[q] + p8i[q] * r8r[q];
                        p8r[q] = npr;
                        float nrr = r8r[q] * fq64r - r8i[q] * fq64i;
                        r8i[q] = r8r[q] * fq64i + r8i[q] * fq64r;
                        r8r[q] = nrr;
                    }
                }
            }
#endif
            for (int q = 0; k < clen; k++, q++) {
                float ar = ep[k].re, ai = ep[k].im;
                float zr = ar * p8r[q] - ai * p8i[q];
                float zi = ar * p8i[q] + ai * p8r[q];
                const int64_t j = jbase + k;
                if (!merged) {
                    xr[j] = zr; xi[j] = zi;
                } else if (X == 0) {
                    xr[j] = aw * zr; xi[j] = aw * zi;
                    xr[stride + j] = bw * zr; xi[stride + j] = bw * zi;
                } else {
                    xr[j] += aw * zr; xi[j] += aw * zi;
                    xr[stride + j] += bw * zr; xi[stride + j] += bw * zi;
                }
            }
            m += clen;
        } else {
            /* General nearest-sample carrier-exact fallback (short tail, slip, or non-unit-stride dx) */
            for (int64_t k = 0; k < clen; k++) {
                double uk = r0d + (double)(m + k);
                double tdet_nom = dt0_sft + (c1t + c2t * uk) * uk;
                double xk = tdet_nom * fsd;
                int64_t nk = (int64_t)llround(xk);
                float vr = 0.0f, vi = 0.0f;
                if (nk >= n_min && nk <= n_max) { vr = e_base[nk].re; vi = e_base[nk].im; }
                double td_act = (double)nk * inv_fsd;
                double t_ref = t0_minus_tref + (double)(j0 + r0 + m + k) * dt + (td_act - tdet_nom) * (1.0 + ddelay);
                double v = frac_prod(fa, td_act) - track_phase(fc, fd, fdd, t_ref);
                double ph = 2.0 * M_PI * (v - floor(v));
                float prf = (float)(gain * cos(ph)), pif = (float)(gain * sin(ph));
                float zr = vr * prf - vi * pif;
                float zi = vr * pif + vi * prf;
                const int64_t j = j0 + r0 + m + k;
                if (!merged) {
                    xr[j] = zr; xi[j] = zi;
                } else if (X == 0) {
                    xr[j] = aw * zr; xi[j] = aw * zi;
                    xr[stride + j] = bw * zr; xi[stride + j] = bw * zi;
                } else {
                    xr[j] += aw * zr; xi[j] += aw * zi;
                    xr[stride + j] += bw * zr; xi[stride + j] += bw * zi;
                }
            }
            m += clen;
        }
    }
    write_wrow_run(merged, X, j0 + r0, len, stride, aw, bw, wa2, wb2, wab, wrow);
}

/* ------------------------------------------------------------------------------------------------------------------
 * the pass
 * ---------------------------------------------------------------------------------------------------------------- */
#ifdef VN_HAVE_FFTW
/* Helper: IFFT one SFT `al` into `e_dst` (at offset PAD of piece buffer) for noise == VN_NOISE_KNOWN. */
static inline void prep_ifft_one_sft_known(const vn_data *d, const det_ctx *c, int X, int64_t al,
                                           const vn_cf32 *raw, const int32_t *rlo, const int32_t *rn,
                                           int32_t n_read, size_t nfft, int64_t n_pos, int64_t n_neg,
                                           int64_t n_zero_mid, double inv_sqrt_n, int fill_mode, uint64_t fill_seed,
                                           int use_sbailey, int sb_disjoint, int sR, int sC, size_t sb_cpad,
                                           const fftwf_complex *sb_tw, fftwf_plan plan, fftwf_plan plan1,
                                           fftwf_plan plan2, fftwf_complex *in, fftwf_complex *o, vn_cf32 *e_dst) {
    const vn_data_det *dd = c->dd;
    const int32_t off = rlo[al];
    (void)rn;
    const int64_t kfirst = c->k_c[al] - c->n_half + off;
    const vn_cf32 *X0 = d->source == VN_DATA_ARRAYS
                            ? dd->bins + (size_t)al * (size_t)dd->n_bins + (size_t)(kfirst - dd->k0)
                            : raw + (size_t)al * (size_t)n_read;
    const int64_t kc = c->k_c[al];
    const int64_t j_mid = kc - kfirst;
    int has_mask = 0;
    if (d->n_masks > 0) {
        const double f_lo_sft = (double)(kc - c->n_half) / c->T;
        const double f_hi_sft = (double)(kc + c->n_half) / c->T;
        for (int64_t m = 0; m < d->n_masks; m++) {
            const vn_line_mask *lm = &d->masks[m];
            if (lm->det != X || lm->f_hi < f_lo_sft || lm->f_lo > f_hi_sft) continue;
            if ((lm->t_lo == 0 && lm->t_hi == 0) ||
                (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo)) {
                has_mask = 1;
                break;
            }
        }
    }
    const int bailey_direct_scale = (use_sbailey && sb_disjoint && !has_mask);
    double bailey_sc_tot = 0.0;
    if (bailey_direct_scale) {
        double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
        bailey_sc_tot = inv_sqrt_n / sqrt(0.5 * c->T * s * s);
    } else {
        if (use_sbailey && n_zero_mid > 0)
            memset(in + n_pos, 0, sizeof(fftwf_complex) * (size_t)n_zero_mid);
        if (!has_mask) {
            double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
            double sc_tot = inv_sqrt_n / sqrt(0.5 * c->T * s * s);
            scale_cf32_fp64(X0 + j_mid, in, n_pos, sc_tot);
            scale_cf32_fp64(X0 + j_mid - n_neg, in + nfft - (size_t)n_neg, n_neg, sc_tot);
        } else {
            double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
            double s_alpha = 1.0 / sqrt(0.5 * c->T * s * s);
            for (int64_t dk = 0; dk <= c->n_half; dk++) {
                const int64_t k = kc + dk, j = j_mid + dk;
                int masked = 0;
                double fk = (double)k / c->T;
                for (int64_t m = 0; m < d->n_masks; m++) {
                    const vn_line_mask *lm = &d->masks[m];
                    if (lm->det != X || fk < lm->f_lo || fk > lm->f_hi) continue;
                    if ((lm->t_lo == 0 && lm->t_hi == 0) ||
                        (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo)) {
                        masked = 1;
                        break;
                    }
                }
                if (!masked) {
                    in[dk][0] = (float)((double)X0[j].re * s_alpha * inv_sqrt_n);
                    in[dk][1] = (float)((double)X0[j].im * s_alpha * inv_sqrt_n);
                } else if (fill_mode) {
                    vn_mf_value(fill_seed, X, dd->t_start[al], k, inv_sqrt_n, &in[dk][0], &in[dk][1]);
                } else {
                    in[dk][0] = 0.0f;
                    in[dk][1] = 0.0f;
                }
            }
            for (int64_t dk = -c->n_half; dk < 0; dk++) {
                const int64_t k = kc + dk, j = j_mid + dk;
                const size_t o_idx = nfft + (size_t)dk;
                int masked = 0;
                double fk = (double)k / c->T;
                for (int64_t m = 0; m < d->n_masks; m++) {
                    const vn_line_mask *lm = &d->masks[m];
                    if (lm->det != X || fk < lm->f_lo || fk > lm->f_hi) continue;
                    if ((lm->t_lo == 0 && lm->t_hi == 0) ||
                        (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo)) {
                        masked = 1;
                        break;
                    }
                }
                if (!masked) {
                    in[o_idx][0] = (float)((double)X0[j].re * s_alpha * inv_sqrt_n);
                    in[o_idx][1] = (float)((double)X0[j].im * s_alpha * inv_sqrt_n);
                } else if (fill_mode) {
                    vn_mf_value(fill_seed, X, dd->t_start[al], k, inv_sqrt_n, &in[o_idx][0], &in[o_idx][1]);
                } else {
                    in[o_idx][0] = 0.0f;
                    in[o_idx][1] = 0.0f;
                }
            }
        }
    }
    if (use_sbailey) {
        bailey_small_ifft_cf32(bailey_direct_scale ? (X0 + j_mid) : NULL,
                               bailey_direct_scale ? (X0 + j_mid - n_neg) : NULL,
                               bailey_sc_tot, n_pos, n_neg, in, e_dst,
                               bailey_direct_scale ? in : o, sb_tw, plan1, plan2, sR, sC, sb_cpad);
    } else {
        fftwf_execute_dft(plan, in, (fftwf_complex *)e_dst);
    }
}

/* Helper: stitch PAD margins of SFT `al` from contiguous neighbours (bep_prev / bep_next point to interior at +PAD). */
static inline void prep_stitch_one_sft(const det_ctx *c, const vn_data_det *dd, int64_t al, size_t nfft,
                                       vn_cf32 *ep, const vn_cf32 *bep_prev, const vn_cf32 *bep_next) {
    for (int side = 0; side < 2; side++) {
        int64_t be = side == 0 ? al - 1 : al + 1;
        const vn_cf32 *bep = side == 0 ? bep_prev : bep_next;
        int contig = bep != NULL && be >= 0 && be < c->n_sft &&
                     fabs(fabs(dd->t_start[be] - dd->t_start[al]) - c->T) < 1e-6;
        if (!contig) {
            size_t off0 = side == 0 ? 0 : (size_t)(nfft + PAD);
            memset(ep + off0, 0, sizeof(vn_cf32) * PAD);
            continue;
        }
        const int64_t dkc = c->k_c[be] - c->k_c[al];
        const size_t dst_off = side == 0 ? 0 : (size_t)(nfft + PAD);
        const size_t src_off = side == 0 ? (size_t)(nfft - PAD) : 0;
        if (dkc == 0) {
            memcpy(ep + dst_off, bep + src_off, sizeof(vn_cf32) * PAD);
        } else {
            const int64_t m0 = side == 0 ? -PAD : (int64_t)nfft;
            const double ph0 = 2.0 * M_PI * (double)((dkc * m0) % (int64_t)nfft) / (double)nfft;
            const double dph = 2.0 * M_PI * (double)(dkc % (int64_t)nfft) / (double)nfft;
            double cr = cos(ph0), ci = sin(ph0);
            const double sr = cos(dph), si = sin(dph);
            for (int64_t q = 0; q < PAD; q++) {
                double yr = bep[src_off + (size_t)q].re, yi = bep[src_off + (size_t)q].im;
                ep[dst_off + (size_t)q].re = (float)(yr * cr - yi * ci);
                ep[dst_off + (size_t)q].im = (float)(yr * ci + yi * cr);
                double ncr = cr * sr - ci * si;
                ci = cr * si + ci * sr;
                cr = ncr;
            }
        }
    }
}

static int prep_l3_chunk_enabled(void) {
    static int s_en = -1;
    if (s_en < 0) {
        const char *e = getenv("VERNIER_PREP_L3_CHUNK");
        int v = (e && e[0] && strcmp(e, "0") == 0) ? 0 : 1;
        __atomic_store_n(&s_en, v, __ATOMIC_RELAXED);
    }
    return __atomic_load_n(&s_en, __ATOMIC_RELAXED);
}
#endif

vn_status vn_prep_bandseries(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                             vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    if (vn_gpu_should_use_prep(spec)) {
        vn_status gst = vn_gpu_prep_bandseries(d, spec, box, tile, arena, out, cnt);
        if (gst != VN_ENOTIMPL) return gst;
    }
    return vn__prep_bandseries_opts(d, spec, box, tile, NULL, arena, out, cnt);
}

/* Prepare a band series covering the SSB interval [t_lo_gps, t_hi_gps] (clamped to the data's SSB span),
 * reading only the SFTs whose detector time overlaps the exact inverted interval [t_det_lo - pad, t_det_hi + pad]
 * needed by WLS resampling + PAD-sample piece stitching (exact; avoids IFFTing 2-3 unused neighbour SFTs per tile). */
vn_status vn_x_prep_bandseries_span(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                    const vn_tile_geom *tile, double t_lo_gps, double t_hi_gps,
                                    vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    return vn_x_prep_bandseries_span_mode(d, spec, box, tile, t_lo_gps, t_hi_gps, 0, arena, out, cnt);
}

/* SSB extent [min_X t0 + delay(t0), max_X t1 + delay(t1)] of the data (the output grid of vn_prep_bandseries). */
vn_status vn_x_data_ssb_span(const vn_data *d, double *tau_lo, double *tau_hi) {
    if (!d || d->n_det < 1) return VN_EINVAL;
    double lo = INFINITY, hi = -INFINITY;
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        if (dd->n_sft < 1 || !dd->t_start) return VN_EINVAL;
        const vn_gps_t t0 = dd->t_start[0], t1 = dd->t_start[dd->n_sft - 1] + dd->T_sft;
        if (!vn__timing_covers(&dd->timing, t0 - 600.0, t1 + 600.0)) return VN_EINVAL;
        double dl0, dl1;
        vn__timing_eval(&dd->timing, t0, &dl0, NULL, NULL, NULL);
        vn__timing_eval(&dd->timing, t1, &dl1, NULL, NULL, NULL);
        if (t0 + dl0 < lo) lo = t0 + dl0;
        if (t1 + dl1 > hi) hi = t1 + dl1;
    }
    *tau_lo = lo;
    *tau_hi = hi;
    return VN_OK;
}

/* SSB interval [*lo, *hi] for a base band series that must cover [w_lo, w_hi] (the plan's selected window
 * blocks, vn_x_plan_block_span): the union of that interval and the data's SSB span, as far as every detector's timing table covers it (+- 1200 s detector-time
 * margin for the delay and the resampler support); otherwise at most 600 s past the data's SSB span (the tables
 * always cover the data +- 600 s). */
vn_status vn_x_base_window_span(const vn_data *d, double w_lo, double w_hi, double *lo, double *hi) {
    double tau_lo, tau_hi;
    vn_status st = vn_x_data_ssb_span(d, &tau_lo, &tau_hi);
    if (st != VN_OK) return st;
    double a = w_lo < tau_lo ? w_lo : tau_lo, b = w_hi > tau_hi ? w_hi : tau_hi;
    int cov = 1;
    for (int X = 0; X < d->n_det; X++)
        if (!vn__timing_covers(&d->det[X].timing, a - 1200.0, b + 1200.0)) cov = 0;
    if (!cov) {
        if (a < tau_lo - 600.0) a = tau_lo - 600.0;
        if (b > tau_hi + 600.0) b = tau_hi + 600.0;
        if (b - a < w_hi - w_lo) {   /* off-centre blocks: the full +-600 s on both sides */
            a = tau_lo - 600.0;
            b = tau_hi + 600.0;
        }
    }
    *lo = a;
    *hi = b;
    return VN_OK;
}

/* mode 0: the SSB interval [t_lo_gps, t_hi_gps] clamped to the data's SSB span (above). mode 1 (the base
 * band series of a plan whose window the data's SSB span does not cover, vn_x_data_base_span): the grid covers
 * [t_lo_gps, t_hi_gps] exactly; samples outside the data are zero with zero weight (as in a gap). The caller limits
 * the extension to what the timing tables cover (vn_x_base_window_span). */
/* The SFT subset and output grid of vn_x_prep_bandseries_span_mode (shared with vn_x_bandseries_grid, so the
 * grid that vn_x_plan_segments reports is the one this function prepares). *any_overlap = 0: no detector overlaps the
 * span, the caller falls back to the full band series (vn_prep_bandseries). */
static vn_status span_grid(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                           double t_lo_gps, double t_hi_gps, int mode, vn_data *sub_out, int *any_overlap_out,
                           vn_prep_opts *opts_out) {
    vn_data sub = *d;
    sub.layout_sha_valid = 0;
    const double dt = 1.0 / (spec->fs_over_band * tile->band_hz);
    /* Maximum detector-time support needed past [t_det_lo, t_det_hi] for dt rounding + PAD=16 WLS/stitching samples. */
    double pad_s = (double)(PAD + 2) / tile->band_hz + 2.0 * dt + 2.0;
    if (pad_s > 600.0) pad_s = 600.0;
    int any_overlap = 0;
    double tau_lo = INFINITY, tau_hi = -INFINITY;
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        if (dd->n_sft < 1 || !dd->t_start) return VN_EINVAL;
        /* Invert tau(t_det) = t_det + delay(t_det) at the span endpoints (2 fixed-point steps -> < 1e-5 s error). */
        double cut_lo = t_lo_gps - 600.0, cut_hi = t_hi_gps + 600.0;
        if (vn__timing_covers(&dd->timing, t_lo_gps - 600.0, t_hi_gps + 600.0)) {
            double tdl = t_lo_gps, tdh = t_hi_gps, dl = 0.0;
            for (int it = 0; it < 2; it++) {
                vn__timing_eval(&dd->timing, tdl, &dl, NULL, NULL, NULL);
                tdl = t_lo_gps - dl;
                vn__timing_eval(&dd->timing, tdh, &dl, NULL, NULL, NULL);
                tdh = t_hi_gps - dl;
            }
            cut_lo = tdl - pad_s;
            cut_hi = tdh + pad_s;
        }
        /* Binary search for SFTs overlapping [cut_lo, cut_hi] (O(log n_sft)). */
        int64_t lo = 0, hi = dd->n_sft;
        while (lo < hi) {
            int64_t mid = lo + ((hi - lo) >> 1);
            if (dd->t_start[mid] + dd->T_sft <= cut_lo) lo = mid + 1;
            else hi = mid;
        }
        int64_t i0 = lo;
        lo = i0; hi = dd->n_sft;
        while (lo < hi) {
            int64_t mid = lo + ((hi - lo) >> 1);
            if (dd->t_start[mid] < cut_hi) lo = mid + 1;
            else hi = mid;
        }
        int64_t i1 = lo;
        if (i0 < i1) {
            any_overlap = 1;
        } else {
            /* Detector has no SFTs overlapping the target span: keep 1 nearest SFT so prep_impl sees valid metadata. */
            if (i0 >= dd->n_sft) i0 = dd->n_sft - 1;
            i1 = i0 + 1;
        }
        sub.det[X].n_sft = i1 - i0;
        sub.det[X].t_start = dd->t_start + i0;
        if (dd->sqrt_sn) sub.det[X].sqrt_sn = dd->sqrt_sn + i0;
        if (d->source == VN_DATA_ARRAYS) {
            sub.det[X].bins = dd->bins + (size_t)i0 * (size_t)dd->n_bins;
        } else {
            sub.det[X].ent = dd->ent + i0;
        }
        double ts0 = sub.det[X].t_start[0];
        double ts1 = sub.det[X].t_start[sub.det[X].n_sft - 1] + sub.det[X].T_sft;
        if (!vn__timing_covers(&sub.det[X].timing, ts0 - 600.0, ts1 + 600.0)) return VN_EINVAL;
        double dl0 = 0.0, dl1 = 0.0;
        vn__timing_eval(&sub.det[X].timing, ts0, &dl0, NULL, NULL, NULL);
        vn__timing_eval(&sub.det[X].timing, ts1, &dl1, NULL, NULL, NULL);
        double det_tau_lo = (i0 > 0) ? (ts0 + dl0 < t_lo_gps ? ts0 + dl0 : t_lo_gps) : (ts0 + dl0);
        double det_tau_hi = (i1 < dd->n_sft) ? (ts1 + dl1 > t_hi_gps ? ts1 + dl1 : t_hi_gps) : (ts1 + dl1);
        if (det_tau_lo < tau_lo) tau_lo = det_tau_lo;
        if (det_tau_hi > tau_hi) tau_hi = det_tau_hi;
    }
    *any_overlap_out = any_overlap;
    if (!any_overlap) return VN_OK;

    double want_lo = t_lo_gps > tau_lo ? t_lo_gps : tau_lo;
    double want_hi = t_hi_gps < tau_hi ? t_hi_gps : tau_hi;
    if (mode == 1) {
        want_lo = t_lo_gps;
        want_hi = t_hi_gps;
    }
    if (!(want_hi > want_lo)) {
        want_lo = tau_lo;
        want_hi = tau_hi;
    }
    const double tref = box->ref_time_gps;
    vn_prep_opts opts;
    memset(&opts, 0, sizeof opts);
    opts.flags = VN_PREP_OPT_T0 | VN_PREP_OPT_N;
    opts.t0_gps = tref + floor((want_lo - tref) / dt) * dt;
    opts.n_samp = (int64_t)ceil((want_hi - opts.t0_gps) / dt);
    if (opts.n_samp < 1) opts.n_samp = 1;
    *sub_out = sub;
    *opts_out = opts;
    return VN_OK;
}

vn_status vn_x_prep_bandseries_span_mode(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                         const vn_tile_geom *tile, double t_lo_gps, double t_hi_gps, int mode,
                                         vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    if (!d || !spec || !box || !tile || !arena || !out) return VN_EINVAL;
    if (!(t_hi_gps > t_lo_gps) || !(tile->band_hz > 0.0) || !(spec->fs_over_band >= 1.0)) return VN_EINVAL;
    vn_data sub;
    vn_prep_opts opts;
    int any_overlap = 0;
    vn_status st = span_grid(d, spec, box, tile, t_lo_gps, t_hi_gps, mode, &sub, &any_overlap, &opts);
    if (st != VN_OK) return st;
    if (!any_overlap) return vn_prep_bandseries(d, spec, box, tile, arena, out, cnt);
    if (vn_gpu_should_use_prep(spec)) {
        vn_status gst = vn_gpu_prep_bandseries_opts(
            &sub, spec, box, tile, (opts.flags & VN_PREP_OPT_T0) != 0, opts.t0_gps,
            (opts.flags & VN_PREP_OPT_N) != 0, opts.n_samp, arena, out, cnt);
        if (gst != VN_ENOTIMPL) return gst;
    }
    return vn__prep_bandseries_opts(&sub, spec, box, tile, &opts, arena, out, cnt);
}

/* Grid (t0, n_samp, dt) of the band series that vn_prep_bandseries (mode < 0) or
 * vn_x_prep_bandseries_span_mode (mode 0 / 1 on [t_lo_gps, t_hi_gps]) prepares, without preparing it. The span modes
 * share span_grid; the full-span grid repeats prep_impl's two lines (output grid: SSB span of the data, aligned to
 * refTime). tests/api/test_followup_segments.py checks it against prepared band series. */
vn_status vn_x_bandseries_grid(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                               int mode, double t_lo_gps, double t_hi_gps, double *t0_out, int64_t *n_samp_out,
                               double *dt_out) {
    if (!d || !spec || !box || !tile || !t0_out || !n_samp_out || !dt_out) return VN_EINVAL;
    if (!(tile->band_hz > 0.0) || !(spec->fs_over_band >= 1.0)) return VN_EINVAL;
    if (mode >= 0) {
        if (!(t_hi_gps > t_lo_gps)) return VN_EINVAL;
        vn_data sub;
        vn_prep_opts opts;
        int any_overlap = 0;
        vn_status st = span_grid(d, spec, box, tile, t_lo_gps, t_hi_gps, mode, &sub, &any_overlap, &opts);
        if (st != VN_OK) return st;
        if (any_overlap) {
            *t0_out = opts.t0_gps;
            *n_samp_out = opts.n_samp;
            *dt_out = 1.0 / (spec->fs_over_band * tile->band_hz);
            return VN_OK;
        }
    }
    const double tref = box->ref_time_gps;
    const double fs_out = spec->fs_over_band * tile->band_hz, dt = 1.0 / fs_out;
    double tau_lo = INFINITY, tau_hi = -INFINITY;
    for (int X = 0; X < d->n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        if (dd->n_sft < 1 || !dd->t_start) return VN_EINVAL;
        const vn_gps_t t0 = dd->t_start[0], t1 = dd->t_start[dd->n_sft - 1] + dd->T_sft;
        if (!vn__timing_covers(&dd->timing, t0 - 600.0, t1 + 600.0)) return VN_EINVAL;
        double dl0, dl1;
        vn__timing_eval(&dd->timing, t0, &dl0, NULL, NULL, NULL);
        vn__timing_eval(&dd->timing, t1, &dl1, NULL, NULL, NULL);
        if (t0 + dl0 < tau_lo) tau_lo = t0 + dl0;
        if (t1 + dl1 > tau_hi) tau_hi = t1 + dl1;
    }
    const vn_gps_t t0 = tref + floor((tau_lo - tref) / dt) * dt;
    const int64_t n_samp = (int64_t)floor((tau_hi - t0) / dt) + 1;
    if (n_samp < 1 || n_samp > (int64_t)1 << 34) return VN_EINVAL;
    *t0_out = t0;
    *n_samp_out = n_samp;
    *dt_out = dt;
    return VN_OK;
}

static vn_status prep_impl(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                           const vn_prep_opts *opts, vn_arena *arena, vn_bandseries *out, vn_counters *cnt);

/* The worker threads run with FTZ/DAZ (prec.h R3); the calling thread's MXCSR is restored on return, so that a
 * caller (e.g. Python) does not inherit flush-to-zero from the master thread of the parallel regions. */
vn_status vn__prep_bandseries_opts(const vn_data *d, const vn_prep_spec *spec, const vn_box *box,
                                   const vn_tile_geom *tile, const vn_prep_opts *opts, vn_arena *arena,
                                   vn_bandseries *out, vn_counters *cnt) {
    const unsigned int csr = vn_prec_save();
    vn_status st = prep_impl(d, spec, box, tile, opts, arena, out, cnt);
    vn_prec_restore(csr);
    return st;
}

static vn_status prep_impl(const vn_data *d, const vn_prep_spec *spec, const vn_box *box, const vn_tile_geom *tile,
                           const vn_prep_opts *opts, vn_arena *arena, vn_bandseries *out, vn_counters *cnt) {
    if (!d || !spec || !box || !tile || !arena || !out) return VN_EINVAL;
    memset(out, 0, sizeof *out);
#ifndef VN_HAVE_FFTW
    (void)cnt; (void)opts;
    return VN_EBACKEND;
#else
    const uint32_t oflags = opts ? opts->flags : 0;
    const int lal_mode = (oflags & VN_PREP_OPT_LAL_TIMING) != 0;
    /* Evaluate antenna pattern functions (a, b) at each SFT midpoint (matching LALSuite's JKS F-statistic convention;
     * continuous a(t), b(t) introduces ~0.6% systematic power offset and ~0.34 noise 2F rms vs LAL over 1800-s SFTs). */
    const int const_ab = 1;
    const int ntap = spec->taps == 0 ? 12 : spec->taps;
    if (ntap != 12 && ntap != 16) return VN_EINVAL;
    if (spec->resampler != VN_RESAMP_WLS && spec->resampler != VN_RESAMP_SINC_REF) return VN_EINVAL;
    if (spec->resampler_impl != 0 &&
        !(spec->resampler == VN_RESAMP_WLS && (spec->resampler_impl == 1 || spec->resampler_impl == 2)))
        return VN_ENOTIMPL;
    if (spec->dechirp != VN_DECHIRP_NONE && spec->dechirp != VN_DECHIRP_TILE_CENTRE) return VN_EINVAL;
    if (!(spec->fs_over_band >= 1.0) || !isfinite(spec->fs_over_band)) return VN_EINVAL;
    if (spec->mask_fill != VN_MASK_FILL_ZERO && spec->mask_fill != VN_MASK_FILL_NOISE) return VN_EINVAL;
    {
        const vn_status es = vn__mask_fill_env_check();
        if (es != VN_OK) return es;
    }
    if (!(tile->band_hz > 0) || !(tile->f_c > 0) || !isfinite(tile->f_c) || !isfinite(box->ref_time_gps))
        return VN_EINVAL;
    const int sinc_ref = (oflags & VN_PREP_OPT_LAL_BAND) ? 1 + (opts->lal_dterms > 0 ? opts->lal_dterms : 8)
                                                         : spec->resampler == VN_RESAMP_SINC_REF;
    const int zerofir = (!sinc_ref && !lal_mode && !(oflags & VN_PREP_OPT_REF_WLS) &&
                         ((oflags & VN_PREP_OPT_ZEROFIR) || spec->resampler_impl == 2));
    const int merged = spec->merge_detectors != 0;
    const vn_noise_kind noise = spec->noise;
    if (noise != VN_NOISE_KNOWN && noise != VN_NOISE_RUNNING_MEDIAN) return VN_EINVAL;
    if (noise == VN_NOISE_KNOWN)
        for (int X = 0; X < d->n_det; X++)
            if (!d->det[X].sqrt_sn && !(d->sqrt_sn_known[X] > 0)) return VN_EINVAL;
    const int32_t mwin = spec->median_bins > 0 ? (spec->median_bins | 1) : 101;
    const double tref = box->ref_time_gps;
    const double fc = tile->f_c;
    const double fd = spec->dechirp == VN_DECHIRP_TILE_CENTRE ? tile->fd_c : 0.0;
    const double fdd = spec->dechirp == VN_DECHIRP_TILE_CENTRE ? tile->fdd_c : 0.0;
    const double Wb = tile->band_hz;
    const double fs_out = spec->fs_over_band * Wb, dt = 1.0 / fs_out;
    const double fmax_frac = ntap == 12 ? FMAX12 : FMAX16;
    const int n_det = d->n_det;
    double t_ns0 = vn__now_ns();

    /* ---- output grid: SSB span of the data, aligned to refTime ---- */
    double tau_lo = INFINITY, tau_hi = -INFINITY;
    for (int X = 0; X < n_det; X++) {
        const vn_data_det *dd = &d->det[X];
        const vn_gps_t t0 = dd->t_start[0], t1 = dd->t_start[dd->n_sft - 1] + dd->T_sft;
        if (!vn__timing_covers(&dd->timing, t0 - 600.0, t1 + 600.0)) return VN_EINVAL;
        double dl0, dl1;
        vn__timing_eval(&dd->timing, t0, &dl0, NULL, NULL, NULL);
        vn__timing_eval(&dd->timing, t1, &dl1, NULL, NULL, NULL);
        if (t0 + dl0 < tau_lo) tau_lo = t0 + dl0;
        if (t1 + dl1 > tau_hi) tau_hi = t1 + dl1;
    }
    vn_gps_t t0 = (oflags & VN_PREP_OPT_T0) ? opts->t0_gps : tref + floor((tau_lo - tref) / dt) * dt;
    int64_t n_samp = (oflags & VN_PREP_OPT_N) ? opts->n_samp : (int64_t)floor((tau_hi - t0) / dt) + 1;
    if (n_samp < 1 || n_samp > (int64_t)1 << 34) return VN_EINVAL;
    const int64_t stride = VN_ROUND_UP(n_samp, VN_ROW_PAD_FLOATS);
    const int64_t n_words = (n_samp + 63) / 64;
    const int n_out_det = merged ? 1 : n_det;
    const int n_chan = merged ? 2 : 1;
    const int n_wrow = merged ? 3 : 2;

    /* ---- outputs (persist in the arena) ---- */
    const int want_fused = !sinc_ref && !lal_mode && !(oflags & VN_PREP_OPT_REF_WLS) &&
                           (spec->resampler_impl == 0 || zerofir);
    float *ore = (float *)vn_arena_alloc(arena, sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride, 0);
    float *oim = (float *)vn_arena_alloc(arena, sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride, 0);
    float *ow = (float *)vn_arena_alloc(arena, sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)stride, 0);
    uint64_t *ov = (uint64_t *)vn_arena_alloc(arena, sizeof(uint64_t) * (size_t)n_out_det * (size_t)n_words, 0);
    if (!ore || !oim || !ow || !ov) return VN_ENOMEM;
    int out_zeroed = 0;
    if (!want_fused) {
        memset(ore, 0, sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride);
        memset(oim, 0, sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride);
        memset(ow, 0, sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)stride);
        out_zeroed = 1;
    } else if (stride > n_samp) {
        /* Fused path overwrites every sample [0..n_samp); only zero the alignment padding tail [n_samp..stride). */
        const size_t tail_bytes = sizeof(float) * (size_t)(stride - n_samp);
        for (int r = 0; r < n_out_det * n_chan; r++) {
            memset(ore + (size_t)r * (size_t)stride + (size_t)n_samp, 0, tail_bytes);
            memset(oim + (size_t)r * (size_t)stride + (size_t)n_samp, 0, tail_bytes);
        }
        for (int r = 0; r < n_out_det * n_wrow; r++)
            memset(ow + (size_t)r * (size_t)stride + (size_t)n_samp, 0, tail_bytes);
    }
    memset(ov, 0, sizeof(uint64_t) * (size_t)n_out_det * (size_t)n_words);
    const size_t mark0 = vn_arena_mark(arena);
    vn_status st = VN_OK;
#define FAIL(s) do { st = (s); goto done; } while (0)

    /* ---- noise floors per SFT (fp64) and weights normalised over all SFTs of all detectors ---- */
    /* For known floors: S_alpha from sqrt_sn. For the running median the floor is per bin; the per-SFT weight is the
     * mean of 1/S over the core read bins, computed while building the pieces (pass 1 below), then normalised. */
    det_ctx C[VN_MAX_DET];
    memset(C, 0, sizeof C);
    double wsum = 0.0;
    int64_t wcount = 0;
    for (int X = 0; X < n_det; X++) {
        det_ctx *c = &C[X];
        const vn_data_det *dd = &d->det[X];
        c->dd = dd;
        c->tt = &dd->timing;
        c->n_sft = dd->n_sft;
        c->T = dd->T_sft;
        size_t ns = (size_t)c->n_sft;
        c->k_c = (int64_t *)vn_arena_alloc(arena, sizeof(int64_t) * ns, 0);
        c->t_mid = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->tau_mid = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->tdot = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->a_mid = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->b_mid = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        c->sqrtw = (double *)vn_arena_alloc(arena, sizeof(double) * ns, 0);
        if (!c->k_c || !c->t_mid || !c->tau_mid || !c->tdot || !c->a_mid || !c->b_mid || !c->sqrtw)
            FAIL(VN_ENOMEM);
        double umax = 0.0;
        for (int64_t al = 0; al < c->n_sft; al++) {
            double tm = dd->t_start[al] + 0.5 * c->T, dl, ddl, a, b;
            vn__timing_eval(c->tt, tm, &dl, &ddl, &a, &b);
            c->t_mid[al] = tm;
            c->tau_mid[al] = tm + dl;
            c->tdot[al] = 1.0 + ddl;
            c->a_mid[al] = a;
            c->b_mid[al] = b;
            double t = tm + dl - tref;
            double ftr = fc + fd * t + 0.5 * fdd * t * t, fdt = fd + fdd * t;
            c->k_c[al] = (oflags & VN_PREP_OPT_LAL_BAND) ? opts->lal_k_c : (int64_t)llround(ftr * (1.0 + ddl) * c->T);
            double u = 0.5 * Wb + 0.5 * fabs(fdt) * c->T + 0.5 / c->T + 1e-6 * fabs(ftr);
            if (u > umax) umax = u;
        }
        int32_t halo = spec->halo_hz >= 0 ? (int32_t)ceil(spec->halo_hz * c->T) : SUPPORT_BINS;
        c->n_half = (int32_t)ceil(umax * c->T) + halo;
        int64_t n_r = 2 * (int64_t)c->n_half + 1;
        if (zerofir) {
            c->n_fft = nice_zerofir_size(n_r, c->T * fs_out);
        } else {
            int64_t need = (int64_t)ceil(umax * c->T / fmax_frac);
            c->n_fft = nice_size(n_r > need ? n_r : need);
        }
        if (oflags & VN_PREP_OPT_LAL_BAND) {
            c->n_half = opts->lal_n_half;
            c->n_fft = 2 * (int64_t)c->n_half + 1;
        }
        c->n_ext = VN_ROUND_UP(c->n_fft + 2 * PAD, 8);
        for (int64_t al = 0; al < c->n_sft; al++) {
            if (c->k_c[al] - c->n_half < dd->k0 || c->k_c[al] + c->n_half >= dd->k0 + dd->n_bins) FAIL(VN_EINVAL);
            if (noise == VN_NOISE_KNOWN) {
                double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                c->sqrtw[al] = 1.0 / (s * s);   /* raw 1/S, normalised below */
                wsum += c->sqrtw[al];
                wcount++;
            }
        }
    }

    /* ---- determine whether fused Pass 2+3 applies (D == 1 for all detectors, WLS, !lal_mode) ---- */
    int any_decim = 0;
    int any_bailey = 0;
    size_t max_slot_cx = 0;
    size_t max_piece_cx = 0;
    int max_slots = 1;
    int nthr = 1;
#ifdef _OPENMP
    nthr = omp_get_max_threads();
#endif
    for (int X = 0; X < n_det; X++) {
        int64_t D = (int64_t)ceil(2.0 * ((double)C[X].n_half + 0.5) / C[X].T / fs_out - 1e-9);
        if (D > 1) any_decim = 1;
        int bN1 = 0, bN2 = 0, sR = 0, sC = 0;
        int use_b = bailey_factor(C[X].n_fft, &bN1, &bN2);
        int use_sb = !use_b && bailey_small_factor(C[X].n_fft, &sR, &sC);
        if (use_b) any_bailey = 1;
        size_t scx = VN_ROUND_UP((size_t)C[X].n_fft, 8);
        if (use_b) {
            size_t s1 = VN_ROUND_UP((size_t)bN1, 8) + 8;
            size_t s2 = VN_ROUND_UP((size_t)bN2, 8) + 8;
            size_t a1 = (size_t)bN2 * s1, a2 = (size_t)bN1 * s2;
            scx = a1 > a2 ? a1 : a2;
        } else if (use_sb) {
            size_t sc_pad = (size_t)sC + 8;
            size_t aw = (size_t)sR * sc_pad;
            if (aw > scx) scx = aw;
            int64_t np = (int64_t)C[X].n_half + 1, nn = (int64_t)C[X].n_half;
            int disj = ((int)((np - 1) / (int64_t)sC) < (nn > 0 ? (int)((C[X].n_fft - nn) / (int64_t)sC) : sR));
            if (noise != VN_NOISE_KNOWN || d->n_masks > 0 || !disj) any_bailey = 1;
        }
        if (scx > max_slot_cx) max_slot_cx = scx;
        int det_slots = (use_b && C[X].n_sft < nthr && nthr > 1)
                            ? 1
                            : (C[X].n_sft < nthr ? (int)C[X].n_sft : nthr);
        if (det_slots > max_slots) max_slots = det_slots;
        size_t pcx = (size_t)C[X].n_sft * (size_t)C[X].n_ext;
        if (pcx > max_piece_cx) max_piece_cx = pcx;
    }
    const int use_fused = want_fused && !any_decim;
    if (!use_fused && !out_zeroed) {
        memset(ore, 0, sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride);
        memset(oim, 0, sizeof(float) * (size_t)(n_out_det * n_chan) * (size_t)stride);
        memset(ow, 0, sizeof(float) * (size_t)(n_out_det * n_wrow) * (size_t)stride);
    }
    const vn_wls_row *wls_rows = NULL;
    const vn_wls_row512 *wls_rows512 = NULL;
    if (use_fused && !zerofir) {
        st = vn__wls_fast_table(ntap, fmax_frac, &wls_rows);
        if (st != VN_OK) goto done;
#if VN_PREP_AVX512
        if (ntap == 12 && vn_prep_avx512_enabled()) {
            st = vn__wls_fast_table_512(ntap, fmax_frac, &wls_rows512);
            if (st != VN_OK) goto done;
        }
#endif
    }

    /* When noise is known and fused Pass 2+3 is used, normalise weights and scale[] up front so detectors can be
     * processed one at a time, reusing a single (er, ei) buffer across detectors (2x lower peak memory, fewer page
     * faults, and er/ei stays cache-hot between Pass 1 and Pass 2+3). */
    const int stream_by_det = (noise == VN_NOISE_KNOWN && use_fused);
    if (stream_by_det) {
        if (!(wsum > 0) || wcount == 0) FAIL(VN_EINVAL);
        const double wmean = wsum / (double)wcount;
        for (int X = 0; X < n_det; X++) {
            for (int64_t al = 0; al < C[X].n_sft; al++) C[X].sqrtw[al] = sqrt(C[X].sqrtw[al] / wmean);
            double inv = 0.0;
            for (int64_t al = 0; al < C[X].n_sft; al++) {
                double q = d->det[X].sqrt_sn ? d->det[X].sqrt_sn[al] : d->sqrt_sn_known[X];
                inv += 1.0 / (q * q);
            }
            double Sref = (double)C[X].n_sft / inv;
            out->scale[X] = 1.0 / sqrt(0.5 * C[X].T * Sref);
        }
    }

    /* Super-block size for fused Pass 2+3: keep cubic Earth-rotation delay RMS phase error <= 5e-6 rad
     * (|R_3| <= 6.6e-17 * T_blk^3 s -> T_blk <= 270 * (1500 / fc)^(1/3) s, capped at 540 s / 32 words). */
    const double t_blk_max = fmin(540.0, 270.0 * cbrt(1500.0 / fmax(fabs(fc), 100.0)));
    int64_t blk_words = (int64_t)(t_blk_max / (64.0 * dt));
    if (blk_words < 1) blk_words = 1;
    if (blk_words > 32) blk_words = 32;

    /* Cacheless L2/L3-tiled fused Pass 1 + Stitch + Pass 2 (0-ULP bit-identical): when a single super-block is
     * strictly shorter than one SFT (< 0.95 T_sft), every super-block touches at most two adjacent SFTs, so
     * chunking Pass 1 + Stitch + Pass 2 in ~1.5 MiB L2/L3-resident windows eliminates the giant `shared_e` DRAM
     * allocation and round-trip with zero cross-tile state and zero O(total SFTs) work. */
    const int l3_en = prep_l3_chunk_enabled();
    int det_can_l3[VN_MAX_DET];
    int need_shared_e = 0;
    for (int X = 0; X < n_det; X++) {
        int tb1 = 0, tb2 = 0;
        det_can_l3[X] = (l3_en && stream_by_det && !zerofir && nthr == 1 && C[X].n_sft >= 4 &&
                         C[X].n_ext <= (1 << 18) && ((double)(blk_words * 64) * dt < 0.95 * C[X].T) &&
                         !bailey_factor(C[X].n_fft, &tb1, &tb2));
        if (stream_by_det && !det_can_l3[X]) need_shared_e = 1;
    }

    /* Allocate shared FFTW scratch buffers ONCE across all detectors to avoid repeated mmap/munmap page faults.
     * Non-Bailey 1D IFFTs write directly into the 64-byte-aligned interleaved piece buffer `c->e + al*n_ext + PAD`,
     * so `fout` is only needed when Bailey 4-step IFFT is active. */
    fftwf_complex *fin = (fftwf_complex *)vn_arena_alloc(arena, sizeof(fftwf_complex) * max_slot_cx * (size_t)max_slots, 0);
    fftwf_complex *fout = any_bailey
                              ? (fftwf_complex *)vn_arena_alloc(arena, sizeof(fftwf_complex) * max_slot_cx * (size_t)max_slots, 0)
                              : NULL;
    vn_cf32 *shared_e = need_shared_e ? (vn_cf32 *)vn_arena_alloc(arena, sizeof(vn_cf32) * max_piece_cx, 0) : NULL;
    if (!fin || (any_bailey && !fout) || (need_shared_e && !shared_e)) FAIL(VN_ENOMEM);

    /* ---- pass 1 (and fused pass 2+3 when stream_by_det) ---- */
    for (int X = 0; X < n_det; X++) {
        det_ctx *c = &C[X];
        const vn_data_det *dd = c->dd;
        const size_t ns = (size_t)c->n_sft, nfft = (size_t)c->n_fft;
        const int32_t mb = noise == VN_NOISE_RUNNING_MEDIAN ? mwin / 2 : 0;
        const int32_t n_read = 2 * (c->n_half + mb) + 1;
        if (stream_by_det) {
            c->e = det_can_l3[X] ? NULL : shared_e;
        } else {
            c->e = (vn_cf32 *)vn_arena_alloc(arena, sizeof(vn_cf32) * ns * (size_t)c->n_ext, 0);
        }
        const size_t mark_p1 = vn_arena_mark(arena);
        vn_cf32 *raw = d->source == VN_DATA_SFT_FILES
                           ? (vn_cf32 *)vn_arena_alloc(arena, sizeof(vn_cf32) * ns * (size_t)n_read, 0)
                           : NULL;
        int32_t *rlo = (int32_t *)vn_arena_alloc(arena, sizeof(int32_t) * ns, 0);
        int32_t *rn = (int32_t *)vn_arena_alloc(arena, sizeof(int32_t) * ns, 0);
        double *wk = noise == VN_NOISE_RUNNING_MEDIAN
                         ? (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)n_read * 3 * (size_t)nthr, 0)
                         : NULL;
        if ((!det_can_l3[X] && !c->e) || (d->source == VN_DATA_SFT_FILES && !raw) || !rlo || !rn ||
            (noise == VN_NOISE_RUNNING_MEDIAN && !wk))
            FAIL(VN_ENOMEM);
        /* read (serial: file I/O; zero-copy for VN_DATA_ARRAYS) */
        double tr0 = vn__now_ns();
        FILE *f = NULL;
        int32_t cur = -1;
        uint64_t bins_read = 0;
        for (int64_t al = 0; al < c->n_sft; al++) {
            int64_t klo = c->k_c[al] - c->n_half - mb, khi = c->k_c[al] + c->n_half + mb;
            if (klo < dd->k0) klo = dd->k0;
            if (khi > dd->k0 + dd->n_bins - 1) khi = dd->k0 + dd->n_bins - 1;
            rlo[al] = (int32_t)(klo - (c->k_c[al] - c->n_half - mb));
            rn[al] = (int32_t)(khi - klo + 1);
            if (d->source == VN_DATA_SFT_FILES) {
                vn_cf32 *dst = raw + (size_t)al * (size_t)n_read;
                const vn_sft_entry *e = &dd->ent[al];
                if (e->path != cur) {
                    if (f) fclose(f);
                    cur = e->path;
                    f = fopen(d->paths[cur], "rb");
                    if (!f) FAIL(VN_EIO);
                }
                st = vn__sft_read_bins(f, e, klo, rn[al], dst);
                if (st != VN_OK) { fclose(f); goto done; }
            }
            bins_read += (uint64_t)rn[al];
        }
        if (f) fclose(f);
        if (cnt) {
            vn_count(cnt, VN_U_SFT_BIN_READ, bins_read);
            cnt->ns[VN_P_SFT_READ] += vn__now_ns() - tr0;
        }
        /* Cached backward FFTW3f plan(s): 4-step Bailey cache-blocked IFFT for large (>= 262144) and medium
         * ([16384, 262144)) n_fft, else 1D. */
        int bN1 = 0, bN2 = 0, sR = 0, sC = 0;
        const int use_bailey = bailey_factor(c->n_fft, &bN1, &bN2);
        const int use_sbailey = !use_bailey && bailey_small_factor(c->n_fft, &sR, &sC);
        const size_t bs1 = use_bailey ? VN_ROUND_UP((size_t)bN1, 8) + 8 : 0;
        const size_t bs2 = use_bailey ? VN_ROUND_UP((size_t)bN2, 8) + 8 : 0;
        const size_t sb_cpad = use_sbailey ? (size_t)sC + 8 : 0;
        const int bailey_inner_omp = (use_bailey && c->n_sft < nthr && nthr > 1);
        const int al_thr = bailey_inner_omp ? 1 : (c->n_sft < nthr ? (int)c->n_sft : nthr);
        fftwf_plan plan = NULL, plan1 = NULL, plan2 = NULL;
        const fftwf_complex *sb_tw = NULL;
        int plan_cached = 0, plan1_cached = 0, plan2_cached = 0;
        if (use_bailey) {
            /* Out-of-place L1/L2 plans are 18-24% faster than in-place FFTW plans! */
            st = prep_fft_plan_get(bN1, 0, &plan1, &plan1_cached);
            if (st != VN_OK) goto done;
            st = prep_fft_plan_get(bN2, 0, &plan2, &plan2_cached);
            if (st != VN_OK) {
                if (!plan1_cached) { vn_x_fftw_lock(); fftwf_destroy_plan(plan1); vn_x_fftw_unlock(); }
                goto done;
            }
        } else if (use_sbailey) {
            st = prep_fft_plan_get(sR, 2, &plan1, &plan1_cached);
            if (st != VN_OK) goto done;
            st = prep_fft_plan_get(sC, 2, &plan2, &plan2_cached);
            if (st != VN_OK) {
                if (!plan1_cached) { vn_x_fftw_lock(); fftwf_destroy_plan(plan1); vn_x_fftw_unlock(); }
                goto done;
            }
            st = bailey_small_twiddle_get(sR, sC, &sb_tw);
            if (st != VN_OK) {
                vn_x_fftw_lock();
                if (!plan1_cached) fftwf_destroy_plan(plan1);
                if (!plan2_cached) fftwf_destroy_plan(plan2);
                vn_x_fftw_unlock();
                goto done;
            }
        } else {
            st = prep_fft_plan_get(c->n_fft, 0, &plan, &plan_cached);
            if (st != VN_OK) goto done;
        }
        double ts0 = vn__now_ns();
        const double inv_sqrt_n = 1.0 / sqrt((double)nfft);
        const double bias = noise == VN_NOISE_RUNNING_MEDIAN ? vn__rngmed_bias(mwin) : 1.0;
        const int64_t n_pos = (int64_t)c->n_half + 1;
        const int64_t n_neg = (int64_t)c->n_half;
        const int64_t n_zero_mid = (int64_t)nfft - n_pos - n_neg;
        const int b_rpos = use_bailey ? (int)((n_pos - 1) / bN2) : 0;
        const int b_rneg = use_bailey ? (n_neg > 0 ? (int)((nfft - (size_t)n_neg) / (size_t)bN2) : bN1) : 0;
        const int sb_disjoint = use_sbailey &&
                                ((int)((n_pos - 1) / (int64_t)sC) < (n_neg > 0 ? (int)(((int64_t)nfft - n_neg) / (int64_t)sC) : sR));
        /* Out-of-place 1D FFTW_PRESERVE_INPUT never modifies `in`, so zero the unused middle band ONCE per thread slot. */
        if (!use_bailey && !use_sbailey && n_zero_mid > 0) {
            for (int th = 0; th < al_thr; th++)
                memset(fin + max_slot_cx * (size_t)th + n_pos, 0, sizeof(fftwf_complex) * (size_t)n_zero_mid);
        }
        double wpart = 0.0;
        const int fill_mode = vn__mask_fill_active(d, spec);
        const uint64_t fill_seed = fill_mode ? spec->mask_fill_seed : 0;
        if (det_can_l3[X]) {
            const size_t piece_bytes = sizeof(vn_cf32) * (size_t)c->n_ext;
            int64_t k_chunk = (int64_t)((1536u * 1024u) / piece_bytes);
            if (k_chunk < 2) k_chunk = 2;
            if (k_chunk > 8) k_chunk = 8;
            if (k_chunk > c->n_sft) k_chunk = c->n_sft;
            vn_cf32 *chunk_e = (vn_cf32 *)vn_arena_alloc(arena, piece_bytes * (size_t)(k_chunk + 2), 0);
            if (!chunk_e) {
                if (use_sbailey) {
                    if (!plan1_cached || !plan2_cached) {
                        vn_x_fftw_lock();
                        if (!plan1_cached && plan1) fftwf_destroy_plan(plan1);
                        if (!plan2_cached && plan2) fftwf_destroy_plan(plan2);
                        vn_x_fftw_unlock();
                    }
                } else if (!plan_cached) {
                    vn_x_fftw_lock();
                    fftwf_destroy_plan(plan);
                    vn_x_fftw_unlock();
                }
                FAIL(VN_ENOMEM);
            }
            const double fs_det = (double)c->n_fft / c->T;
            const double gain = sqrt(fs_det / fs_out);
            const int od = merged ? 0 : X;
            float *xr = ore + (size_t)od * (size_t)n_chan * (size_t)stride;
            float *xi = oim + (size_t)od * (size_t)n_chan * (size_t)stride;
            float *wrow = ow + (size_t)od * (size_t)n_wrow * (size_t)stride;
            uint64_t *vb = ov + (size_t)od * (size_t)n_words;
            const int64_t n_sblk = (n_words + blk_words - 1) / blk_words;
            int64_t sb_cur = 0;
            int th_hint = -1;
            int64_t prev_last_slot = 0;
            double ns_ser = 0.0, ns_res = 0.0;
            vn_prec_thread_init();
            for (int64_t al0 = 0; al0 < c->n_sft; ) {
                int64_t count = c->n_sft - al0;
                if (count > k_chunk) count = k_chunk;
                const int64_t al1 = al0 + count;
                const int64_t sft_base = (al0 == 0) ? 0 : (al0 - 1);
                double tc0 = vn__now_ns();
                if (al0 > 0) {
                    /* Carry over stitched (al0 - 1) to slot 0 and already-IFFT'd (al0) to slot 1. */
                    memmove(chunk_e, chunk_e + (size_t)prev_last_slot * (size_t)c->n_ext, piece_bytes);
                    memmove(chunk_e + (size_t)c->n_ext,
                            chunk_e + (size_t)(prev_last_slot + 1) * (size_t)c->n_ext, piece_bytes);
                }
                const int64_t ifft_from = (al0 == 0) ? 0 : (al0 + 1);
                const int64_t ifft_to = (al1 < c->n_sft) ? (al1 + 1) : al1;
                for (int64_t al = ifft_from; al < ifft_to; al++) {
                    vn_cf32 *e_dst = chunk_e + (size_t)(al - sft_base) * (size_t)c->n_ext + PAD;
                    prep_ifft_one_sft_known(d, c, X, al, raw, rlo, rn, n_read, nfft, n_pos, n_neg, n_zero_mid,
                                            inv_sqrt_n, fill_mode, fill_seed, use_sbailey, sb_disjoint, sR, sC,
                                            sb_cpad, sb_tw, plan, plan1, plan2, fin, fout, e_dst);
                }
                for (int64_t al = al0; al < al1; al++) {
                    vn_cf32 *ep = chunk_e + (size_t)(al - sft_base) * (size_t)c->n_ext;
                    const vn_cf32 *bep_prev =
                        (al > 0) ? (chunk_e + (size_t)(al - 1 - sft_base) * (size_t)c->n_ext + PAD) : NULL;
                    const vn_cf32 *bep_next =
                        (al + 1 < c->n_sft) ? (chunk_e + (size_t)(al + 1 - sft_base) * (size_t)c->n_ext + PAD) : NULL;
                    prep_stitch_one_sft(c, dd, al, nfft, ep, bep_prev, bep_next);
                }
                double tc1 = vn__now_ns();
                ns_ser += tc1 - tc0;
                const double t_stop = (al1 < c->n_sft) ? dd->t_start[al1] : INFINITY;
                while (sb_cur < n_sblk) {
                    const int64_t w0 = sb_cur * blk_words;
                    const int64_t j0 = w0 * 64;
                    const int64_t sb_max = blk_words * 64;
                    const int64_t nb = (j0 + sb_max <= n_samp) ? sb_max : (n_samp - j0);
                    const double h2 = 0.5 * (double)nb;
                    double tq0 = t0 + (double)j0 * dt;
                    double tq1 = tq0 + h2 * dt;
                    double dl[3], ddl0 = 0.0;
                    dl[0] = timing_delay_start(c->tt, tq0, &ddl0);
                    double inv_tdot = 1.0 / (1.0 + ddl0);
                    double te0 = tq0 - dl[0];
                    dl[1] = timing_delay_1step(c->tt, te0 + h2 * dt * inv_tdot);
                    dl[2] = timing_delay_1step(c->tt, (tq1 - dl[1]) + h2 * dt * inv_tdot);
                    const double c2t = -(dl[2] - 2.0 * dl[1] + dl[0]) / (2.0 * h2 * h2);
                    const double c1t = dt - (dl[1] - dl[0]) / h2 - c2t * h2;
                    const double tend_u = (double)(nb - 1);
                    const double te_end = te0 + (c1t + c2t * tend_u) * tend_u;
                    if (te_end >= t_stop) break;
                    const int a0 = sft_index(c, te0, th_hint);
                    if (a0 >= 0) th_hint = a0;
                    const int a1 = sft_index(c, te_end, th_hint);
                    if (a1 >= 0) th_hint = a1;
                    if (a0 >= 0 && a1 == a0 && te_end < dd->t_start[a0] + c->T) {
                        const vn_cf32 *ep = chunk_e + (size_t)((int64_t)a0 - sft_base) * (size_t)c->n_ext;
                        resamp_run_wls_fused_eptr(ep, c, a0, ntap, wls_rows, wls_rows512, dl[0], c1t, c2t,
                                                  t0, dt, tref, fc, fd, fdd, fs_det, gain,
                                                  j0, 0, nb, merged, X, stride, xr, xi, wrow);
                        set_valid_bits(vb, j0, j0 + nb);
                    } else {
                        int hint = a0;
                        int64_t r0 = 0;
                        while (r0 < nb) {
                            double u0 = (double)r0;
                            double td0 = te0 + (c1t + c2t * u0) * u0;
                            int al = sft_index(c, td0, hint);
                            if (al >= 0) hint = al;
                            int64_t r1 = r0 + 1;
                            if (al >= 0) {
                                const double t_end_sft = dd->t_start[al] + c->T;
                                r1 = first_r_reaching(te0, c1t, c2t, r1, nb, t_end_sft);
                                int64_t rlen = r1 - r0;
                                const vn_cf32 *ep = chunk_e + (size_t)((int64_t)al - sft_base) * (size_t)c->n_ext;
                                resamp_run_wls_fused_eptr(ep, c, al, ntap, wls_rows, wls_rows512, dl[0], c1t, c2t,
                                                          t0, dt, tref, fc, fd, fdd, fs_det, gain,
                                                          j0, r0, rlen, merged, X, stride, xr, xi, wrow);
                                set_valid_bits(vb, j0 + r0, j0 + r1);
                            } else {
                                const int64_t nx = sft_next_after(c, td0);
                                r1 = nx < c->n_sft ? first_r_reaching(te0, c1t, c2t, r1, nb, dd->t_start[nx]) : nb;
                                zero_gap_run(merged, X, j0 + r0, r1 - r0, stride, xr, xi, wrow);
                            }
                            r0 = r1;
                        }
                    }
                    sb_cur++;
                }
                ns_res += vn__now_ns() - tc1;
                prev_last_slot = (al0 == 0) ? (count - 1) : count;
                al0 = al1;
            }
            if (use_sbailey) {
                if (!plan1_cached || !plan2_cached) {
                    vn_x_fftw_lock();
                    if (!plan1_cached && plan1) fftwf_destroy_plan(plan1);
                    if (!plan2_cached && plan2) fftwf_destroy_plan(plan2);
                    vn_x_fftw_unlock();
                }
            } else if (!plan_cached) {
                vn_x_fftw_lock();
                fftwf_destroy_plan(plan);
                vn_x_fftw_unlock();
            }
            vn_arena_release(arena, mark_p1);
            if (cnt) {
                vn_count(cnt, VN_U_SERIES_IN, (uint64_t)c->n_sft * (uint64_t)nfft);
                cnt->ns[VN_P_SERIES] += ns_ser;
                vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_samp);
                vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)n_samp);
                vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)n_samp / spec->fs_over_band));
                cnt->ns[VN_P_RESAMPLE] += ns_res;
            }
            continue;
        }
#pragma omp parallel for num_threads(al_thr) schedule(static) reduction(+ : wpart) if (al_thr > 1)
        for (int64_t al = 0; al < c->n_sft; al++) {
            int th = 0;
#ifdef _OPENMP
            th = al_thr > 1 ? omp_get_thread_num() : 0;
#endif
            vn_prec_thread_init();
            fftwf_complex *in = fin + max_slot_cx * (size_t)th;
            fftwf_complex *o = fout ? (fout + max_slot_cx * (size_t)th) : NULL;
            const int32_t off = rlo[al], nr = rn[al];
            const int64_t kfirst = c->k_c[al] - c->n_half - mb + off;
            const vn_cf32 *X0 = d->source == VN_DATA_ARRAYS
                                    ? dd->bins + (size_t)al * (size_t)dd->n_bins + (size_t)(kfirst - dd->k0)
                                    : raw + (size_t)al * (size_t)n_read;
            const int64_t kc = c->k_c[al];
            const int64_t j_mid = kc - kfirst;
            int has_mask = 0;
            if (d->n_masks > 0) {
                const double f_lo_sft = (double)(kc - c->n_half) / c->T;
                const double f_hi_sft = (double)(kc + c->n_half) / c->T;
                for (int64_t m = 0; m < d->n_masks; m++) {
                    const vn_line_mask *lm = &d->masks[m];
                    if (lm->det != X || lm->f_hi < f_lo_sft || lm->f_lo > f_hi_sft) continue;
                    if ((lm->t_lo == 0 && lm->t_hi == 0) ||
                        (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo)) {
                        has_mask = 1;
                        break;
                    }
                }
            }
            const int bailey_direct_scale = ((use_bailey || (use_sbailey && sb_disjoint)) &&
                                             noise == VN_NOISE_KNOWN && !has_mask);
            double bailey_sc_tot = 0.0;
            if (bailey_direct_scale) {
                double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                bailey_sc_tot = inv_sqrt_n / sqrt(0.5 * c->T * s * s);
            } else {
                if (use_bailey && n_zero_mid > 0) {
                    if (b_rpos + 1 < b_rneg) {
                        size_t pos_end = (size_t)(b_rpos + 1) * (size_t)bN2;
                        if (pos_end > (size_t)n_pos)
                            memset(in + n_pos, 0, sizeof(fftwf_complex) * (pos_end - (size_t)n_pos));
                        if (b_rneg < bN1) {
                            size_t neg_start = (size_t)b_rneg * (size_t)bN2;
                            size_t neg_k0 = nfft - (size_t)n_neg;
                            if (neg_k0 > neg_start)
                                memset(in + neg_start, 0, sizeof(fftwf_complex) * (neg_k0 - neg_start));
                        }
                    } else {
                        memset(in + n_pos, 0, sizeof(fftwf_complex) * (size_t)n_zero_mid);
                    }
                } else if (use_sbailey && n_zero_mid > 0) {
                    memset(in + n_pos, 0, sizeof(fftwf_complex) * (size_t)n_zero_mid);
                }
                if (noise == VN_NOISE_KNOWN && !has_mask) {
                    double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                    double sc_tot = inv_sqrt_n / sqrt(0.5 * c->T * s * s);
                    scale_cf32_fp64(X0 + j_mid, in, n_pos, sc_tot);
                    scale_cf32_fp64(X0 + j_mid - n_neg, in + nfft - (size_t)n_neg, n_neg, sc_tot);
                } else {
                double *med = NULL;
                double s_alpha = 0.0;
                double rm_div = bias;
                if (noise == VN_NOISE_RUNNING_MEDIAN) {
                    double *p2 = wk + (size_t)n_read * 3 * (size_t)th;
                    med = p2 + n_read;
                    double *work = med + n_read;
                    for (int32_t j = 0; j < nr; j++)
                        p2[j] = (double)X0[j].re * X0[j].re + (double)X0[j].im * X0[j].im;
                    rm_div = vn__rm_floor(p2, nr, mwin, spec->median_bias, 2 * (int64_t)c->n_half + 1, med, work);
                } else {
                    double s = dd->sqrt_sn ? dd->sqrt_sn[al] : d->sqrt_sn_known[X];
                    s_alpha = 1.0 / sqrt(0.5 * c->T * s * s);
                }
                double inv_s_sum = 0.0;
                for (int64_t dk = 0; dk <= c->n_half; dk++) {
                    const int64_t k = kc + dk, j = j_mid + dk;
                    double sc = s_alpha;
                    if (noise == VN_NOISE_RUNNING_MEDIAN) {
                        double e2 = med[j] / rm_div;
                        sc = e2 > 0 ? 1.0 / sqrt(e2) : 0.0;
                        inv_s_sum += e2 > 0 ? 0.5 * c->T / e2 : 0.0;
                    }
                    int masked = 0;
                    if (has_mask) {
                        double fk = (double)k / c->T;
                        for (int64_t m = 0; m < d->n_masks; m++) {
                            const vn_line_mask *lm = &d->masks[m];
                            if (lm->det != X || fk < lm->f_lo || fk > lm->f_hi) continue;
                            if ((lm->t_lo == 0 && lm->t_hi == 0) ||
                                (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo)) {
                                masked = 1;
                                break;
                            }
                        }
                    }
                    if (!masked) {
                        in[dk][0] = (float)((double)X0[j].re * sc * inv_sqrt_n);
                        in[dk][1] = (float)((double)X0[j].im * sc * inv_sqrt_n);
                    } else if (fill_mode) {
                        vn_mf_value(fill_seed, X, dd->t_start[al], k, inv_sqrt_n, &in[dk][0], &in[dk][1]);
                    } else {
                        in[dk][0] = 0.0f;
                        in[dk][1] = 0.0f;
                    }
                }
                for (int64_t dk = -c->n_half; dk < 0; dk++) {
                    const int64_t k = kc + dk, j = j_mid + dk;
                    const size_t o_idx = nfft + (size_t)dk;
                    double sc = s_alpha;
                    if (noise == VN_NOISE_RUNNING_MEDIAN) {
                        double e2 = med[j] / rm_div;
                        sc = e2 > 0 ? 1.0 / sqrt(e2) : 0.0;
                        inv_s_sum += e2 > 0 ? 0.5 * c->T / e2 : 0.0;
                    }
                    int masked = 0;
                    if (has_mask) {
                        double fk = (double)k / c->T;
                        for (int64_t m = 0; m < d->n_masks; m++) {
                            const vn_line_mask *lm = &d->masks[m];
                            if (lm->det != X || fk < lm->f_lo || fk > lm->f_hi) continue;
                            if ((lm->t_lo == 0 && lm->t_hi == 0) ||
                                (dd->t_start[al] < lm->t_hi && dd->t_start[al] + c->T > lm->t_lo)) {
                                masked = 1;
                                break;
                            }
                        }
                    }
                    if (!masked) {
                        in[o_idx][0] = (float)((double)X0[j].re * sc * inv_sqrt_n);
                        in[o_idx][1] = (float)((double)X0[j].im * sc * inv_sqrt_n);
                    } else if (fill_mode) {
                        vn_mf_value(fill_seed, X, dd->t_start[al], k, inv_sqrt_n, &in[o_idx][0], &in[o_idx][1]);
                    } else {
                        in[o_idx][0] = 0.0f;
                        in[o_idx][1] = 0.0f;
                    }
                }
                if (noise == VN_NOISE_RUNNING_MEDIAN) {
                    c->sqrtw[al] = inv_s_sum / (double)(2 * c->n_half + 1);
                    wpart += c->sqrtw[al];
                }
                }
            }
            vn_cf32 *e_dst = c->e + (size_t)al * (size_t)c->n_ext + PAD;
            if (use_bailey) {
                bailey_ifft_cf32(in, o, bailey_direct_scale ? (X0 + j_mid) : NULL,
                                 bailey_direct_scale ? (X0 + j_mid - n_neg) : NULL,
                                 bailey_sc_tot, n_pos, n_neg, e_dst,
                                 plan1, plan2, bN1, bN2, bs1, bs2, b_rpos, b_rneg, bailey_inner_omp, nthr);
            } else if (use_sbailey) {
                bailey_small_ifft_cf32(bailey_direct_scale ? (X0 + j_mid) : NULL,
                                       bailey_direct_scale ? (X0 + j_mid - n_neg) : NULL,
                                       bailey_sc_tot, n_pos, n_neg, in, e_dst,
                                       bailey_direct_scale ? in : o, sb_tw, plan1, plan2, sR, sC, sb_cpad);
            } else {
                fftwf_execute_dft(plan, in, (fftwf_complex *)e_dst);
            }
        }
        if (noise == VN_NOISE_RUNNING_MEDIAN) { wsum += wpart; wcount += c->n_sft; }
        if (use_bailey || use_sbailey) {
            if (!plan1_cached || !plan2_cached) {
                vn_x_fftw_lock();
                if (!plan1_cached && plan1) fftwf_destroy_plan(plan1);
                if (!plan2_cached && plan2) fftwf_destroy_plan(plan2);
                vn_x_fftw_unlock();
            }
        } else if (!plan_cached) {
            vn_x_fftw_lock();
            fftwf_destroy_plan(plan);
            vn_x_fftw_unlock();
        }
        /* Stitch only the PAD margin samples on each side directly from contiguous neighbours (no pre/pim copy). */
#pragma omp parallel for schedule(static)
        for (int64_t al = 0; al < c->n_sft; al++) {
            vn_cf32 *ep = c->e + (size_t)al * (size_t)c->n_ext;
            for (int side = 0; side < 2; side++) {
                int64_t be = side == 0 ? al - 1 : al + 1;
                int contig = be >= 0 && be < c->n_sft &&
                             fabs(fabs(dd->t_start[be] - dd->t_start[al]) - c->T) < 1e-6;
                if (!contig) {
                    size_t off0 = side == 0 ? 0 : (size_t)(nfft + PAD);
                    memset(ep + off0, 0, sizeof(vn_cf32) * PAD);
                    continue;
                }
                const vn_cf32 *bep = c->e + (size_t)be * (size_t)c->n_ext + PAD;
                const int64_t dkc = c->k_c[be] - c->k_c[al];
                const size_t dst_off = side == 0 ? 0 : (size_t)(nfft + PAD);
                const size_t src_off = side == 0 ? (size_t)(nfft - PAD) : 0;
                if (dkc == 0) {
                    memcpy(ep + dst_off, bep + src_off, sizeof(vn_cf32) * PAD);
                } else {
                    const int64_t m0 = side == 0 ? -PAD : (int64_t)nfft;
                    const double ph0 = 2.0 * M_PI * (double)((dkc * m0) % (int64_t)nfft) / (double)nfft;
                    const double dph = 2.0 * M_PI * (double)(dkc % (int64_t)nfft) / (double)nfft;
                    double cr = cos(ph0), ci = sin(ph0);
                    const double sr = cos(dph), si = sin(dph);
                    for (int64_t q = 0; q < PAD; q++) {
                        double yr = bep[src_off + (size_t)q].re, yi = bep[src_off + (size_t)q].im;
                        ep[dst_off + (size_t)q].re = (float)(yr * cr - yi * ci);
                        ep[dst_off + (size_t)q].im = (float)(yr * ci + yi * cr);
                        double ncr = cr * sr - ci * si;
                        ci = cr * si + ci * sr;
                        cr = ncr;
                    }
                }
            }
        }
        vn_arena_release(arena, mark_p1);
        if (cnt) {
            vn_count(cnt, VN_U_SERIES_IN, (uint64_t)c->n_sft * (uint64_t)nfft);
            cnt->ns[VN_P_SERIES] += vn__now_ns() - ts0;
        }
        if (stream_by_det) {
            const double fs_det = (double)c->n_fft / c->T;
            const double gain = sqrt(fs_det / fs_out);
            const int od = merged ? 0 : X;
            float *xr = ore + (size_t)od * (size_t)n_chan * (size_t)stride;
            float *xi = oim + (size_t)od * (size_t)n_chan * (size_t)stride;
            float *wrow = ow + (size_t)od * (size_t)n_wrow * (size_t)stride;
            uint64_t *vb = ov + (size_t)od * (size_t)n_words;
            const int64_t n_sblk = (n_words + blk_words - 1) / blk_words;
            double tr2 = vn__now_ns();
#pragma omp parallel
            {
                vn_prec_thread_init();
                int th_hint = -1;
#pragma omp for schedule(static)
                for (int64_t sb = 0; sb < n_sblk; sb++) {
                    const int64_t w0 = sb * blk_words;
                    const int64_t j0 = w0 * 64;
                    const int64_t sb_max = blk_words * 64;
                    const int64_t nb = (j0 + sb_max <= n_samp) ? sb_max : (n_samp - j0);
                    const double h2 = 0.5 * (double)nb;
                    double tq0 = t0 + (double)j0 * dt;
                    double tq1 = tq0 + h2 * dt;
                    double dl[3], ddl0 = 0.0;
                    dl[0] = timing_delay_start(c->tt, tq0, &ddl0);
                    double inv_tdot = 1.0 / (1.0 + ddl0);
                    double te0 = tq0 - dl[0];
                    dl[1] = timing_delay_1step(c->tt, te0 + h2 * dt * inv_tdot);
                    dl[2] = timing_delay_1step(c->tt, (tq1 - dl[1]) + h2 * dt * inv_tdot);
                    const double c2t = -(dl[2] - 2.0 * dl[1] + dl[0]) / (2.0 * h2 * h2);
                    const double c1t = dt - (dl[1] - dl[0]) / h2 - c2t * h2;
                    const double tend_u = (double)(nb - 1);
                    const double te_end = te0 + (c1t + c2t * tend_u) * tend_u;
                    const int a0 = sft_index(c, te0, th_hint);
                    if (a0 >= 0) th_hint = a0;
                    const int a1 = sft_index(c, te_end, th_hint);
                    if (a1 >= 0) th_hint = a1;
                    if (a0 >= 0 && a1 == a0 && te_end < c->dd->t_start[a0] + c->T) {
                        if (zerofir)
                            resamp_run_zerofir_fused(c, a0, dl[0], c1t, c2t, t0, dt, tref, fc, fd, fdd,
                                                     fs_det, gain, j0, 0, nb, merged, X, stride, xr, xi, wrow);
                        else
                            resamp_run_wls_fused(c, a0, ntap, wls_rows, wls_rows512, dl[0], c1t, c2t,
                                                 t0, dt, tref, fc, fd, fdd, fs_det, gain,
                                                 j0, 0, nb, merged, X, stride, xr, xi, wrow);
                        set_valid_bits(vb, j0, j0 + nb);
                    } else {
                        int hint = a0;
                        int64_t r0 = 0;
                        while (r0 < nb) {
                            double u0 = (double)r0;
                            double td0 = te0 + (c1t + c2t * u0) * u0;
                            int al = sft_index(c, td0, hint);
                            if (al >= 0) hint = al;
                            int64_t r1 = r0 + 1;
                            if (al >= 0) {
                                const double t_end_sft = c->dd->t_start[al] + c->T;
                                r1 = first_r_reaching(te0, c1t, c2t, r1, nb, t_end_sft);
                                int64_t rlen = r1 - r0;
                                if (zerofir)
                                    resamp_run_zerofir_fused(c, al, dl[0], c1t, c2t, t0, dt, tref, fc, fd, fdd,
                                                             fs_det, gain, j0, r0, rlen, merged, X, stride, xr, xi, wrow);
                                else
                                    resamp_run_wls_fused(c, al, ntap, wls_rows, wls_rows512, dl[0], c1t, c2t,
                                                         t0, dt, tref, fc, fd, fdd, fs_det, gain,
                                                         j0, r0, rlen, merged, X, stride, xr, xi, wrow);
                                set_valid_bits(vb, j0 + r0, j0 + r1);
                            } else {
                                {
                                    const int64_t nx = sft_next_after(c, td0);
                                    r1 = nx < c->n_sft ? first_r_reaching(te0, c1t, c2t, r1, nb, c->dd->t_start[nx]) : nb;
                                }
                                zero_gap_run(merged, X, j0 + r0, r1 - r0, stride, xr, xi, wrow);
                            }
                            r0 = r1;
                        }
                    }
                }
            }
            if (cnt) {
                vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_samp);
                vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)n_samp);
                vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)n_samp / spec->fs_over_band));
                cnt->ns[VN_P_RESAMPLE] += vn__now_ns() - tr2;
            }
        }
    }
    if (!stream_by_det) {
        if (!(wsum > 0) || wcount == 0) FAIL(VN_EINVAL);
        const double wmean = wsum / (double)wcount;
        for (int X = 0; X < n_det; X++)
            for (int64_t al = 0; al < C[X].n_sft; al++) C[X].sqrtw[al] = sqrt(C[X].sqrtw[al] / wmean);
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
    }

    /* ---- pass 2: resample (when not already streamed by detector above) ---- */
    if (!stream_by_det) {
        float *wls = NULL;
        size_t mark1 = vn_arena_mark(arena);
        for (int X = 0; X < n_det; X++) {
            det_ctx *c = &C[X];
            const double fs_det = (double)c->n_fft / c->T;
            const double gain = sqrt(fs_det / fs_out);
            const int od = merged ? 0 : X;
            float *xr = ore + (size_t)od * (size_t)n_chan * (size_t)stride;
            float *xi = oim + (size_t)od * (size_t)n_chan * (size_t)stride;
            float *wrow = ow + (size_t)od * (size_t)n_wrow * (size_t)stride;
            uint64_t *vb = ov + (size_t)od * (size_t)n_words;

            if (use_fused) {
                const int64_t n_sblk = (n_words + blk_words - 1) / blk_words;
                double tr0 = vn__now_ns();
#pragma omp parallel
                {
                    vn_prec_thread_init();
                    int th_hint = -1;
#pragma omp for schedule(static)
                    for (int64_t sb = 0; sb < n_sblk; sb++) {
                        const int64_t w0 = sb * blk_words;
                        const int64_t j0 = w0 * 64;
                        const int64_t sb_max = blk_words * 64;
                        const int64_t nb = (j0 + sb_max <= n_samp) ? sb_max : (n_samp - j0);
                        const double h2 = 0.5 * (double)nb;
                        double tq0 = t0 + (double)j0 * dt;
                        double tq1 = tq0 + h2 * dt;
                        double dl[3], ddl0 = 0.0;
                        dl[0] = timing_delay_start(c->tt, tq0, &ddl0);
                        double inv_tdot = 1.0 / (1.0 + ddl0);
                        double te0 = tq0 - dl[0];
                        dl[1] = timing_delay_1step(c->tt, te0 + h2 * dt * inv_tdot);
                        dl[2] = timing_delay_1step(c->tt, (tq1 - dl[1]) + h2 * dt * inv_tdot);
                        const double c2t = -(dl[2] - 2.0 * dl[1] + dl[0]) / (2.0 * h2 * h2);
                        const double c1t = dt - (dl[1] - dl[0]) / h2 - c2t * h2;
                        const double tend_u = (double)(nb - 1);
                        const double te_end = te0 + (c1t + c2t * tend_u) * tend_u;
                        const int a0 = sft_index(c, te0, th_hint);
                        if (a0 >= 0) th_hint = a0;
                        const int a1 = sft_index(c, te_end, th_hint);
                        if (a1 >= 0) th_hint = a1;
                        if (a0 >= 0 && a1 == a0 && te_end < c->dd->t_start[a0] + c->T) {
                            if (zerofir)
                                resamp_run_zerofir_fused(c, a0, dl[0], c1t, c2t, t0, dt, tref, fc, fd, fdd,
                                                         fs_det, gain, j0, 0, nb, merged, X, stride, xr, xi, wrow);
                            else
                                resamp_run_wls_fused(c, a0, ntap, wls_rows, wls_rows512, dl[0], c1t, c2t,
                                                     t0, dt, tref, fc, fd, fdd, fs_det, gain,
                                                     j0, 0, nb, merged, X, stride, xr, xi, wrow);
                            set_valid_bits(vb, j0, j0 + nb);
                        } else {
                            int hint = a0;
                            int64_t r0 = 0;
                            while (r0 < nb) {
                                double u0 = (double)r0;
                                double td0 = te0 + (c1t + c2t * u0) * u0;
                                int al = sft_index(c, td0, hint);
                                if (al >= 0) hint = al;
                                int64_t r1 = r0 + 1;
                                if (al >= 0) {
                                    const double t_end_sft = c->dd->t_start[al] + c->T;
                                    r1 = first_r_reaching(te0, c1t, c2t, r1, nb, t_end_sft);
                                    int64_t rlen = r1 - r0;
                                    if (zerofir)
                                        resamp_run_zerofir_fused(c, al, dl[0], c1t, c2t, t0, dt, tref, fc, fd, fdd,
                                                                 fs_det, gain, j0, r0, rlen, merged, X, stride, xr, xi, wrow);
                                    else
                                        resamp_run_wls_fused(c, al, ntap, wls_rows, wls_rows512, dl[0], c1t, c2t,
                                                             t0, dt, tref, fc, fd, fdd, fs_det, gain,
                                                             j0, r0, rlen, merged, X, stride, xr, xi, wrow);
                                    set_valid_bits(vb, j0 + r0, j0 + r1);
                                } else {
                                    {
                                        const int64_t nx = sft_next_after(c, td0);
                                        r1 = nx < c->n_sft ? first_r_reaching(te0, c1t, c2t, r1, nb, c->dd->t_start[nx]) : nb;
                                    }
                                    zero_gap_run(merged, X, j0 + r0, r1 - r0, stride, xr, xi, wrow);
                                }
                                r0 = r1;
                            }
                        }
                    }
                }
                if (cnt) {
                    vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_samp);
                    vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)n_samp);
                    vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)n_samp / spec->fs_over_band));
                    cnt->ns[VN_P_RESAMPLE] += vn__now_ns() - tr0;
                }
                continue;
            }

            /* Reference / decimation / sinc_ref / LAL path (original unfused implementation kept intact) */
            /* the pieces hold only the bins |f - k_c / T| <= n_half / T: sampling at fs_mid >= 2 n_half / T has no
             * aliasing, so the output rate is used directly (D = 1, no low-pass, gap edges stay sharp as in LAL)
             * unless the read band is wider than fs_out */
            int64_t D = (int64_t)ceil(2.0 * ((double)c->n_half + 0.5) / c->T / fs_out - 1e-9);
            if (D < 1) D = 1;
            if (D > 1 && !(spec->fs_over_band > 1.05)) FAIL(VN_EINVAL);
            const double dt_mid = dt / (double)D;
            int32_t hL = 0;
            double *lp = NULL;
            float *lpf = NULL;
            if (D > 1) {
                double tr = (fs_out - Wb) / (fs_out * (double)D);   /* transition, cycles per mid sample */
                hL = vn__kaiser_halflen(LP_ATTEN_DB, tr);
                lp = (double *)vn_arena_alloc(arena, sizeof(double) * (size_t)(2 * hL + 1), 0);
                lpf = (float *)vn_arena_alloc(arena, sizeof(float) * (size_t)(2 * hL + 1), 0);
                if (!lp || !lpf) FAIL(VN_ENOMEM);
                vn__kaiser_lowpass(hL, 0.5 / (double)D, vn__kaiser_beta(LP_ATTEN_DB), lp);
            }
            if (D > 1) for (int32_t m = 0; m <= 2 * hL; m++) lpf[m] = (float)(lp[m] * gain);
            const int64_t n_mid = (n_samp - 1) * D + 1 + 2 * (int64_t)hL;
            const vn_gps_t tm0 = t0 - (double)hL * dt_mid;
            float *zr = (float *)vn_arena_alloc(arena, sizeof(float) * (size_t)n_mid, 0);
            float *zi = (float *)vn_arena_alloc(arena, sizeof(float) * (size_t)n_mid, 0);
            int32_t *zs = (int32_t *)vn_arena_alloc(arena, sizeof(int32_t) * (size_t)n_mid, 0);
            if (!zr || !zi || !zs) FAIL(VN_ENOMEM);
            if (!wls || X == 0) {
                wls = (float *)vn_arena_alloc(arena, sizeof(float) * (VN_WLS_QT + 1) * VN_WLS_MAXTAP, 0);
                if (!wls) FAIL(VN_ENOMEM);
                st = vn__wls_table(ntap, fmax_frac, wls);
                if (st != VN_OK) goto done;
            }
            const double fsd = fs_det;
            const int64_t n_blk = (n_mid + BLK - 1) / BLK;
            double tr0 = vn__now_ns();
#pragma omp parallel for schedule(static)
            for (int64_t ib = 0; ib < n_blk; ib++) {
                vn_prec_thread_init();
                const int64_t j0 = ib * BLK, j1 = j0 + BLK < n_mid ? j0 + BLK : n_mid, nb = j1 - j0;
                /* exact delay d = tau - t_det at block start, middle, end (avoids GPS-epoch ULP cancellation) */
                double te[3], tq[3], dl[3];
                for (int k = 0; k < 3; k++) {
                    tq[k] = tm0 + ((double)j0 + 0.5 * (double)k * (double)BLK) * dt_mid;
                    dl[k] = timing_delay_start(c->tt, tq[k], NULL);
                    te[k] = tq[k] - dl[k];
                }
                int a0 = sft_index(c, te[0], -1);
                double tend_det = te[0] + (te[2] - te[0]) * (double)(nb - 1) / (double)BLK;
                int fast = !lal_mode && a0 >= 0 && nb == BLK &&
                           te[2] < c->dd->t_start[a0] + c->T && sft_index(c, tend_det, a0) == a0;
                if (fast) {
                    /* quadratic t_det(j) and phase theta(j) through j = 0, B/2, B */
                    const double tsa = c->dd->t_start[a0], fa = (double)c->k_c[a0] / c->T;
                    const double tm0_minus_tsa = tm0 - tsa, tm0_minus_tref = tm0 - tref;
                    const double dt0_sft = (tm0_minus_tsa + (double)j0 * dt_mid) - dl[0];
                    const double h2 = 0.5 * BLK;
                    const double c2t = -(dl[2] - 2.0 * dl[1] + dl[0]) / (2.0 * h2 * h2);
                    const double c1t = dt_mid - (dl[1] - dl[0]) / h2 - c2t * h2;
                    double th[3];
                    for (int k = 0; k < 3; k++) {
                        double dt_rel = (tm0_minus_tsa + ((double)j0 + (double)k * h2) * dt_mid) - dl[k];
                        double t_ref = tm0_minus_tref + ((double)j0 + (double)k * h2) * dt_mid;
                        double v = frac_prod(fa, dt_rel) - track_phase(fc, fd, fdd, t_ref);
                        th[k] = v - floor(v);
                    }
                    /* unwrap */
                    for (int k = 1; k < 3; k++) th[k] -= nearbyint(th[k] - th[k - 1]);
                    const double c2p = (th[2] - 2 * th[1] + th[0]) / (2 * h2 * h2), c1p = (th[1] - th[0]) / h2 - c2p * h2;
                    /* phasor recurrence in fp64: p_j = exp(2 pi i theta(j)), theta(j) = th0 + c1p j + c2p j^2 */
                    double pr = cos(2 * M_PI * th[0]), pi_ = sin(2 * M_PI * th[0]);
                    double r1 = 2 * M_PI * (c1p + c2p), rr = cos(r1), ri = sin(r1);       /* step 0 -> 1 */
                    double q2 = 2 * M_PI * 2 * c2p, qr = cos(q2), qi = sin(q2);            /* step increment */
                    for (int64_t j = 0; j < nb; j++) {
                        double jd = (double)j;
                        double x = (dt0_sft + (c1t + c2t * jd) * jd) * fsd;
                        double vr, vi;
                        interp(c, a0, x, ntap, wls, sinc_ref, &vr, &vi);
                        zr[j0 + j] = (float)(vr * pr - vi * pi_);
                        zi[j0 + j] = (float)(vr * pi_ + vi * pr);
                        zs[j0 + j] = a0;
                        double npr = pr * rr - pi_ * ri;
                        pi_ = pr * ri + pi_ * rr;
                        pr = npr;
                        double nrr = rr * qr - ri * qi;
                        ri = rr * qi + ri * qr;
                        rr = nrr;
                    }
                } else {
                    int hint = a0;
                    for (int64_t j = j0; j < j1; j++) {
                        const double tau = tm0 + (double)j * dt_mid;
                        double tdet;
                        double dlj = 0.0;
                        int al;
                        if (lal_mode) {
                            /* LAL: SFT alpha owns the samples lround((tau_mid -+ T Tdot / 2 - t0) / dt) inclusive,
                             * later SFTs overwrite earlier ones; t_det linear about the SFT midpoint */
                            int64_t a = 0, b = c->n_sft;
                            while (a < b) {
                                int64_t m = (a + b) / 2;
                                int64_t is = (int64_t)llround((c->tau_mid[m] - 0.5 * c->T * c->tdot[m] - tm0) / dt_mid);
                                if (is <= j) a = m + 1; else b = m;
                            }
                            int64_t k = a - 1;
                            al = -1;
                            if (k >= 0 && (int64_t)llround((c->tau_mid[k] + 0.5 * c->T * c->tdot[k] - tm0) / dt_mid) >= j)
                                al = (int)k;
                            tdet = al >= 0 ? c->t_mid[al] + (tau - c->tau_mid[al]) / c->tdot[al] : 0.0;
                        } else {
                            dlj = timing_delay_start(c->tt, tau, NULL);
                            tdet = tau - dlj;
                            al = sft_index(c, tdet, hint);
                        }
                        if (al < 0) { zr[j] = zi[j] = 0.0f; zs[j] = -1; continue; }
                        hint = al;
                        const double tsa = c->dd->t_start[al];
                        const double dt_rel = lal_mode ? (tdet - tsa) : (((tm0 - tsa) + (double)j * dt_mid) - dlj);
                        const double t_ref = (tm0 - tref) + (double)j * dt_mid;
                        double vr, vi;
                        interp(c, al, dt_rel * fsd, ntap, wls, sinc_ref, &vr, &vi);
                        double v = frac_prod((double)c->k_c[al] / c->T, dt_rel) -
                                   track_phase(fc, fd, fdd, t_ref);
                        double ph = 2 * M_PI * (v - floor(v)), cr = cos(ph), ci = sin(ph);
                        zr[j] = (float)(vr * cr - vi * ci);
                        zi[j] = (float)(vr * ci + vi * cr);
                        zs[j] = al;
                    }
                }
            }
            if (cnt) {
                vn_count(cnt, VN_U_RESAMPLE_OUT, (uint64_t)n_mid);
                cnt->ns[VN_P_RESAMPLE] += vn__now_ns() - tr0;
            }
            /* low-pass + decimation, weights, validity */
            double td0 = vn__now_ns();
#pragma omp parallel for schedule(static)
            for (int64_t w = 0; w < n_words; w++) {
                vn_prec_thread_init();
                /* a(t), b(t): exact at both ends of the 64-sample word, linear in between (error ~ Omega^2 (64 dt)^2 / 8,
                 * 2e-6 at dt = 0.8 s) */
                double aw[2] = {0, 0}, bw[2] = {0, 0};
                const int64_t je = (w + 1) * 64 < n_samp ? (w + 1) * 64 - 1 : n_samp - 1;
                if (!const_ab)
                    for (int e = 0; e < 2; e++) {
                        double tdet = vn__timing_det_time(c->tt, t0 + (double)(e ? je : w * 64) * dt);
                        vn__timing_eval(c->tt, tdet, NULL, NULL, &aw[e], &bw[e]);
                    }
                for (int64_t j = w * 64; j < (w + 1) * 64 && j < n_samp; j++) {
                    const int64_t jm = j * D + hL;
                    const int al = zs[jm];
                    float sr, si;
                    if (al < 0) { sr = si = 0.0f; }
                    else if (D == 1) { sr = (float)gain * zr[jm]; si = (float)gain * zi[jm]; }
                    else {
                        float ar = 0.0f, ai = 0.0f;
                        const float *pr = zr + jm - hL, *pi = zi + jm - hL;
                        for (int32_t m = 0; m <= 2 * hL; m++) { ar += lpf[m] * pr[m]; ai += lpf[m] * pi[m]; }
                        sr = ar; si = ai;
                    }
                    double a = 0.0, b = 0.0;
                    if (al >= 0) {
                        if (const_ab) { a = c->a_mid[al]; b = c->b_mid[al]; }
                        else {
                            double u = je > w * 64 ? (double)(j - w * 64) / (double)(je - w * 64) : 0.0;
                            a = aw[0] + (aw[1] - aw[0]) * u;
                            b = bw[0] + (bw[1] - bw[0]) * u;
                        }
                        a *= c->sqrtw[al];
                        b *= c->sqrtw[al];
                    }
                    if (!merged) {
                        xr[j] = sr;
                        xi[j] = si;
                        wrow[j] = (float)a;
                        wrow[stride + j] = (float)b;
                    } else {
                        /* detectors are processed in order X = 0, 1, ...: deterministic sums */
                        xr[j] += (float)a * sr;
                        xi[j] += (float)a * si;
                        xr[stride + j] += (float)b * sr;
                        xi[stride + j] += (float)b * si;
                        wrow[j] += (float)(a * a);
                        wrow[stride + j] += (float)(b * b);
                        wrow[2 * stride + j] += (float)(a * b);
                    }
                    if (al >= 0) vb[w] |= 1ULL << (j & 63);
                }
            }
            if (cnt) {
                vn_count(cnt, VN_U_DECHIRP_SAMPLE, (uint64_t)n_samp);
                /* convention: complex samples at the tile bandwidth, B T per detector */
                vn_count(cnt, VN_U_PASS_SAMPLE, (uint64_t)llround((double)n_samp / spec->fs_over_band));
                cnt->ns[VN_P_DECHIRP] += vn__now_ns() - td0;
            }
            vn_arena_release(arena, mark1);
            wls = NULL;
        }
    }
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
    (void)t_ns0;
done:
#undef FAIL
    vn_arena_release(arena, mark0);
    if (st != VN_OK) memset(out, 0, sizeof *out);
    return st;
#endif
}
