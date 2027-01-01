/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * gapseg.c -- data-aware adaptive thresholds (APPROXIMATE class, opt-in by plan): chi2 tail helpers.
 *
 * A stage with select.adapt_dof uses, on each tile, x = Q^-1_{chi2, d_act}(q_t) where d_act is the number of chi2
 * degrees of freedom the stage statistic actually has on the tile's data (2 per fft_seg (segment, detector) term with
 * valid samples).  Under noise the statistic is chi2(d_act) exactly (each kept term is normalised by its own valid
 * samples), so every tile keeps the planned per-template false-alarm q_t; the certificate (python/vernier/gapseg.py)
 * takes the miss at x(d_U) with the surely-active dof and non-centrality.
 *
 * Q(a, y) is the regularised upper incomplete gamma function: series for y < a + 1, Lentz continued fraction
 * otherwise (Numerical Recipes gser / gcf structure), in log space so that tails down to 1e-300 and dof up to 2^31
 * stay finite.  The inverse brackets x and bisects on log Q (monotone), then polishes with Newton.
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "gapseg.h"

static double log_gamma_p_series(double a, double y) {   /* log P(a, y), y < a + 1 */
    double ap = a, sum = 1.0 / a, del = sum;
    for (int n = 0; n < 100000; n++) {
        ap += 1.0;
        del *= y / ap;
        sum += del;
        if (fabs(del) < fabs(sum) * 1e-16) break;
    }
    return log(sum) - y + a * log(y) - lgamma(a);
}

static double log_gamma_q_cf(double a, double y) {       /* log Q(a, y), y >= a + 1 */
    const double FPMIN = 1e-300;
    double b = y + 1.0 - a, c = 1.0 / FPMIN, d = 1.0 / b, h = d;
    for (int i = 1; i < 100000; i++) {
        double an = -(double)i * ((double)i - a);
        b += 2.0;
        d = an * d + b;
        if (fabs(d) < FPMIN) d = FPMIN;
        c = b + an / c;
        if (fabs(c) < FPMIN) c = FPMIN;
        d = 1.0 / d;
        double del = d * c;
        h *= del;
        if (fabs(del - 1.0) < 1e-16) break;
    }
    return log(h) - y + a * log(y) - lgamma(a);
}

/* log Q_dof(x) */
static double chi2_logsf(double x, int32_t dof) {
    if (!(x > 0.0)) return 0.0;
    double a = 0.5 * (double)dof, y = 0.5 * x;
    if (y < a + 1.0) {
        double lp = log_gamma_p_series(a, y);
        double p = exp(lp);
        return p < 1.0 ? log1p(-p) : -INFINITY;
    }
    return log_gamma_q_cf(a, y);
}

double vn_x_chi2_sf(double x, int32_t dof) {
    if (dof < 1 || isnan(x)) return NAN;
    return exp(chi2_logsf(x, dof));
}

double vn_x_chi2_isf(double q, int32_t dof) {
    if (!(q > 0.0) || !(q < 1.0) || dof < 1) return NAN;
    const double lq = log(q);
    const double k = (double)dof;
    /* bracket: Q decreases in x */
    double lo = 0.0, hi = k + 10.0 * sqrt(2.0 * k) + 50.0;
    while (chi2_logsf(hi, dof) > lq) {
        lo = hi;
        hi *= 2.0;
        if (hi > 1e300) return NAN;
    }
    /* bisection on log Q to ~1e-14 relative */
    for (int it = 0; it < 400 && hi - lo > 1e-14 * hi; it++) {
        double mid = 0.5 * (lo + hi);
        if (chi2_logsf(mid, dof) > lq) lo = mid;
        else hi = mid;
    }
    return hi;   /* Q_dof(hi) <= q: the conservative side */
}

/* ---------------------------------------------------------------------------------------------------------------
 * Weighted adapt_dof.  Null law of a weighted stage on the tile's active terms: S = sum_l w_l G_l with
 * G_l ~ chi2(d_l) independent (one level per distinct weight, d_l = dof of the level's ACTIVE terms).  For
 * beta = min_l w_l and theta_l = 1 - beta / w_l in [0, 1) (python/vernier/weighted_chi2.py, Ruben 1962 type):
 *     S / beta ~ sum_k c_k chi2(D + 2k),   c_0 = prod_l (beta / w_l)^{d_l/2},   c_k = (1/k) sum_{m=1}^k m b_m c_{k-m},
 *     b_m = sum_l (d_l / 2) theta_l^m / m >= 0,   sum_k c_k = 1,
 * so P(S >= x) = sum_k c_k Q_{D+2k}(x / beta) with every term non-negative (no cancellation).  c_k is carried with a
 * running log scale (c_0 underflows for D ~ 10^3), Q_{n+2}(y) = Q_n(y) + e^{-y/2} (y/2)^{n/2} / Gamma(n/2 + 1) upward
 * in log space.  Truncation at K: the omitted mass 1 - sum_{k<=K} c_k (computed as 1 - the partial sum, or by the
 * geometric tail of the last coefficient ratio when that is larger) is added in full (Q <= 1), so the value is an
 * upper bound of the tail to double rounding.  The caller adds a relative margin of 1e-9 to x (x/beta d log Q / d x >> 1
 * at every tail used here, so this covers rounding at ~1e-13 by >= 4 orders); python/vernier/weighted_chi2.py re-checks
 * thresholds in arb (tests/unit/test_weightfix.py). */
typedef struct {
    int L;
    double w[VN_WCHI2_MAX_LEVELS];
    int64_t d[VN_WCHI2_MAX_LEVELS];
    double q;
    double x;
} wchi2_cache_entry;

#define WCHI2_CACHE_N 8
static _Thread_local wchi2_cache_entry wchi2_cache[WCHI2_CACHE_N];
static _Thread_local int wchi2_cache_used = 0, wchi2_cache_next = 0;

/* log-sum-exp accumulate: returns log(e^a + e^b) */
static double lse(double a, double b) {
    if (a == -INFINITY) return b;
    if (b == -INFINITY) return a;
    return a > b ? a + log1p(exp(b - a)) : b + log1p(exp(a - b));
}

typedef struct {
    int K;                /* coefficients c_0..c_K */
    double *lc;           /* log c_k (absolute) */
    double log_rem;       /* log of the omitted mass bound (-inf when negligible) */
    double beta;
    int64_t D;
} wchi2_mix;

static void wchi2_mix_free(wchi2_mix *m) { free(m->lc); m->lc = NULL; }

/* Mixture coefficients.  Returns 0 on success. */
static int wchi2_mix_build(const double *w, const int64_t *d, int L, wchi2_mix *mx) {
    memset(mx, 0, sizeof *mx);
    double beta = INFINITY;
    int64_t D = 0;
    for (int l = 0; l < L; l++) {
        if (!(w[l] > 0.0) || d[l] < 0) return -1;
        if (d[l] > 0 && w[l] < beta) beta = w[l];
        D += d[l];
    }
    if (D < 1 || !isfinite(beta)) return -1;
    double c0 = 0.0, mean = 0.0, var = 0.0, thmax = 0.0;
    double th[VN_WCHI2_MAX_LEVELS];
    for (int l = 0; l < L; l++) {
        th[l] = (d[l] > 0) ? 1.0 - beta / w[l] : 0.0;
        if (th[l] < 0.0) th[l] = 0.0;
        if (th[l] > thmax) thmax = th[l];
        c0 += 0.5 * (double)d[l] * log(beta / w[l]);
        double r = w[l] / beta;
        mean += 0.5 * (double)d[l] * (r - 1.0);         /* E[k] of the mixture */
        var += 0.5 * (double)d[l] * (r * r - r);         /* Var[k] = sum (d/2) th / (1 - th)^2 = (d/2)(r^2 - r) */
    }
    /* the index k has mean / variance as above; truncate far in its upper tail, then check the omitted mass */
    int64_t Kc = (int64_t)(mean + 40.0 * sqrt(var + 1.0) + 200.0);
    if (Kc > 2000000) return -1;
    int K = (int)Kc;
    double *b = (double *)malloc(sizeof(double) * (size_t)(K + 1));
    double *c = (double *)malloc(sizeof(double) * (size_t)(K + 1));   /* scaled: c_k = c[k] e^{c0 + ls} */
    double *lc = (double *)malloc(sizeof(double) * (size_t)(K + 1));
    if (!b || !c || !lc) { free(b); free(c); free(lc); return -1; }
    b[0] = 0.0;
    for (int m = 1; m <= K; m++) {
        double s = 0.0;
        for (int l = 0; l < L; l++)
            if (th[l] > 0.0) s += 0.5 * (double)d[l] * exp((double)m * log(th[l])) / (double)m;
        b[m] = (double)m * s;   /* m b_m */
    }
    double ls = 0.0;
    c[0] = 1.0;
    lc[0] = c0;
    double psum_log = c0;    /* log sum_k c_k */
    for (int k = 1; k <= K; k++) {
        double acc = 0.0;
        for (int m = 1; m <= k; m++) acc += b[m] * c[k - m];
        acc /= (double)k;
        c[k] = acc;
        if (acc > 1e250) {   /* rescale everything (linear recursion) */
            for (int j = 0; j <= k; j++) c[j] *= 1e-250;
            ls += 250.0 * log(10.0);
        }
        lc[k] = (c[k] > 0.0) ? log(c[k]) + c0 + ls : -INFINITY;
        psum_log = lse(psum_log, lc[k]);
    }
    /* omitted mass: max(1 - partial sum, geometric tail of the last ratio with r >= theta_max) */
    double rem_direct = -expm1(psum_log);           /* 1 - sum (can be <= 0 by rounding) */
    double log_geo = -INFINITY, r = 0.0;
    if (c[K] > 0.0) {   /* c_K = 0: equal weights (theta = 0) or underflow far below the mass: nothing omitted */
        double r_last = (K >= 1 && c[K - 1] > 0.0) ? c[K] / c[K - 1] : 1.0;
        r = r_last > thmax ? r_last : thmax;
        log_geo = (r < 1.0) ? lc[K] + log(r) - log1p(-r) : 0.0;
    }
    double log_rem = log_geo;
    if (rem_direct > 0.0 && log(rem_direct) > log_rem) log_rem = log(rem_direct);
    if (log_rem > log(1e-30) && r >= 1.0) { free(b); free(c); free(lc); return -1; }   /* not converged */
    free(b);
    free(c);
    mx->K = K;
    mx->lc = lc;
    mx->log_rem = log_rem;
    mx->beta = beta;
    mx->D = D;
    return 0;
}

/* log of an upper bound of P(S >= x) */
static double wchi2_logsf_mix(const wchi2_mix *mx, double x) {
    if (!(x > 0.0)) return 0.0;
    const double y = 0.5 * x / mx->beta;   /* Gamma argument */
    double a = 0.5 * (double)mx->D;
    double lq = chi2_logsf(x / mx->beta, (int32_t)mx->D);    /* log Q_D */
    double lt = -y + a * log(y) - lgamma(a + 1.0);             /* log of the increment Q_{D+2} - Q_D */
    double acc = mx->lc[0] + lq;
    for (int k = 1; k <= mx->K; k++) {
        lq = lse(lq, lt);                                       /* Q_{D+2k} */
        if (lq > 0.0) lq = 0.0;
        lt += log(y) - log(a + (double)k);
        acc = lse(acc, mx->lc[k] + lq);
    }
    acc = lse(acc, mx->log_rem);
    return acc > 0.0 ? 0.0 : acc;
}

double vn_x_wchi2_sf(double x, const double *w, const int64_t *d, int L) {
    if (L < 1 || L > VN_WCHI2_MAX_LEVELS || isnan(x)) return NAN;
    wchi2_mix mx;
    if (wchi2_mix_build(w, d, L, &mx) != 0) return NAN;
    double v = exp(wchi2_logsf_mix(&mx, x));
    wchi2_mix_free(&mx);
    return v;
}

double vn_x_wchi2_isf(double q, const double *w, const int64_t *d, int L) {
    if (!(q > 0.0) || !(q < 1.0) || L < 1 || L > VN_WCHI2_MAX_LEVELS) return NAN;
    for (int i = 0; i < wchi2_cache_used; i++) {
        const wchi2_cache_entry *ce = &wchi2_cache[i];
        if (ce->L != L || ce->q != q) continue;
        int same = 1;
        for (int l = 0; l < L && same; l++) same = (ce->w[l] == w[l] && ce->d[l] == d[l]);
        if (same) return ce->x;
    }
    wchi2_mix mx;
    if (wchi2_mix_build(w, d, L, &mx) != 0) return NAN;
    const double lqt = log(q);
    double mean = 0.0, var = 0.0;
    for (int l = 0; l < L; l++) { mean += w[l] * (double)d[l]; var += 2.0 * w[l] * w[l] * (double)d[l]; }
    double lo = 0.0, hi = mean + 10.0 * sqrt(var) + 50.0;
    while (wchi2_logsf_mix(&mx, hi) > lqt) {
        lo = hi;
        hi *= 1.5;
        if (hi > 1e300) { wchi2_mix_free(&mx); return NAN; }
    }
    for (int it = 0; it < 200 && hi - lo > 1e-13 * hi; it++) {
        double mid = 0.5 * (lo + hi);
        if (wchi2_logsf_mix(&mx, mid) > lqt) lo = mid;
        else hi = mid;
    }
    wchi2_mix_free(&mx);
    double x = hi * (1.0 + 1e-9);   /* margin: tail(x) <= q despite double rounding */
    wchi2_cache_entry *ce = &wchi2_cache[wchi2_cache_next];
    ce->L = L;
    ce->q = q;
    for (int l = 0; l < L; l++) { ce->w[l] = w[l]; ce->d[l] = d[l]; }
    ce->x = x;
    wchi2_cache_next = (wchi2_cache_next + 1) % WCHI2_CACHE_N;
    if (wchi2_cache_used < WCHI2_CACHE_N) wchi2_cache_used++;
    return x;
}
