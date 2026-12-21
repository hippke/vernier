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
