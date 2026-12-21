/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * timing.c -- evaluation of vn_timing_table (detector time -> SSB), fp64 throughout (prec.h R1).
 * Same formulas as python/vernier/ephem.py `evaluate`: cubic Hermite for the delay from values and derivatives at
 * the nodes, its derivative for ddelay, Catmull-Rom cubics for a and b.
 */
#include <math.h>

#include "prep_internal.h"

void vn__timing_eval(const vn_timing_table *tt, vn_gps_t t, double *delay, double *ddelay, double *a, double *b) {
    const double h = tt->dt;
    const double x = (t - tt->t0_gps) / h;
    int64_t i = (int64_t)floor(x);
    if (i < 0) i = 0;
    if (i > tt->n - 2) i = tt->n - 2;
    const double u = x - (double)i, u2 = u * u, u3 = u2 * u;
    if (delay || ddelay) {
        const double d0 = tt->delay[i], d1 = tt->delay[i + 1];
        const double m0 = tt->ddelay[i] * h, m1 = tt->ddelay[i + 1] * h;
        if (delay)
            *delay = (2 * u3 - 3 * u2 + 1) * d0 + (u3 - 2 * u2 + u) * m0 + (-2 * u3 + 3 * u2) * d1 + (u3 - u2) * m1;
        if (ddelay)
            *ddelay = ((6 * u2 - 6 * u) * d0 + (3 * u2 - 4 * u + 1) * m0 + (-6 * u2 + 6 * u) * d1 +
                       (3 * u2 - 2 * u) * m1) / h;
    }
    const int64_t im1 = i > 0 ? i - 1 : 0, ip2 = i + 2 < tt->n ? i + 2 : tt->n - 1;
    if (a) {
        const double p0 = tt->a[im1], p1 = tt->a[i], p2 = tt->a[i + 1], p3 = tt->a[ip2];
        *a = p1 + 0.5 * u * (p2 - p0 + u * (2 * p0 - 5 * p1 + 4 * p2 - p3 + u * (3 * (p1 - p2) + p3 - p0)));
    }
    if (b) {
        const double p0 = tt->b[im1], p1 = tt->b[i], p2 = tt->b[i + 1], p3 = tt->b[ip2];
        *b = p1 + 0.5 * u * (p2 - p0 + u * (2 * p0 - 5 * p1 + 4 * p2 - p3 + u * (3 * (p1 - p2) + p3 - p0)));
    }
}

vn_gps_t vn__timing_det_time(const vn_timing_table *tt, vn_gps_t tau) {
    /* t = tau - delay(t): contraction with factor |ddelay| < 1.1e-4, so 4 steps reach < 1e-14 s from a 500-s start */
    double d;
    vn__timing_eval(tt, tau, &d, NULL, NULL, NULL);
    vn_gps_t t = tau - d;
    for (int it = 0; it < 4; it++) {
        vn__timing_eval(tt, t, &d, NULL, NULL, NULL);
        t = tau - d;
    }
    return t;
}

int vn__timing_covers(const vn_timing_table *tt, vn_gps_t t0, vn_gps_t t1) {
    if (!tt || !tt->delay || !tt->ddelay || !tt->a || !tt->b || tt->n < 4 || !(tt->dt > 0)) return 0;
    return t0 >= tt->t0_gps && t1 <= tt->t0_gps + (double)(tt->n - 1) * tt->dt;
}
