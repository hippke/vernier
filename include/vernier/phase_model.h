/* SPDX-License-Identifier: GPL-3.0-or-later
 *
 * vernier/phase_model.h -- the template -> phase map (BINARY B0, ABI 5, 2026-12-21; docs/IFACE_binary.md).
 *
 * A phase model maps a template and an SSB time to the signal phase (cycles) and to the local Taylor coefficients
 * (f_I, fd_I, fdd_I) of the track at that time. Two models exist:
 *   VN_SOURCE_ISOLATED     Phi(t)/2pi = f t + fd t^2/2 + fdd t^3/6,  t = tau - refTime          (today's polynomial)
 *   VN_SOURCE_BINARY_CIRC  Phi(tau)/2pi = f t_e,  tau = t_e + R(t_e),  R(t) = a sin(Omega (t - T_asc)),
 *                          Omega = 2 pi / P_orb (circular orbit, Roemer delay only, no spin-down). t_e is the emission
 *                          (source) time, solved exactly as lalpulsar does (XLALAddBinaryTimes); the first-order form
 *                          f [tau - R(tau)] of 1502.00914 Eq. (30) differs by f a^2 Omega sin(2 psi) / 2 (0.15 rad at
 *                          200 Hz, a = 1.6 lt-s), so it is used only for metrics, never for phases.
 * Precision (prec.h R1): all phases and times are fp64; GPS epochs are never subtracted inside a loop. Callers pass
 * times relative to refTime and the constant (refTime - T_asc) once, so the orbital phase psi is formed from two
 * numbers of size <= the span.
 *
 * vn_pm_track_cycles_iso is the isolated track of the barycentring pass (moved here unchanged from
 * src/prep/bandseries.c in B0: the expression and the operation order are identical, so isolated results are
 * bit-identical). The isolated combiners keep their inlined polynomials (speed); the binary kernels call this header.
 */
#ifndef VERNIER_PHASE_MODEL_H
#define VERNIER_PHASE_MODEL_H

#include <math.h>
#include <stdint.h>

#include "vernier.h"

#ifdef __cplusplus
extern "C" {
#endif

#define VN_PM_TWO_PI 6.283185307179586476925286766559

/* frac(a b) with the rounding error of the product (error-free transformation by fma). */
static inline double vn_pm_frac_prod(double a, double b) {
    double p = a * b;
    double e = fma(a, b, -p);
    double f = p - floor(p);
    return f + e;
}

/* Isolated track f_c t + fd t^2 / 2 + fdd t^3 / 6, mod 1 (cycles). */
static inline double vn_pm_track_cycles_iso(double fc, double fd, double fdd, double t) {
    double c = vn_pm_frac_prod(fc, t) + vn_pm_frac_prod(0.5 * fd * t, t) + vn_pm_frac_prod(fdd * t * t / 6.0, t);
    return c - floor(c);
}

/* Orbital phase psi = Omega (tau - T_asc) reduced to [0, 2 pi), from t = tau - refTime and ref_m_tasc = refTime - T_asc. */
static inline double vn_pm_orbit_psi(double porb_s, double t, double ref_m_tasc) {
    double x = (t + ref_m_tasc) / porb_s;
    return VN_PM_TWO_PI * (x - floor(x));
}

/* Roemer delay R and dR/dtau of a circular orbit at t = tau - refTime. */
static inline void vn_pm_orbit_delay(double a_lts, double porb_s, double t, double ref_m_tasc, double *R, double *dR) {
    double psi = vn_pm_orbit_psi(porb_s, t, ref_m_tasc);
    double om = VN_PM_TWO_PI / porb_s;
    if (R) *R = a_lts * sin(psi);
    if (dR) *dR = a_lts * om * cos(psi);
}

/* SSB arrival time of emission time u (both relative to refTime): tau = u + R(u) (exact, explicit). */
static inline double vn_pm_orbit_tau_of_u(double a_lts, double porb_s, double u, double ref_m_tasc) {
    double R = 0.0;
    vn_pm_orbit_delay(a_lts, porb_s, u, ref_m_tasc, &R, NULL);
    return u + R;
}

/* Emission time t_e of SSB time t (both relative to refTime): t_e + R(t_e) = t, fixed point (contraction
 * a Omega <= 4e-4 for Sco X-1: 4 steps from t_e = t reach < 1e-13 s). Returns R(t_e) = t - t_e. */
static inline double vn_pm_orbit_emit_delay(double a_lts, double porb_s, double t, double ref_m_tasc) {
    double R = 0.0;
    for (int i = 0; i < 4; i++) vn_pm_orbit_delay(a_lts, porb_s, t - R, ref_m_tasc, &R, NULL);
    return R;
}

/* Signal phase of a binary template (cycles, mod 1, without phi0): f t_e(tau), t = tau - refTime. */
static inline double vn_pm_binary_cycles(double f, double a_lts, double porb_s, double t, double ref_m_tasc) {
    double R = vn_pm_orbit_emit_delay(a_lts, porb_s, t, ref_m_tasc);
    double c = vn_pm_frac_prod(f, t) - vn_pm_frac_prod(f, R);
    return c - floor(c);
}

/* Local Taylor coefficients of the binary track at t to first order in a Omega: f_I = f (1 - a Omega cos psi),
 * fd_I = f a Omega^2 sin psi, fdd_I = f a Omega^3 cos psi (DESIGN.md Sect. 3.1; metric and interval rules only, the
 * relative error is O(a Omega) = 3e-4). out[3] = (f_I, fd_I, fdd_I). */
static inline void vn_pm_binary_local(double f, double a_lts, double porb_s, double t, double ref_m_tasc, double out[3]) {
    double psi = vn_pm_orbit_psi(porb_s, t, ref_m_tasc);
    double om = VN_PM_TWO_PI / porb_s, c = cos(psi), s = sin(psi);
    out[0] = f * (1.0 - a_lts * om * c);
    out[1] = f * a_lts * om * om * s;
    out[2] = f * a_lts * om * om * om * c;
}

/* Bound on the 4th-order Taylor remainder of the binary phase over an interval of length ell [cycles]:
 * f a Omega^4 (ell/2)^4 / 24 (cubic validity of the local coefficients, DESIGN.md Sect. 3.1). */
static inline double vn_pm_binary_remainder(double f, double a_lts, double porb_s, double ell) {
    double om = VN_PM_TWO_PI / porb_s, h = 0.5 * ell;
    return f * a_lts * om * om * om * om * h * h * h * h / 24.0;
}

#ifdef __cplusplus
}
#endif

#endif /* VERNIER_PHASE_MODEL_H */
