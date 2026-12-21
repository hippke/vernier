/* SPDX-License-Identifier: GPL-3.0-or-later */
/* BINARY B0: exported wrappers of the inline phase model (vernier/phase_model.h) for the Python twin and tests
 * (python/vernier/phase_model.py, tests/unit/test_phase_model.py). Not part of the frozen ABI (vn_x_ prefix). */
#include "vernier/phase_model.h"

double vn_x_pm_track_cycles_iso(double fc, double fd, double fdd, double t) { return vn_pm_track_cycles_iso(fc, fd, fdd, t); }

double vn_x_pm_binary_cycles(double f, double a_lts, double porb_s, double t, double ref_m_tasc) {
    return vn_pm_binary_cycles(f, a_lts, porb_s, t, ref_m_tasc);
}

double vn_x_pm_orbit_delay(double a_lts, double porb_s, double t, double ref_m_tasc, double *dR) {
    double R = 0.0;
    vn_pm_orbit_delay(a_lts, porb_s, t, ref_m_tasc, &R, dR);
    return R;
}

double vn_x_pm_orbit_tau_of_u(double a_lts, double porb_s, double u, double ref_m_tasc) {
    return vn_pm_orbit_tau_of_u(a_lts, porb_s, u, ref_m_tasc);
}

void vn_x_pm_binary_local(double f, double a_lts, double porb_s, double t, double ref_m_tasc, double *out3) {
    vn_pm_binary_local(f, a_lts, porb_s, t, ref_m_tasc, out3);
}
