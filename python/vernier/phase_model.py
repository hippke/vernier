# SPDX-License-Identifier: GPL-3.0-or-later
"""Python twin of vernier/phase_model.h (ABI 5, binary sources): the template -> phase map of the two source models.

ISOLATED     Phi/2pi = f t + fd t^2/2 + fdd t^3/6, t = tau - refTime
BINARY_CIRC  Phi/2pi = f t_e, tau = t_e + R(t_e), R = a sin(Omega (t - T_asc)), Omega = 2 pi / P_orb (circular orbit,
             Roemer delay, emission time solved exactly as in lalpulsar)
Times are relative to refTime; ref_m_tasc = refTime - T_asc is passed once (prec.h R1). Phases in cycles.
Vectorised over numpy arrays; fp64 throughout (mpmath-free; tests compare with the C library to ~1e-12 cycles).
"""
import numpy as np

TWO_PI = 2.0 * np.pi
SOURCES = ("isolated", "binary_circ")


def _split(a):
    c = 134217729.0 * a  # 2^27 + 1 (Veltkamp)
    hi = c - (c - a)
    return hi, a - hi


def frac_prod(a, b):
    """frac(a b) with the rounding error of the product (Dekker two-product; = vn_pm_frac_prod up to rounding)."""
    a = np.asarray(a, float)
    b = np.asarray(b, float)
    p = a * b
    ah, al = _split(a)
    bh, bl = _split(b)
    e = ((ah * bh - p) + ah * bl + al * bh) + al * bl
    return (p - np.floor(p)) + e


def orbit_psi(porb_s, t, ref_m_tasc):
    x = (np.asarray(t, float) + ref_m_tasc) / porb_s
    return TWO_PI * (x - np.floor(x))


def orbit_delay(a_lts, porb_s, t, ref_m_tasc):
    """(R, dR/dtau) of the circular orbit at t = tau - refTime."""
    psi = orbit_psi(porb_s, t, ref_m_tasc)
    return a_lts * np.sin(psi), a_lts * (TWO_PI / porb_s) * np.cos(psi)


def orbit_tau_of_u(a_lts, porb_s, u, ref_m_tasc):
    """SSB arrival time tau = u + R(u) of emission time u (rel. refTime)."""
    u = np.asarray(u, float)
    return u + orbit_delay(a_lts, porb_s, u, ref_m_tasc)[0]


def orbit_emit_delay(a_lts, porb_s, t, ref_m_tasc, steps=4):
    """R(t_e) = t - t_e with t_e + R(t_e) = t (fixed point)."""
    t = np.asarray(t, float)
    R = np.zeros_like(t)
    for _ in range(steps):
        R = orbit_delay(a_lts, porb_s, t - R, ref_m_tasc)[0]
    return R


def binary_cycles(f, a_lts, porb_s, t, ref_m_tasc):
    """f t_e(tau) mod 1 (no phi0)."""
    t = np.asarray(t, float)
    R = orbit_emit_delay(a_lts, porb_s, t, ref_m_tasc)
    c = frac_prod(f, t) - frac_prod(f, R)
    return np.mod(c, 1.0)


def binary_local(f, a_lts, porb_s, t, ref_m_tasc):
    """(f_I, fd_I, fdd_I) of the binary track at t (DESIGN.md Sect. 3.1)."""
    psi = orbit_psi(porb_s, t, ref_m_tasc)
    om = TWO_PI / porb_s
    return f * (1 - a_lts * om * np.cos(psi)), f * a_lts * om**2 * np.sin(psi), f * a_lts * om**3 * np.cos(psi)


def binary_remainder(f, a_lts, porb_s, ell):
    """4th-order Taylor remainder of the binary phase over an interval ell [cycles]."""
    om = TWO_PI / porb_s
    return f * a_lts * om**4 * (ell / 2) ** 4 / 24


def track_cycles_iso(fc, fd, fdd, t):
    t = np.asarray(t, float)
    return np.mod(frac_prod(fc, t) + frac_prod(0.5 * fd * t, t) + frac_prod(fdd * t * t / 6.0, t), 1.0)
