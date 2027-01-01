# SPDX-License-Identifier: GPL-3.0-or-later
"""Sky-position error budget for directed searches.

An error ``dtheta`` in the assumed sky position leaves an annual Roemer phase error
``dphi(t) = 2 pi f (r_E(t) . dn) / c`` (amplitude ~ 2 pi f (1 AU / c) dtheta = 22.8 rad per arcsec at 1500 Hz). Over
a coherent segment much shorter than a year the error is absorbed by (f, fd, fdd); over full-year coherent stages it is
not. :func:`retained_power` evaluates the retained power of a stage (N contiguous segments of T_seg, global cubic
absorbed, free phase per segment); :func:`cell_radius` the largest offset that keeps a target retained power in the
worst direction and orbital phase.

Model: circular 1-AU Earth orbit in the ecliptic (the diurnal term, 21 ms / 499 s, is neglected), no parallax.

:data:`CAS_A_CCO` holds the Cas A neutron star (CXOU J232327.9+584842) position and proper motion with references;
:func:`position_at` propagates it to the data epoch. Published X-ray positions of the CCO differ by ~0.5-1 arcsec
(Tananbaum 1999: 23:23:27.94 +58:48:42.4; SIMBAD / Kaplan, Kulkarni & Murray 2001: 23:23:27.85 +58:48:42.8), and
the proper motion (Holland-Ashford, Slane & Long 2024, ApJ 962, 82, Gaia-registered: mu_ra* = +10.4 +- 5.6,
mu_dec = -25.6 +- 5.6 mas/yr) moves it by ~0.65 arcsec between 2000 and 2023.5. The planner's REF_BOX sky
(6.1237, 1.0267 rad) is a rounded benchmark position ~50 arcsec from the CCO: fine for the Gaussian benchmark
(antenna patterns change by < 1e-4), never for a real full-year Cas A search.
"""
from __future__ import annotations

import math
from typing import Any

import numpy as np

AU_C_S = 499.004783836          # 1 AU / c [s]
SIDEREAL_YEAR_S = 365.25636 * 86400.0
_OMEGA = 2.0 * math.pi / SIDEREAL_YEAR_S
_EPS = math.radians(23.4392911)  # obliquity J2000
_AS = math.pi / 180.0 / 3600.0
GPS_J2000 = 630763213.0          # GPS seconds at J2000.0 (2000-01-01 12:00 TT)
JULIAN_YEAR_S = 365.25 * 86400.0

CAS_A_CCO: dict[str, Any] = {
    "name": "Cas A CCO (CXOU J232327.9+584842)",
    # SIMBAD position (Kaplan, Kulkarni & Murray 2001, ApJ 558, 270; Chandra 1999-2000); quality D in SIMBAD
    "ra": math.radians((23.0 + 23.0 / 60.0 + 27.85 / 3600.0) * 15.0),
    "dec": math.radians(58.0 + 48.0 / 60.0 + 42.8 / 3600.0),
    "epoch_yr": 2000.0,
    "sigma_pos_as": 0.5,        # 1-sigma per axis: scatter of the published X-ray positions (0.5-1 arcsec apart)
    "pm_ra_cosdec_mas_yr": 10.4,
    "pm_dec_mas_yr": -25.6,
    "sigma_pm_mas_yr": 5.6,
    "refs": ["Tananbaum 1999 IAUC 7246", "Kaplan, Kulkarni & Murray 2001 ApJ 558 270",
             "Holland-Ashford, Slane & Long 2024 ApJ 962 82 (arXiv:2310.19879)"],
}


def gps_to_year(gps: float) -> float:
    """Julian epoch (years) of a GPS time (TT-GPS offset neglected at the 1e-6 yr level)."""
    return 2000.0 + (float(gps) - GPS_J2000) / JULIAN_YEAR_S


def position_at(src: dict[str, Any], gps: float) -> tuple[float, float, float]:
    """Proper-motion propagated (ra, dec) [rad] of ``src`` at ``gps`` and the 1-sigma position error [arcsec]."""
    dt = gps_to_year(gps) - float(src["epoch_yr"])
    dec = float(src["dec"]) + float(src["pm_dec_mas_yr"]) * 1e-3 * dt * _AS
    ra = float(src["ra"]) + float(src["pm_ra_cosdec_mas_yr"]) * 1e-3 * dt * _AS / math.cos(float(src["dec"]))
    sig = math.hypot(float(src["sigma_pos_as"]), float(src["sigma_pm_mas_yr"]) * 1e-3 * abs(dt))
    return ra % (2.0 * math.pi), dec, sig


def _vec(ra: float, dec: float) -> np.ndarray:
    return np.array([math.cos(dec) * math.cos(ra), math.cos(dec) * math.sin(ra), math.sin(dec)])


def _to_ecl(v: np.ndarray) -> np.ndarray:
    ce, se = math.cos(_EPS), math.sin(_EPS)
    return np.array([v[0], ce * v[1] + se * v[2], -se * v[1] + ce * v[2]])


def _offset(ra: float, dec: float, dth_rad: float, psi: float) -> np.ndarray:
    n = _vec(ra, dec)
    e_ra = np.array([-math.sin(ra), math.cos(ra), 0.0])
    e_dec = np.array([-math.sin(dec) * math.cos(ra), -math.sin(dec) * math.sin(ra), math.cos(dec)])
    v = n * math.cos(dth_rad) + (math.cos(psi) * e_dec + math.sin(psi) * e_ra) * math.sin(dth_rad)
    return v / np.linalg.norm(v)


def _retained_dn(dn_ecl: np.ndarray, f: float, T_seg: float, N: int, t_c: float, ns: int = 200) -> float:
    L = float(T_seg) * int(N)
    t = t_c + (np.arange(N * ns) + 0.5) / (N * ns) * L - 0.5 * L
    rE = np.stack([np.cos(_OMEGA * t), np.sin(_OMEGA * t), 0.0 * t])
    dphi = 2.0 * math.pi * f * AU_C_S * (dn_ecl @ rE)
    u = (t - t_c) / L
    A = np.column_stack([u, u ** 2, u ** 3, np.ones_like(u)])
    if N > 1:   # free phase per segment
        dm = lambda x: (x.reshape(N, ns) - x.reshape(N, ns).mean(1, keepdims=True)).ravel()
        A = np.column_stack([dm(A[:, j]) for j in range(3)])
        y = dm(dphi)
    else:
        y = dphi
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    r = y - A @ coef
    z = np.exp(1j * r).reshape(N, ns)
    return float(np.mean(np.abs(z.mean(1)) ** 2))


def retained_power(offset_as: float, f: float, T_seg: float, N: int = 1, *, ra: float | None = None,
                   dec: float | None = None, psi: float = 0.0, t_c: float = 0.0) -> float:
    """Retained power of a stage (N segments of T_seg [s], f [Hz]) for a sky offset [arcsec] towards position angle
    psi [rad]; t_c = stage centre (orbital phase, seconds from the vernal equinox). Defaults: Cas A CCO."""
    ra = CAS_A_CCO["ra"] if ra is None else ra
    dec = CAS_A_CCO["dec"] if dec is None else dec
    dn = _to_ecl(_offset(ra, dec, offset_as * _AS, psi)) - _to_ecl(_vec(ra, dec))
    return _retained_dn(dn, f, T_seg, N, t_c)


def worst_retained(offset_as: float, f: float, T_seg: float, N: int = 1, *, ra: float | None = None,
                   dec: float | None = None, n_psi: int = 12, n_tc: int = 6) -> float:
    """Minimum of :func:`retained_power` over position angle and orbital phase."""
    return min(retained_power(offset_as, f, T_seg, N, ra=ra, dec=dec, psi=math.pi * i / n_psi,
                              t_c=SIDEREAL_YEAR_S * j / n_tc)
               for i in range(n_psi) for j in range(n_tc))


def cell_radius(f: float, T_seg: float, N: int = 1, target: float = 0.9, **kw: Any) -> float:
    """Largest sky offset [arcsec] with worst-case retained power >= target (bisection, log scale)."""
    lo, hi = 1e-4, 100.0
    for _ in range(36):
        mid = math.sqrt(lo * hi)
        if worst_retained(mid, f, T_seg, N, **kw) >= target:
            lo = mid
        else:
            hi = mid
    return lo


def sky_points_needed(sigma_as: float, f: float, T_seg: float, N: int = 1, *, k_sigma: float = 2.0,
                      target: float = 0.9, **kw: Any) -> int:
    """Hexagonal sky-grid points covering a disc of radius k_sigma * sigma with worst-case retained >= target."""
    r = cell_radius(f, T_seg, N, target, **kw)
    R = k_sigma * sigma_as
    if R <= r:
        return 1
    return int(math.ceil(2.0 / (3.0 * math.sqrt(3.0)) * math.pi * R * R / (r * r)))
