# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests for Vernier's analytic timing tables against LAL DE405 and JKS (1998)."""
from __future__ import annotations

import math
from pathlib import Path

import numpy as np
import pytest

import vernier
from vernier import ephem
from vernier._data import _ANALYTIC_DETECTORS, _analytic_timing_table

LAL_FIXTURE = Path(__file__).resolve().parent / "data" / "t0_timing.npz"


def _jks1998_flat_horizon(
    det: str,
    ra: float,
    dec: float,
    t_gps: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Textbook Jaranowski, Krolak & Schutz (1998) PRD 58, 063001 Eqs. (12)-(13)."""
    lat, lon, _elev, x_az, y_az, _x_alt, _y_alt = _ANALYTIC_DETECTORS[det]
    # Continuous IAU 1982 GMST (GPS - UTC = 18 s for modern epochs >= 2017).
    days_ut = ((t_gps - 18.0) - 630763200.0) / 86400.0
    tu = days_ut / 36525.0
    gmst_deg = 280.46061837 + 360.98564736629 * days_ut + 0.000387933 * tu * tu - (tu**3) / 38710000.0
    gmst = np.deg2rad(np.mod(gmst_deg, 360.0))

    ax = 0.5 * math.pi - x_az
    ay = 0.5 * math.pi - y_az
    gamma = math.atan2(math.sin(ax) + math.sin(ay), math.cos(ax) + math.cos(ay))
    cross = math.cos(ax) * math.sin(ay) - math.sin(ax) * math.cos(ay)
    sign = 1.0 if cross > 0.0 else -1.0
    zeta = abs(math.atan2(cross, math.cos(ax) * math.cos(ay) + math.sin(ax) * math.sin(ay)))

    phi = ra - (gmst + lon)
    s2g, c2g = math.sin(2.0 * gamma), math.cos(2.0 * gamma)
    sl, cl, s2l, c2l = math.sin(lat), math.cos(lat), math.sin(2.0 * lat), math.cos(2.0 * lat)
    sd, cd, s2d, c2d = math.sin(dec), math.cos(dec), math.sin(2.0 * dec), math.cos(2.0 * dec)
    a = (
        (1.0 / 16.0) * s2g * (3.0 - c2l) * (3.0 - c2d) * np.cos(2.0 * phi)
        - (1.0 / 4.0) * c2g * sl * (3.0 - c2d) * np.sin(2.0 * phi)
        + (1.0 / 4.0) * s2g * s2l * s2d * np.cos(phi)
        - (1.0 / 2.0) * c2g * cl * s2d * np.sin(phi)
        + (3.0 / 4.0) * s2g * (cl**2) * (cd**2)
    )
    b = (
        c2g * sl * sd * np.cos(2.0 * phi)
        + (1.0 / 4.0) * s2g * (3.0 - c2l) * sd * np.sin(2.0 * phi)
        + c2g * cl * cd * np.cos(phi)
        + (1.0 / 2.0) * s2g * s2l * cd * np.sin(phi)
    )
    scale = sign * math.sin(zeta)
    return scale * a, scale * b


@pytest.mark.smoke
def test_analytic_timing_matches_bundled_lal_reference():
    """Analytic a(t), b(t) match bundled LAL DE405 reference tables to < 1e-4 (Cas A & Vela Jr., H1 & L1)."""
    assert LAL_FIXTURE.is_file(), f"missing bundled LAL timing fixture {LAL_FIXTURE}"
    lal_tabs = ephem.load(LAL_FIXTURE)
    assert len(lal_tabs) == 4

    for ref in lal_tabs:
        t = ref.t0_gps + ref.dt * np.arange(ref.n, dtype=np.float64)
        an = _analytic_timing_table(ref.detector, ref.alpha, ref.delta, ref.t0_gps, ref.t_end, dt=ref.dt)
        dl, ddl, a, b = ephem.evaluate(an, t)

        assert np.max(np.abs(a - ref.a)) < 1e-4, f"{ref.detector}: max|da| exceeded 1e-4"
        assert np.max(np.abs(b - ref.b)) < 1e-4, f"{ref.detector}: max|db| exceeded 1e-4"
        assert abs(float(np.mean(a**2)) - float(np.mean(ref.a**2))) < 1e-4
        assert abs(float(np.mean(b**2)) - float(np.mean(ref.b**2))) < 1e-4
        assert abs(float(np.mean(a * b)) - float(np.mean(ref.a * ref.b))) < 1e-4

        # Keplerian Earth-orbit Roemer delay matches DE405 within planetary barycentre offset (~5 s).
        assert np.max(np.abs(dl - ref.delay)) < 10.0
        assert np.max(np.abs(ddl - ref.ddelay)) < 2e-6


@pytest.mark.smoke
def test_analytic_timing_matches_jks1998_textbook_and_sky_average():
    """Analytic patterns match textbook JKS (1998) across declinations (incl. +80 deg) and sky-average to 1/5."""
    t0 = 1368975618.0
    t = t0 + 600.0 * np.arange(144, dtype=np.float64)

    # Pointwise check against textbook JKS (1998) Eqs. (12)-(13) at three declinations including +80 deg.
    for det, tol in (("H1", 1e-3), ("L1", 1e-3), ("V1", 1e-5), ("K1", 1e-2)):
        for ra, dec in ((6.123771, 1.026457), (2.321390, -0.808054), (0.0, math.radians(80.0))):
            an = _analytic_timing_table(det, ra, dec, t[0], t[-1], dt=600.0)
            _, _, a_an, b_an = ephem.evaluate(an, t)
            a_jks, b_jks = _jks1998_flat_horizon(det, ra, dec, t)
            assert np.max(np.abs(a_an - a_jks)) < tol
            assert np.max(np.abs(b_an - b_jks)) < tol

    # Sky- and sidereal-day-averaged <a^2> + <b^2> = 2/5 and <ab> = 0 for any 90-degree interferometer (and fallback).
    sday = 86164.09053083288
    sd_nodes, sd_weights = np.polynomial.legendre.leggauss(16)
    sd_weights = sd_weights / 2.0
    ts = t0 + np.linspace(0.0, sday, 144, endpoint=False)
    for det in ("H1", "L1", "V1", "K1", "X1"):
        a2_avg, b2_avg, ab_avg = 0.0, 0.0, 0.0
        for sd, w in zip(sd_nodes, sd_weights):
            an = _analytic_timing_table(det, 0.0, math.asin(float(sd)), t0, t0 + sday, dt=600.0)
            _, _, a, b = ephem.evaluate(an, ts)
            a2_avg += float(w) * float(np.mean(a * a))
            b2_avg += float(w) * float(np.mean(b * b))
            ab_avg += float(w) * float(np.mean(a * b))
        assert math.isclose(a2_avg + b2_avg, 0.4, abs_tol=1e-4)
        assert abs(ab_avg) < 1e-4


def test_analytic_timing_derivative_consistency():
    """ddelay matches the exact time derivative of delay so cubic Hermite interpolation stays O(h^4)."""
    t0 = 1368975618.0
    an = _analytic_timing_table("H1", 6.123771, 1.026457, t0, t0 + 86400.0, dt=1.0)
    fd = (an.delay[2:] - an.delay[:-2]) / 2.0
    assert np.max(np.abs(an.ddelay[1:-1] - fd)) < 1e-10


@pytest.mark.timeout(300)   # ~45 s on a fast core, ~100 s on a slow desktop core (plan_search + two runs)
def test_analytic_vs_lal_injection_stat_agreement():
    """End-to-end noiseless injection 2F with timing='analytic' matches bundled LAL DE405 to < 1e-3."""
    lal_tabs = ephem.load(LAL_FIXTURE)
    cas_a_tabs = [tab for tab in lal_tabs if abs(tab.delta - 1.026457) < 1e-3]
    ra, dec = cas_a_tabs[0].alpha, cas_a_tabs[0].delta
    start_gps = cas_a_tabs[0].t0_gps + 4000.0  # safely inside t0_timing.npz (~1 day span)

    target = vernier.Target(ra=ra, dec=dec, f=(200.0, 200.2), age_yr=330.0, name="Cas A")
    t_sft = 1800.0
    n_core = 24  # 0.5 day
    t_all = (start_gps - t_sft) + t_sft * np.arange(n_core + 2, dtype=np.float64)
    k0 = int(math.floor((200.0 - 0.06) * t_sft))
    n_bins = int(math.ceil((0.2 + 0.12) * t_sft)) + 16
    zeros = np.zeros((t_all.size, n_bins), dtype=np.complex64)
    blocks = [{"detector": d, "T_sft": t_sft, "k0": k0, "t_start": t_all, "bins": zeros} for d in ("H1", "L1")]
    win = (start_gps, start_gps + n_core * t_sft)

    d_an = vernier.Data.from_arrays(
        blocks, noise="known", sqrt_sn=1.0, timing="analytic", band=(200.0, 200.2), window_gps=win
    )
    d_lal = vernier.Data.from_arrays(
        blocks, noise="known", sqrt_sn=1.0, timing=str(LAL_FIXTURE), band=(200.0, 200.2), window_gps=win
    )
    design = vernier.plan_search(
        target, d_an, budget="1 core-s", device="cpu", shapes=["fdmt_subcoh_zoom"], time_limit_s=10.0
    )
    sig = vernier.Injection.from_depth(depth=2.0, sqrt_sn=1.0, f=200.1, fd=-1e-10, cosi=0.8, psi=0.2, phi0=1.0)
    r_an = vernier.inject(design, d_an, sig, threads=1)
    r_lal = vernier.inject(design, d_lal, sig, threads=1)
    assert r_an.n_detected == 1 and r_lal.n_detected == 1
    stat_an = float(r_an.recovered[0]["stat"])
    stat_lal = float(r_lal.recovered[0]["stat"])
    assert abs(stat_an - stat_lal) / stat_lal < 1e-3
