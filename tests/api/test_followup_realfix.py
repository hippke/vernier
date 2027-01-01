# SPDX-License-Identifier: GPL-3.0-or-later
"""Follow-up tests: metric zoom with fd, fdd != 0 (item 4), track-aware line veto and cap order (item 5)."""
from __future__ import annotations

import math
import warnings

import numpy as np
import pytest

import vernier
from vernier import plan as planmod
from vernier._followup import _line_track_fractions, _sft_track_inputs

from cw_sft_inject import CASA_DEC, CASA_RA, add_cw

PI2 = math.pi ** 2
M_DEF = PI2 / 48.0  # plan.c default per-dimension mismatch at P = 2


def _design(data: vernier.Data, f_band, t0: float, n0: int, fd_rng, fdd_rng) -> vernier.Design:
    w0, w1 = data.window_gps
    p = {
        "schema": "vernier-plan/1",
        "meta": {"name": "test_followup_realfix"},
        "box": {"sky": {"ra": CASA_RA, "dec": CASA_DEC}, "ref_time_gps": 0.5 * (w0 + w1),
                "f": [float(f_band[0]), float(f_band[1])],
                "fd": {"rule": "range", "lo": float(fd_rng[0]), "hi": float(fd_rng[1])},
                "fdd": {"rule": "range", "lo": float(fdd_rng[0]), "hi": float(fdd_rng[1])}, "pad": "R2"},
        "data": dict(data.layout),
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": True, "tile": {"df_hz": float(f_band[1] - f_band[0]), "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": t0,
                     "segments": {"select": "central", "count": n0}, "P": 2, "cols": {"fd": 1, "fdd": 1}}],
        "stages": [{"k": 0, "T": t0, "L": n0 * t0, "N": n0, "spectra": "s0",
                    "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"}, "wander": {"delta": [0, 0], "J": 0},
                    "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                    "select": {"kind": "union_final", "x": 40.0, "alpha": 0.01}}],
        "rng": {"seed": 1, "generator": "philox4x32-10"},
    }
    planmod.validate(p)
    return vernier.Design.from_plan(p)


def _one(f, fd, fdd, stat) -> vernier.Candidates:
    return vernier.Candidates({"f": np.array([f]), "fd": np.array([fd]), "fdd": np.array([fdd]),
                               "stat": np.array([stat], dtype=np.float32), "tile_id": np.zeros(1, np.int32),
                               "chain": np.zeros((1, 1), np.float32)})


def test_metric_zoom_recovers_spindown_offset_coherent_r8():
    """N0 = 1 final stage with T_win / T0 = 8; candidate offset by ~0.4 of the plan.c cell in fd and fdd.

    The legacy zoom (fdd fixed, 9 fd columns over +-2/T0^2, one step to the whole window) loses ~90 % of the
    signal power (and its N0 = 1 rule, expected growth 1, cannot notice); the metric zoom (hierarchical, fd and fdd
    columns from the cell) recovers the expected power. On the old code the default followup() fails the
    recovered-power and fd/fdd assertions.
    """
    from vernier._followup import _eval_zoom_box

    f_band = (100.0, 100.25)
    base = vernier.Data.synthetic(f_band, duration_days=6.0, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, seed=7)
    w0, w1 = base.window_gps
    tref = 0.5 * (w0 + w1)
    t0 = ((w1 - w0) - 3600.0) / 8.0
    step = np.array([1.0 / (2 * t0), 2 * math.sqrt(M_DEF / (PI2 * t0 ** 4 / 180.0)),
                     2 * math.sqrt(M_DEF / (PI2 * t0 ** 6 / 4032.0))])
    f_t, fd_t, fdd_t = 100.12, -6.0e-9, 3.0e-18
    data = add_cw(base, f=f_t, h0=0.09, ref_time_gps=tref, fd=fd_t, fdd=fdd_t)
    c = (f_t, fd_t + 0.4 * step[1], fdd_t - 0.4 * step[2])
    st0, fb, _, _ = _eval_zoom_box(data, ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=tref,
                                   f_lo=c[0] - 1 / t0 - 1.2e-5, f_hi=c[0] + 1 / t0 + 1.2e-5,
                                   fd_lo=c[1], fd_hi=c[1], n_fd=1, fdd_lo=c[2], fdd_hi=c[2], n_fdd=1, n_seg=1, t_seg=t0)
    assert st0 > 50.0  # detected by the final stage
    design = _design(base, f_band, t0, 1, (fd_t - 1e3 * step[1], fd_t + 1e3 * step[1]),
                     (fdd_t - 1e3 * step[2], fdd_t + 1e3 * step[2]))
    cands = _one(fb, c[1], c[2], st0)
    legacy = vernier.followup(cands, data, design=design, check_single_detector=False, zoom_mode="legacy").candidates[0]
    metric = vernier.followup(cands, data, design=design, check_single_detector=False).candidates[0]
    # (W_z / W_0) sqrt(N0 / Nz) with N0 = Nz = 1; expected_growth carries the growth_confidence lower-bound factor
    w_ratio = metric.expected_growth * metric.sigma_initial / metric.sigma_initial_lower
    assert 0.0 < metric.sigma_initial_lower < metric.sigma_initial
    assert w_ratio > 7.0
    assert metric.verdict == "SURVIVED", metric
    assert metric.stat_zoom - 4.0 >= 0.6 * w_ratio * (st0 - 4.0)
    assert legacy.stat_zoom - 4.0 < 0.2 * w_ratio * (st0 - 4.0)  # documents the old defect
    assert metric.zoom_steps is not None and metric.zoom_steps >= 2
    assert metric.T_seg_zoom == pytest.approx((w1 - w0) - 3600.0)
    assert metric.growth_ratio >= 0.6 * metric.expected_growth
    assert metric.stat_zoom > 3.0 * legacy.stat_zoom
    assert abs(metric.fd_zoom - fd_t) < 0.5 * step[1] and abs(metric.fdd_zoom - fdd_t) < 0.5 * step[2]


def _track_data():
    return vernier.Data.synthetic((200.0, 200.05), duration_days=4.0, detectors=("H1", "L1"), T_sft=1800.0,
                                  sqrt_sn=1.0, seed=1)


def test_track_line_veto_graded_fraction():
    """A mask crossed by the candidate's track for ~15 % of the time is not a veto; ~60 % of the time is."""
    data = _track_data()
    w0, w1 = data.window_gps
    tref = 0.5 * (w0 + w1)
    f0, fd0 = 200.02, -1.0e-8  # 3.5 mHz drift over the window: the track is monotonic in f
    ti = _sft_track_inputs(data, data._resolve_timing((CASA_RA, CASA_DEC)))

    def track_quantile(q):
        vals = []
        for d in ti.values():
            dt = d["t_mid"] + d["delay"] - tref
            vals.append((f0 + fd0 * dt) * (1.0 + d["ddelay"]))
        return float(np.quantile(np.concatenate(vals), q))

    # masks over the low-frequency (late-time) end of the track, in both detectors, pad 0
    for q, expect_veto in ((0.15, False), (0.60, True)):
        f_hi = track_quantile(q)
        masks = [vernier.LineMask(d, f_hi - 0.01, f_hi) for d in ("H1", "L1")]
        phi, fr, share, _ = _line_track_fractions(ti, t_sft=data.T_sft, ref_time_gps=tref, f0=f0, fd0=fd0, fdd0=0.0,
                                                  masks=masks, pad_hz=0.0)
        assert phi == pytest.approx(q, abs=0.05)
        assert sum(share.values()) == pytest.approx(1.0)
        design_free = vernier.followup(_one(f0, fd0, 0.0, 60.0), data,
                                       target=vernier.Target(ra=CASA_RA, dec=CASA_DEC, f=(200.0, 200.05), age_yr=300.0),
                                       line_masks=masks, line_pad_hz=0.0, check_single_detector=False, zoom=False)
        c = design_free.candidates[0]
        assert c.line_fraction == pytest.approx(phi, abs=1e-3)
        assert (c.verdict == "VETO_LINE") is expect_veto, c
    # a time-limited mask outside the data's SFT times never vetoes; inside the whole window it does
    f_mid = track_quantile(0.5)
    wide = (f_mid - 0.01, f_mid + 0.01)
    off = [vernier.LineMask("H1", *wide, t_lo=w1 + 1e5, t_hi=w1 + 2e5)]
    on = [vernier.LineMask(d, *wide, t_lo=w0 - 1e4, t_hi=w1 + 1e4) for d in ("H1", "L1")]
    phi_off = _line_track_fractions(ti, t_sft=data.T_sft, ref_time_gps=tref, f0=f0, fd0=fd0, fdd0=0.0, masks=off,
                                    pad_hz=0.0)[0]
    phi_on = _line_track_fractions(ti, t_sft=data.T_sft, ref_time_gps=tref, f0=f0, fd0=fd0, fdd0=0.0, masks=on,
                                   pad_hz=0.0)[0]
    assert phi_off == 0.0
    assert phi_on == pytest.approx(1.0)


def _line_storm_candidates():
    # 25 well-separated loud clusters inside a known line region (200.30-200.60 Hz), one weaker real signal
    f = np.concatenate([200.31 + 0.01 * np.arange(25), [200.12]])
    st = np.concatenate([100.0 - np.arange(25), [50.0]]).astype(np.float32)
    n = f.size
    return vernier.Candidates({"f": f, "fd": np.zeros(n), "fdd": np.zeros(n), "stat": st,
                               "tile_id": np.zeros(n, np.int32), "chain": np.zeros((n, 1), np.float32)})


def test_cap_after_cheap_vetoes():
    """25 line clusters outrank a real signal: the old order drops the signal silently, the new order keeps it."""
    cands = _line_storm_candidates()
    lines = [vernier.LineMask("H1", 200.30, 200.60)]
    old = vernier.followup(cands, None, line_masks=lines, cluster_df_hz=1e-3, doppler_veto=False, max_clusters=20,
                           cap_before_vetoes=True, line_veto="doppler")
    assert all(abs(c.f - 200.12) > 1e-6 for c in old.candidates)  # silently capped
    assert old.n_capped == 0
    new = vernier.followup(cands, None, line_masks=lines, cluster_df_hz=1e-3, doppler_veto=False, max_clusters=20)
    sig = [c for c in new.candidates if abs(c.f - 200.12) < 1e-6]
    assert len(sig) == 1 and sig[0].verdict == "SURVIVED"
    assert sum(c.verdict == "VETO_LINE" for c in new.candidates) == 25
    assert new.n_capped == 0


def test_cap_is_reported():
    """Without lines, 26 clusters and max_clusters = 20: 6 are listed as CAPPED with a warning (never silent)."""
    cands = _line_storm_candidates()
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        fu = vernier.followup(cands, None, cluster_df_hz=1e-3, max_clusters=20)
    assert fu.n_capped == 6 and len(fu.capped) == 6
    assert any("CAPPED" in str(x.message) for x in w)
    assert fu.n_clusters == 26
    assert [c.verdict for c in fu.candidates].count("SURVIVED") == 20
    # per-band cap: 0.1 Hz bands -> 200.1 band keeps the signal, 200.3/200.4/200.5 bands cap at 3 each
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        fu_b = vernier.followup(cands, None, cluster_df_hz=1e-3, max_clusters=3, cap_band_hz=0.1)
    assert [c.verdict for c in fu_b.candidates if abs(c.f - 200.12) < 1e-6] == ["SURVIVED"]
    assert fu_b.n_capped == 25 - 3 * 3


def test_zoom_region_bounds_age_box_and_drift_fallback():
    """The metric zoom's region is bounded by the design's age box (fd in [-f/tau, 0], fdd in [0, k f/tau^2]) and,
    without a design, by a 0.02 Hz drift over the window (unbounded unresolved fdd drifted out of band at r = 32)."""
    from vernier._followup import _box_bounds, _drift_bounds

    data = _track_data()
    d = _design(data, (200.0, 200.05), 86400.0, 1, (-1e-9, 0.0), (0.0, 1e-18))
    d.raw_plan["box"]["fd"] = {"rule": "age", "tau_s": 1e10}
    d.raw_plan["box"]["fdd"] = {"rule": "age", "k_hi": 5.0, "tau_s": 1e10}
    b = _box_bounds(d)
    assert b[0] is None
    assert b[1] == pytest.approx((-200.05 / 1e10, 0.0))
    assert b[2] == pytest.approx((0.0, 5.0 * 200.05 / 1e20))
    dr = _drift_bounds((200.0, -1e-9, 0.0), 1e6, 0.02)
    assert dr[1][1] - dr[1][0] == pytest.approx(2 * 2 * 0.02 / 1e6)
    assert dr[2][1] == pytest.approx(8 * 0.02 / 1e12)
