# SPDX-License-Identifier: GPL-3.0-or-later
"""Segment ranking shared by the engine and Python, the engine's segment report, and the followup W0 guard.

The providers partition the band series (the data's SSB span on the tile's dt grid), not the window. With the
reference time at the window centre and an even partition, the two central segments were "equidistant" only up to
that grid offset, which decided the engine's pick (Roemer delay, dt snapping), while followup predicted the other
segment from the window: on gapped data W0 was taken on a nearly empty segment and real signals were rejected
(5 / 584 on the O3 gap pattern).
"""
from __future__ import annotations

import math

import numpy as np
import pytest

import vernier
from vernier import gap_law, lowlevel
from vernier import plan as planmod
from vernier._followup import (_eval_zoom_box, _engine_layout, _layout_weight, _segment_layout,
                               _sft_track_inputs)

from cw_sft_inject import CASA_DEC, CASA_RA, add_cw

F_BAND = (100.0, 100.25)
TAU = 330 * 3.156e7


def _ll():
    try:
        return lowlevel.load()
    except Exception as e:  # pragma: no cover
        pytest.skip(f"libvernier not available: {e}")


def _c_central(ll, t0, n_samp, dt, ref, t_seg, count, kind="central"):
    """t_mid of the segments vn_spectra_segments resolves on a header-only band series (relative to ref)."""
    ffi = ll.ffi
    sp = ffi.new("vn_spectra_spec *")
    sp.kind = ll.consts["VN_SPEC_FFT_SEG"]   # no single-span special case (fstat_seg reports t_mid 0 there)
    sp.T_seg = float(t_seg)
    sp.segments.kind = ll.consts["VN_SEGSEL_CENTRAL" if kind == "central" else "VN_SEGSEL_ALL"]
    sp.segments.count = int(count)
    sp.n_seg = int(count)
    bs = ffi.new("vn_bandseries *")
    bs.n_det, bs.n_chan, bs.n_samp, bs.stride = 1, 1, int(n_samp), int(n_samp)
    bs.t0_gps, bs.dt, bs.ref_time_gps = float(t0), float(dt), float(ref)
    tm = ffi.new("double[]", 4096)
    n = ll.lib.vn_spectra_segments(sp, bs, tm, 4096)
    assert n >= 0
    return np.array([tm[i] for i in range(n)])


def _py_central(t0, n_samp, dt, ref, t_seg, count):
    t_bs = n_samp * dt
    n_total = int(math.floor(t_bs / t_seg + 1e-9))
    t_part0 = t0 + 0.5 * (t_bs - n_total * t_seg) if t_bs >= n_total * t_seg else t0
    mids = t_part0 + (np.arange(n_total) + 0.5) * t_seg
    return mids[np.asarray(gap_law.central_segments(t_part0, t_seg, ref, n_total, count), dtype=np.int64)] - ref


def test_rule_python_c_agree_over_many_layouts():
    """spectra.c resolve_segments and gap_law.central_segments (the shared engine / certificate rule, used by
    followup._segment_layout) pick the same segments on 3000 random partitions, two thirds of them with the reference
    time placed exactly or nearly (inside / outside the snap radius) on a tie."""
    ll = _ll()
    rng = np.random.default_rng(7)
    n_tie = 0
    for it in range(3000):
        t_seg = float(rng.choice([1800.0, 7200.0, 64350.0, 2.03e6])) * float(rng.uniform(0.7, 1.3))
        n_total = int(rng.integers(1, 24))
        dt = float(rng.choice([0.8, 15.7, 893.75])) if t_seg > 5000 else 0.8
        t0 = 1.3e9 + float(rng.uniform(0, 3e7))
        n_samp = int(math.ceil((n_total * t_seg + float(rng.uniform(0, 0.9)) * t_seg) / dt))
        t_bs = n_samp * dt
        nt = int(math.floor(t_bs / t_seg + 1e-9))
        t_part0 = t0 + 0.5 * (t_bs - nt * t_seg)
        mode = it % 3
        if mode == 0:
            ref = t0 + float(rng.uniform(0, t_bs))
        else:  # on a segment boundary (a mirror pair), shifted by 0, a fraction of the tolerance or just past it
            g = int(rng.integers(0, nt + 1))
            tol = max(gap_law.SEG_TIE_SNAP_REL * t_seg, gap_law.SEG_TIE_SNAP_S)   # tie snap radius
            shift = float(rng.choice([0.0, 1e-7, 0.3 * tol, 0.9 * tol, 1.1 * tol, 3.0 * tol, 447.0])) * rng.choice([-1, 1])
            ref = t_part0 + g * t_seg + shift
            n_tie += 1
        count = int(rng.integers(1, nt + 1))
        c = _c_central(ll, t0, n_samp, dt, ref, t_seg, count)
        p = _py_central(t0, n_samp, dt, ref, t_seg, count)
        assert c.shape == p.shape
        gc = np.rint((c + ref - t_part0) / t_seg - 0.5).astype(int)   # selected segment indices
        gp = np.rint((p + ref - t_part0) / t_seg - 0.5).astype(int)
        assert np.array_equal(gc, gp), (it, t_seg, nt, count, ref - t_part0, gc, gp)
    assert n_tie >= 1900


def test_tie_rule_snap_and_grid_offset():
    """Even partition: refTime within the tie snap radius (max(1e-3 T_seg, 10 s) = 64 s here) of its centre ->
    the earlier central segment; the original reproducer's 447 s band-series grid offset is outside it -> the nearer
    segment. So the engine's pick on gapped data is not predictable from the window, and followup must take W0 from
    the engine's report."""
    ll = _ll()
    t_seg, dt = 64350.0, 893.75
    t0 = 1368972949.25
    n_samp = 585
    t_bs = n_samp * dt
    t_part0 = t0 + 0.5 * (t_bs - 8 * t_seg)
    centre = t_part0 + 4 * t_seg
    for off in (-60.0, -1e-7, 0.0, 1e-7, 60.0):
        assert np.allclose(_c_central(ll, t0, n_samp, dt, centre + off, t_seg, 1),
                           [3.5 * t_seg + t_part0 - centre - off])
    for off, g in ((-447.0, 3), (447.0, 4), (-70.0, 3), (70.0, 4)):
        assert np.allclose(_c_central(ll, t0, n_samp, dt, centre + off, t_seg, 1),
                           [(g + 0.5) * t_seg + t_part0 - centre - off])


def _synthetic(seed, days=6.0):
    return vernier.Data.synthetic(F_BAND, duration_days=days, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0,
                                  seed=seed)


def _keep(base: vernier.Data, keep_fn) -> vernier.Data:
    blocks = []
    for det in base.detectors:
        a = base._arrays_by_det[det]
        ts = np.asarray(a["t_start"], dtype=np.float64)
        m = keep_fn(det, ts)
        blocks.append({"detector": det, "T_sft": float(base.T_sft), "k0": int(a["k0"]), "t_start": ts[m],
                       "bins": np.asarray(a["bins"])[m].astype(np.complex64)})
    return vernier.Data.from_arrays(blocks, noise=base.noise, sqrt_sn=base.sqrt_sn, timing=base._timing,
                                    band=base.band, window_gps=base.window_gps)


def _plan(data, ref, t_seg, n_seg, f=(100.10, 100.11)):
    w0, w1 = data.window_gps
    p = {"schema": "vernier-plan/1", "meta": {"name": "test_followup_segments"},
         "box": {"sky": {"ra": CASA_RA, "dec": CASA_DEC}, "ref_time_gps": float(ref), "f": [f[0], f[1]],
                 "fd": {"rule": "range", "lo": -1e-10, "hi": -1e-10}, "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
                 "pad": "R2"},
         "data": dict(data.layout),
         "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                  "merge_detectors": True, "tile": {"df_hz": f[1] - f[0], "halo_hz": "auto"}},
         "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": float(t_seg),
                      "segments": {"select": "central", "count": int(n_seg)}, "P": 2, "cols": {"fd": 1, "fdd": 1}}],
         "stages": [{"k": 0, "T": float(t_seg), "L": n_seg * float(t_seg), "N": int(n_seg), "spectra": "s0",
                     "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"}, "wander": {"delta": [0, 0], "J": 0},
                     "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                     "select": {"kind": "union_final", "x": 40.0, "alpha": 0.01}}],
         "rng": {"seed": 1, "generator": "philox4x32-10"}}
    planmod.validate(p)
    return p


def _mask_signal(base: vernier.Data, sig: vernier.Data, keep_fn) -> vernier.Data:
    """base + (sig - base) on the SFTs where keep_fn(t_start) is True."""
    blocks = []
    for det in base.detectors:
        a0, a1 = base._arrays_by_det[det], sig._arrays_by_det[det]
        ts = np.asarray(a0["t_start"], dtype=np.float64)
        m = keep_fn(ts)
        d = (np.asarray(a1["bins"]) - np.asarray(a0["bins"])) * m[:, None]
        blocks.append({"detector": det, "T_sft": float(base.T_sft), "k0": int(a0["k0"]), "t_start": ts,
                       "bins": (np.asarray(a0["bins"]) + d).astype(np.complex64)})
    return vernier.Data.from_arrays(blocks, noise=base.noise, sqrt_sn=base.sqrt_sn, timing=base._timing,
                                    band=base.band, window_gps=base.window_gps)


@pytest.mark.parametrize("case", ["full", "gap_start", "gap_mid"])
def test_engine_report_is_what_the_engine_uses(case):
    """vn_x_plan_segments names the segments the executor uses: a signal kept only in the SFTs overlapping them
    (+-1200 s: resampler support) gives the full 2F, a signal kept only in the SFTs clear of them (same margin) gives
    the noise 2F (gapped edges move the band
    series, so the window prediction can be off there)."""
    _ll()
    base = _synthetic(11)
    w0, w1 = base.window_gps
    ref = 0.5 * (w0 + w1)
    if case == "gap_start":
        data0 = _keep(base, lambda det, ts: ts >= w0 + 0.6 * 86400.0)
    elif case == "gap_mid":
        data0 = _keep(base, lambda det, ts: (np.abs(ts - ref - 0.3 * 86400) > 0.4 * 86400))
    else:
        data0 = base
    f_t = 100.1234
    sig = add_cw(data0, f=f_t, h0=0.6, ref_time_gps=ref, fd=0.0, fdd=0.0, cosi=0.5, psi=0.2, phi0=0.7)
    for t_seg, n_seg in ((((w1 - w0) - 3600.0) / 8, 1), (((w1 - w0) - 3600.0) / 10, 3)):
        kw = dict(ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=ref, f_lo=f_t - 2 / t_seg, f_hi=f_t + 2 / t_seg,
                  fd_lo=0.0, fd_hi=0.0, n_fd=1, fdd_lo=0.0, fdd_hi=0.0, n_fdd=1, n_seg=n_seg, t_seg=t_seg)
        lay = _eval_zoom_box(sig, **kw, layout_only=True)
        assert lay is not None and lay.shape == (n_seg, 2)
        assert np.all(np.diff(lay, axis=1) > 0.99 * t_seg)
        t_sft = float(base.T_sft)

        def near(ts, pad):
            m = np.zeros(ts.size, dtype=bool)
            for a, b in lay:
                m |= (ts + t_sft > a - pad) & (ts < b + pad)
            return m
        full = _eval_zoom_box(sig, **kw)[0]
        inside = _eval_zoom_box(_mask_signal(data0, sig, lambda ts: near(ts, 1200.0)), **kw)[0]
        outside = _eval_zoom_box(_mask_signal(data0, sig, lambda ts: ~near(ts, 1200.0)), **kw)[0]
        noise = _eval_zoom_box(data0, **kw)[0]
        assert full - noise > 150.0, (case, t_seg, full, noise)
        # the resampler's taps reach a few samples (dt ~ 900 s) past a segment edge: allow 1 % of the excess
        assert abs(inside - full) < 0.01 * (full - noise), (case, t_seg, lay - w0)
        assert abs(outside - noise) < 0.01 * (full - noise), (case, t_seg, lay - w0)


def _gapped_tie_trial():
    """6-d H1 + L1 window, ref at its centre, final stage T0 = (W - 1 h) / 8 (even partition, tie at ref): segment 3
    (just before ref) keeps only 2 SFTs per detector, segment 4 (just after) is complete."""
    base = _synthetic(4242)
    w0, w1 = base.window_gps
    ref = 0.5 * (w0 + w1)
    t0 = ((w1 - w0) - 3600.0) / 8
    lo = ref - t0

    def keep(det, ts):
        tm = ts + 900.0
        inside = (tm >= lo) & (tm < ref)
        k = np.flatnonzero(inside)
        m = ~inside
        m[k[:2]] = True
        return m
    return _keep(base, keep), ref, t0


def test_window_prediction_vs_engine_report():
    """On the gapped even partition the window prediction names the sparse earlier segment (exact tie -> lower
    index); the engine's band series is offset from the window, so it may use the other one. The engine report is
    the one the masked-injection test above verifies; W0 must come from it, not from the window."""
    data, ref, t0 = _gapped_tie_trial()
    lay_py = _segment_layout(data, ref, t0, 1)
    assert lay_py[0, 1] == pytest.approx(ref)               # exact tie in the window frame: the earlier segment
    lay_c = _eval_zoom_box(data, ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=ref, f_lo=100.12 - 1 / t0,
                           f_hi=100.12 + 1 / t0, fd_lo=-1e-10, fd_hi=-1e-10, n_fd=1, fdd_lo=0.0, fdd_hi=0.0, n_fdd=1,
                           n_seg=1, t_seg=t0, layout_only=True)
    assert lay_c is not None and lay_c.shape == (1, 2)
    assert abs(float(lay_c[0, 1] - lay_c[0, 0]) - t0) < 1e3
    # one of the two central segments, on the engine's grid (offset well below a segment)
    assert min(abs(float(lay_c[0, 0]) - (ref - t0)), abs(float(lay_c[0, 0]) - ref)) < 0.1 * t0


def test_gapped_tie_signal_survives_followup():
    """Reproducer class (found on real data): a loud signal on gapped data with a central-segment tie survives the metric zoom (before
    the fix: W0 on the wrong segment, expected growth ~20x too high, REJECTED_ZOOM)."""
    data0, ref, t0 = _gapped_tie_trial()
    f_t, fd_t, fdd_t = 100.1234, -3.0e-10, 0.0
    data = add_cw(data0, f=f_t, h0=0.6, ref_time_gps=ref, fd=fd_t, fdd=fdd_t, cosi=0.3, psi=0.4, phi0=1.0)
    w0, w1 = data.window_gps
    p = {"schema": "vernier-plan/1", "meta": {"name": "t"},
         "box": {"sky": {"ra": CASA_RA, "dec": CASA_DEC}, "ref_time_gps": ref, "f": [F_BAND[0], F_BAND[1]],
                 "fd": {"rule": "age", "tau_s": TAU}, "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": TAU}, "pad": "R2"},
         "data": dict(data0.layout),
         "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                  "merge_detectors": True, "tile": {"df_hz": F_BAND[1] - F_BAND[0], "halo_hz": "auto"}},
         "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": t0,
                      "segments": {"select": "central", "count": 1}, "P": 2, "cols": {"fd": 1, "fdd": 1}}],
         "stages": [{"k": 0, "T": t0, "L": t0, "N": 1, "spectra": "s0",
                     "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"}, "wander": {"delta": [0, 0], "J": 0},
                     "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                     "select": {"kind": "union_final", "x": 40.0, "alpha": 0.01}}],
         "rng": {"seed": 1, "generator": "philox4x32-10"}}
    planmod.validate(p)
    design = vernier.Design.from_plan(p)
    st0, fb, fdb, fddb = _eval_zoom_box(data, ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=ref,
                                        f_lo=f_t - 1 / t0, f_hi=f_t + 1 / t0, fd_lo=fd_t, fd_hi=fd_t, n_fd=1,
                                        fdd_lo=0.0, fdd_hi=0.0, n_fdd=1, n_seg=1, t_seg=t0)
    assert st0 > 30.0
    cands = vernier.Candidates({"f": np.array([fb]), "fd": np.array([fdb]), "fdd": np.array([fddb]),
                                "stat": np.array([st0], dtype=np.float32), "tile_id": np.zeros(1, np.int32),
                                "chain": np.zeros((1, 1), np.float32)})
    fu = vernier.followup(cands, data, design=design, check_single_detector=False, zoom_factor=8, threads=1)
    x = fu.candidates[0]
    assert x.verdict == "SURVIVED", x.veto_reason
    assert x.growth_ratio >= 0.5 * x.expected_growth


def test_ncx2_lower_bound_and_growth_rule():
    """Followup growth check: the expected growth starts from the growth_confidence lower bound of the initial
    noncentrality. The bound is exact (P(X >= x | lambda_lo) = 1 - conf), 0 when noise alone reaches x that often,
    below the point estimate x - dof for signals near threshold, and growth_confidence=None is the previous point-estimate rule."""
    from scipy.stats import chi2, ncx2

    from vernier._followup import GROWTH_CONFIDENCE, _ncx2_lower

    assert GROWTH_CONFIDENCE == 0.99
    for x, dof in ((50.0, 4), (51.8, 4), (200.0, 4), (90.0, 16)):
        lam = _ncx2_lower(x, dof, 0.99)
        assert ncx2.sf(x, dof, lam) == pytest.approx(0.01, abs=1e-6)
        assert 0.0 < lam < x - dof
    assert _ncx2_lower(chi2.isf(0.02, 4), 4, 0.99) == 0.0
    # the Cg calibration case (2F0 51.8, true rho^2_0 ~ 24 from the zoom): the bound is below the truth
    assert _ncx2_lower(51.8, 4, 0.99) < 24.0
    with pytest.raises(ValueError):
        vernier.followup(vernier.Candidates({"f": np.array([100.1]), "fd": np.array([0.0]), "fdd": np.array([0.0]),
                                             "stat": np.array([60.0], dtype=np.float32),
                                             "tile_id": np.zeros(1, np.int32), "chain": np.zeros((1, 1), np.float32)}),
                         None, growth_confidence=1.5)
