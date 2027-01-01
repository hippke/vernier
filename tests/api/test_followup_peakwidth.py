# SPDX-License-Identifier: GPL-3.0-or-later
"""Peak-width / volume-compression probe in followup() (Martins et al. 2025, arXiv 2508.18204)."""
from __future__ import annotations

import math

import numpy as np
import pytest

import vernier
from vernier import ephem
from vernier import plan as planmod
from vernier._followup import PEAK_WIDTH_EDGE_MAX, PEAK_WIDTH_MAX, _peak_width_probe

from cw_sft_inject import CASA_DEC, CASA_RA, add_cw

F_BAND = (100.0, 100.25)
TAU = 330 * 3.156e7


def _design(data: vernier.Data, t0: float, n0: int) -> vernier.Design:
    w0, w1 = data.window_gps
    p = {
        "schema": "vernier-plan/1",
        "meta": {"name": "test_followup_peakwidth"},
        "box": {"sky": {"ra": CASA_RA, "dec": CASA_DEC}, "ref_time_gps": 0.5 * (w0 + w1),
                "f": [F_BAND[0], F_BAND[1]], "fd": {"rule": "age", "tau_s": TAU},
                "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": TAU}, "pad": "R2"},
        "data": dict(data.layout),
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": True, "tile": {"df_hz": F_BAND[1] - F_BAND[0], "halo_hz": "auto"}},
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


def _add_transient_line(data: vernier.Data, *, f_line: float, amp: float, on: tuple[float, float], phase_seed: int):
    """Detector-frame static line (no Doppler, no antenna pattern) in every detector, on only during ``on``."""
    rng = np.random.default_rng(phase_seed)
    t_sft = float(data.T_sft)
    blocks = []
    for det in data.detectors:
        arr = data._arrays_by_det[det]
        bins = np.asarray(arr["bins"], dtype=np.complex64).copy()
        ts = np.asarray(arr["t_start"], dtype=np.float64)
        k0 = int(arr["k0"])
        freqs = (k0 + np.arange(bins.shape[1])) / t_sft
        t_mid = ts + 0.5 * t_sft
        phi = 2.0 * math.pi * f_line * t_mid + rng.uniform(0.0, 2.0 * math.pi)
        amp_c = 0.5 * t_sft * amp * np.exp(1j * np.mod(phi, 2.0 * math.pi))
        k_ctr = int(round(f_line * t_sft)) - k0
        ks = k_ctr + np.arange(-8, 9)
        x = (freqs[ks] - f_line) * t_sft
        kern = np.sinc(x) * (1.0 - 2.0 * ((ks + k0) % 2))  # LAL SFT kernel sinc(x) (-1)^k, k absolute
        for i in np.flatnonzero((t_mid >= on[0]) & (t_mid < on[1])):
            bins[i, ks] += (amp_c[i] * kern).astype(np.complex64)
        blocks.append({"detector": det, "T_sft": t_sft, "k0": k0, "t_start": ts, "bins": bins})
    return vernier.Data.from_arrays(blocks, noise=data.noise, sqrt_sn=data.sqrt_sn, masks=data.masks,
                                    timing=data._timing, band=data.band, window_gps=data.window_gps)


def _line_track_template(data: vernier.Data, f_line: float, tref: float, on: tuple[float, float]):
    """Best-matching (f, fd, fdd) of a detector-frame line: its SSB-frame track fitted at ``tref``."""
    tt, ff = [], []
    for det, tab in zip(data.detectors, data._resolve_timing((CASA_RA, CASA_DEC))):
        tm = np.asarray(data._arrays_by_det[det]["t_start"]) + 0.5 * data.T_sft
        tm = tm[(tm >= on[0]) & (tm < on[1])]
        dl, ddl, _, _ = ephem.evaluate(tab, tm)
        tt.append(tm + dl - tref)
        ff.append(f_line / (1.0 + ddl))
    co = np.polyfit(np.concatenate(tt), np.concatenate(ff), 2)
    return float(co[2]), float(np.clip(co[1], -F_BAND[1] / TAU, 0.0)), float(np.clip(2 * co[0], 0.0, 5 * F_BAND[1] / TAU ** 2))


def _signal_case(seed: int = 7, h0: float = 0.05):
    base = vernier.Data.synthetic(F_BAND, duration_days=6, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, seed=seed)
    w0, w1 = base.window_gps
    tref = 0.5 * (w0 + w1)
    t0 = ((w1 - w0) - 3600.0) / 2.0  # N0 = 1, r = 2
    f, fd, fdd = 100.12, -1.5e-9, 2.0e-18
    data = add_cw(base, f=f, h0=h0, ref_time_gps=tref, fd=fd, fdd=fdd)
    from vernier._followup import _eval_zoom_box
    st0, fb, _, _ = _eval_zoom_box(data, ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=tref, f_lo=f - 2.0 / t0,
                                   f_hi=f + 2.0 / t0, fd_lo=fd, fd_hi=fd, n_fd=1, fdd_lo=fdd, fdd_hi=fdd, n_fdd=1,
                                   n_seg=1, t_seg=t0)
    return data, _design(base, t0, 1), _one(fb, fd, fdd, st0), tref, t0


def test_probe_signal_volume_matches_metric_expectation():
    """A CW signal's posterior volume at the zoom's final coherence time is the metric's (2 pi / rho^2)^(d/2)."""
    data, des, cands, _, _ = _signal_case()
    fu = vernier.followup(cands, data, design=des, check_single_detector=False, peak_width="veto")
    c = fu.candidates[0]
    assert c.verdict == "SURVIVED", c.veto_reason
    assert c.peak_volume_ratio is not None and 0.6 <= c.peak_volume_ratio <= 1.6, c.peak_volume_ratio
    assert c.peak_volume_ratio <= PEAK_WIDTH_MAX
    assert c.peak_edge_fraction < 0.2 and c.peak_resolved
    assert c.peak_dims == "f,fd"  # fdd unresolved within the age box at T = 6 d: held at the peak value
    assert c.peak_rho2 > 100.0
    assert "peak_volume_ratio" in c.to_dict()


def test_probe_measure_mode_does_not_change_verdicts():
    data, des, cands, _, _ = _signal_case(seed=11, h0=0.04)
    off = vernier.followup(cands, data, design=des, check_single_detector=False).candidates[0]
    mea = vernier.followup(cands, data, design=des, check_single_detector=False, peak_width="measure").candidates[0]
    assert off.peak_volume_ratio is None and mea.peak_volume_ratio is not None
    assert (off.verdict, off.stat_zoom, off.f_zoom) == (mea.verdict, mea.stat_zoom, mea.f_zoom)


def test_probe_flags_time_limited_line():
    """A detector-frame line in both detectors, on for 35 % of the window, probed at its fitted track template: the
    time-limited feature is a ridge along the f-fd degeneracy that leaves the +-5 sigma probe box (edge mass ~1,
    truncated volume), which the edge criterion vetoes; a CW of similar rho^2 stays inside (edge ~1e-3, R ~1).
    Calibration: signals R max 2.10, edge max 0.19 (1407 injections)."""
    base = vernier.Data.synthetic(F_BAND, duration_days=6, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, seed=5)
    w0, w1 = base.window_gps
    tref = 0.5 * (w0 + w1)
    on = (w0 + 0.30 * (w1 - w0), w0 + 0.65 * (w1 - w0))
    data = _add_transient_line(base, f_line=100.13, amp=0.6, on=on, phase_seed=3)
    f, fd, fdd = _line_track_template(data, 100.13, tref, on)
    t_win = (w1 - w0) - 3600.0
    # stat deliberately overstated (the probe re-sizes its grid from its own maximum)
    r = _peak_width_probe(data, ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=tref, peak=(f, fd, fdd), stat=2000.0,
                          t_seg=t_win, n_seg=1, bounds=[None, (-F_BAND[1] / TAU, 0.0), (0.0, 5 * F_BAND[1] / TAU ** 2)])
    assert r is not None and r.resolved
    assert r.volume_ratio > PEAK_WIDTH_MAX or r.edge_fraction > PEAK_WIDTH_EDGE_MAX, r
    # the same probe on a CW stays inside both limits
    data_s, des_s, cands_s, _, _ = _signal_case()
    c = vernier.followup(cands_s, data_s, design=des_s, check_single_detector=False, peak_width="measure").candidates[0]
    assert c.peak_volume_ratio < PEAK_WIDTH_MAX and c.peak_edge_fraction < PEAK_WIDTH_EDGE_MAX


def test_peak_width_veto_verdict_and_argument_check():
    data, des, cands, _, _ = _signal_case()
    # a threshold below the signal's own ratio forces the veto path
    c = vernier.followup(cands, data, design=des, check_single_detector=False, peak_width="veto",
                         peak_width_max=0.01).candidates[0]
    assert c.verdict == "VETO_PEAK_WIDTH" and "posterior volume" in c.veto_reason
    fu = vernier.followup(cands, data, design=des, check_single_detector=False, peak_width="veto", peak_width_max=0.01)
    assert len(fu.vetoed) == 1 and not fu.survivors
    with pytest.raises(ValueError, match="peak_width"):
        vernier.followup(cands, data, design=des, peak_width="on")


def test_single_detector_veto_on_sft_file_data(tmp_path):
    """Regression (found on real O4a data): the single-detector view of SFT-file-backed Data used a
    non-existent ``data.sft_paths`` attribute (AttributeError)."""
    base = vernier.Data.synthetic(F_BAND, duration_days=2, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, seed=2)
    paths = base.to_sfts(tmp_path)
    fdata = vernier.Data.from_sfts(*paths, band=F_BAND, detectors=("H1", "L1"), noise="known", sqrt_sn=1.0,
                                   timing="analytic")
    w0, w1 = fdata.window_gps
    t0 = (w1 - w0) - 3600.0
    des = _design(fdata, t0, 1)
    fu = vernier.followup(_one(100.12, -1e-9, 0.0, 30.0), fdata, design=des, zoom=False, check_single_detector=True)
    c = fu.candidates[0]
    assert set(c.single_det_stats) == {"H1", "L1"}


def test_eval_zoom_box_one_fd_column_with_fdd_columns():
    """Regression: one fd column (degenerate fd range) with several fdd columns gave VN_EINVAL (bank.c
    bank_gen needs an fd step when it steps in fdd); the metric zoom can ask for that shape on fixed-fd boxes.
    _eval_zoom_box now gives the single column a 1e-6-cell width: the column stays at fd_c and every fdd column
    matches its own single-column evaluation (fp32 rounding of the tile-centre dechirp)."""
    from vernier._followup import _eval_zoom_box
    base = vernier.Data.synthetic(F_BAND, duration_days=3, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, seed=2)
    w0, w1 = base.window_gps
    tref = 0.5 * (w0 + w1)
    t = (w1 - w0) - 3600.0
    data = add_cw(base, f=100.12, h0=0.08, ref_time_gps=tref, fd=-1e-9, fdd=1e-17)
    kw = dict(ra_rad=CASA_RA, dec_rad=CASA_DEC, ref_time_gps=tref, f_lo=100.1199, f_hi=100.1201, n_seg=1, t_seg=t,
              p_fft=4, return_all=True)
    fa, fda, fdda, sa = _eval_zoom_box(data, fd_lo=-1e-9, fd_hi=-1e-9, n_fd=1, fdd_lo=0.0, fdd_hi=3e-17, n_fdd=3, **kw)
    assert np.all(fda == -1e-9)
    cols = np.unique(fdda)
    assert cols.size == 3
    for c in cols:
        fb, _, _, sb = _eval_zoom_box(data, fd_lo=-1e-9, fd_hi=-1e-9, n_fd=1, fdd_lo=c, fdd_hi=c, n_fdd=1, **kw)
        m = fdda == c
        assert m.sum() == sb.size
        np.testing.assert_allclose(np.sort(sa[m]), np.sort(sb), rtol=1e-4, atol=1e-3)
