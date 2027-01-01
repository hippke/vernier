# SPDX-License-Identifier: GPL-3.0-or-later
"""Antenna-pattern single-detector consistency test of vernier.followup (single_detector="consistency")."""
import math

import numpy as np
import pytest

import vernier
from vernier import plan as planmod
from vernier._followup import _sd_pair_lr, _sft_inv_noise

from cw_sft_inject import add_cw, CASA_RA, CASA_DEC

F_BAND = (100.0, 100.25)


def _design(data, t0, n0):
    w0, w1 = data.window_gps
    p = {"schema": "vernier-plan/1", "meta": {"name": "sdveto_test"},
         "box": {"sky": {"ra": CASA_RA, "dec": CASA_DEC}, "ref_time_gps": 0.5 * (w0 + w1),
                 "f": list(F_BAND), "fd": {"rule": "range", "lo": -2e-9, "hi": 0.0},
                 "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "pad": "R2"},
         "data": dict(data.layout),
         "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                  "merge_detectors": True, "tile": {"df_hz": F_BAND[1] - F_BAND[0], "halo_hz": "auto"}},
         "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": t0,
                      "segments": {"select": "central", "count": n0}, "P": 2, "cols": {"fd": 1, "fdd": 1}}],
         "stages": [{"k": 0, "T": t0, "L": n0 * t0, "N": n0, "spectra": "s0",
                     "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"}, "wander": {"delta": [0, 0], "J": 0},
                     "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                     "select": {"kind": "union_final", "x": 40.0, "alpha": 0.01}}],
         "rng": {"seed": 1, "generator": "philox4x32-10"}}
    planmod.validate(p)
    return vernier.Design.from_plan(p)


def _one(f, fd, fdd, stat):
    return vernier.Candidates({"f": np.array([f]), "fd": np.array([fd]), "fdd": np.array([fdd]),
                               "stat": np.array([stat], dtype=np.float32), "tile_id": np.zeros(1, np.int32),
                               "chain": np.zeros((1, 1), np.float32)})


def _h1_line(data, f_line, amp):
    """Detector-frame sinusoid in H1 only (LAL SFT bin kernel sinc(x) (-1)^k)."""
    t_sft = float(data.T_sft)
    blocks = []
    for det in data.detectors:
        arr = data._arrays_by_det[det]
        bins = np.asarray(arr["bins"], dtype=np.complex64).copy()
        ts = np.asarray(arr["t_start"], dtype=np.float64)
        if det == "H1":
            k0 = int(arr["k0"])
            t_mid = ts + 0.5 * t_sft
            amp_c = 0.5 * t_sft * amp * np.exp(1j * np.mod(2 * math.pi * f_line * t_mid, 2 * math.pi))
            kc = int(round(f_line * t_sft)) - k0
            for off in range(-8, 9):
                k = kc + off
                x = ((k0 + k) / t_sft - f_line) * t_sft
                bins[:, k] += (amp_c * np.sinc(x) * (1.0 - 2.0 * ((k0 + k) % 2))).astype(np.complex64)
        blocks.append({"detector": det, "T_sft": t_sft, "k0": int(arr["k0"]), "t_start": ts, "bins": bins})
    return vernier.Data.from_arrays(blocks, noise=data.noise, sqrt_sn=data.sqrt_sn, masks=data.masks,
                                    timing=data._timing, band=data.band, window_gps=data.window_gps)


def test_pair_lr_cone():
    kh, kl = np.diag([1.0, 2.0]), np.diag([2.0, 1.0])  # ratio range [0.5, 2]
    assert _sd_pair_lr(60.0, 60.0, kh, kl, 4, 0.0)[0] == 0.0            # inside the cone
    assert _sd_pair_lr(4.0, 4.0, kh, kl, 4, 0.0)[0] == 0.0              # noise in both
    lr, share, lo, hi = _sd_pair_lr(200.0, 4.0, kh, kl, 4, 0.0)          # H1 only
    assert lr > 30.0 and share > 0.95 and abs(lo - 1 / 3) < 1e-9 and abs(hi - 2 / 3) < 1e-9
    assert abs(_sd_pair_lr(4.0, 200.0, kh, kl, 4, 0.0)[0] - lr) < 1e-6   # symmetric cone, mirrored data
    assert _sd_pair_lr(200.0, 4.0, kh, kl, 4, 0.5)[0] < lr                # tolerance widens the cone
    # a noise-level detector next to a moderate one: never significant (the noise detector's interval covers the cone)
    assert _sd_pair_lr(30.0, 8.0, kh, kl, 4, 0.25)[0] < 9.5


def test_inv_noise_known_and_running_median():
    d = vernier.Data.synthetic(F_BAND, duration_days=1, detectors=("H1", "L1"), sqrt_sn={"H1": 2.0, "L1": 1.0}, seed=3)
    assert np.allclose(_sft_inv_noise(d, "H1", 100.1), 0.25) and np.allclose(_sft_inv_noise(d, "L1", 100.1), 1.0)
    r = vernier.Data.synthetic(F_BAND, duration_days=1, detectors=("H1", "L1"), sqrt_sn={"H1": 2.0, "L1": 1.0},
                               seed=3, noise="running_median")
    ratio = np.median(_sft_inv_noise(r, "L1", 100.1)) / np.median(_sft_inv_noise(r, "H1", 100.1))
    assert 3.3 < ratio < 4.8   # S_H1 / S_L1 = 4, median of 129 bins per SFT


@pytest.fixture(scope="module")
def setup():
    base = vernier.Data.synthetic(F_BAND, duration_days=3, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, seed=11)
    w0, w1 = base.window_gps
    tref = 0.5 * (w0 + w1)
    t0 = ((w1 - w0) - 3600.0) / 4
    sig = add_cw(base, f=100.12, h0=0.12, ref_time_gps=tref, fd=-1e-9, fdd=0.0, cosi=0.3, psi=0.4, phi0=1.0)
    line = _h1_line(base, 100.12, 0.15)
    # the line's best-matching template: its SSB-frame track f / (1 + Doppler_H1) fitted with (f, fd) at tref
    from vernier import ephem
    tab = line._resolve_timing((CASA_RA, CASA_DEC))[0]
    tm = np.asarray(line._t_start_by_det["H1"]) + 900.0
    dl, ddl, _, _ = ephem.evaluate(tab, tm)
    co = np.polyfit(tm + dl - tref, 100.12 / (1.0 + ddl), 1)
    lc = (float(co[1]), float(np.clip(co[0], -2e-9, 0.0)))
    return base, sig, line, _design(base, t0, 1), t0, lc


def test_consistency_signal_survives_h1_line_vetoed(setup):
    base, sig, line, des, t0, lc = setup
    fs = vernier.followup(_one(100.12, -1e-9, 0.0, 80.0), sig, design=des, threads=1).candidates[0]
    assert fs.verdict == "SURVIVED"
    assert fs.single_det_consistent is True and fs.single_det_lr is not None and fs.single_det_lr < 9.5
    assert set(fs.single_det_stats) == {"H1", "L1"} and fs.single_det_detail["T_seg"] == fs.T_seg_zoom
    d = fs.single_det_detail
    assert d["D_usable"] and d["D"] < d["D_thr"]   # amplitude consistency of a signal: chi^2_4
    assert abs(d["D"] - (sum(d["stats"].values()) - d["multi"])) < 1e-2
    fl = vernier.followup(_one(lc[0], lc[1], 0.0, 80.0), line, design=des, threads=1).candidates[0]
    # the H1-only line survives the zoom (stationary sinusoid) but not the consistency test
    assert fl.verdict == "VETO_SINGLE_DET", fl
    assert fl.single_det_consistent is False and fl.single_det_lr > 9.5
    assert fl.single_det_detail["share"] > fl.single_det_detail["share_hi"]
    assert fl.single_det_detail["D"] > fl.single_det_detail["D_thr"]
    assert fl.stat_zoom is not None and "antenna patterns" in fl.veto_reason


def test_legacy_and_measure_modes(setup):
    base, sig, line, des, t0, lc = setup
    leg = vernier.followup(_one(lc[0], lc[1], 0.0, 80.0), line, design=des, single_detector="legacy", threads=1)
    c = leg.candidates[0]
    assert c.verdict == "VETO_SINGLE_DET" and "single-detector dominance" in c.veto_reason and c.single_det_lr is None
    mea = vernier.followup(_one(lc[0], lc[1], 0.0, 80.0), line, design=des, single_detector="measure", threads=1)
    m = mea.candidates[0]
    assert m.verdict != "VETO_SINGLE_DET"
    assert set(m.single_det_detail) >= {"legacy", "initial", "zoom"} and m.single_det_detail["legacy"]["veto"]
    zoom_off = vernier.followup(_one(lc[0], lc[1], 0.0, 80.0), line, design=des, zoom=False, threads=1).candidates[0]
    assert zoom_off.verdict == "VETO_SINGLE_DET" and zoom_off.single_det_detail["T_seg"] == pytest.approx(t0)
    with pytest.raises(ValueError, match="single_detector"):
        vernier.followup(_one(lc[0], lc[1], 0.0, 80.0), line, design=des, single_detector="ratio")
