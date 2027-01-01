# SPDX-License-Identifier: GPL-3.0-or-later
"""Opt-in data-driven line masks (vernier.auto_linemask)."""
import numpy as np
import pytest

from vernier import Data, LineMask
from vernier.auto_linemask import auto_linemask, flag_runs, rowmean_significance

T = 1800.0
N_SFT = 240
K0 = 100 * 1800 - 360          # 99.8 Hz
NB = 7 * 360                   # 1.4 Hz (contains the full 1-Hz sub-band 100-101 Hz for the glitch flags)


def _arrays(seed=1, line=None, glitch=None):
    rng = np.random.default_rng(seed)
    ts = 1368975618.0 + T * np.arange(N_SFT)
    out = {}
    for det in ("H1", "L1"):
        x = (rng.standard_normal((N_SFT, NB)) + 1j * rng.standard_normal((N_SFT, NB))).astype(np.complex64)
        if line is not None and det == line[0]:
            k = line[1] - K0
            x[:, k] += (line[2] * np.exp(2j * np.pi * rng.random(N_SFT))).astype(np.complex64)
        if glitch is not None and det == glitch[0]:
            x[glitch[1]] *= np.float32(glitch[2])
        out[det] = {"t_start": ts, "bins": x, "T_sft": T, "k0": K0}
    return out


def test_gaussian_noise_gives_no_masks():
    d = Data.from_arrays(_arrays(seed=3), noise="running_median", timing="analytic")
    assert auto_linemask(d) == []


def test_line_flagged_in_one_detector_with_guard():
    k_line = 100 * 1800 + 77
    # amplitude^2 = 1 adds a mean power of 1 on top of 2 (re+im unit variance): excess 0.5 -> sig ~ 7.7 > 5
    d = Data.from_arrays(_arrays(seed=4, line=("H1", k_line, 1.0)), noise="running_median", timing="analytic")
    ms = auto_linemask(d)
    assert [m.detector for m in ms] == ["H1"]
    m = ms[0]
    f = k_line / T
    assert m.f_lo < (k_line - 1) / T <= (k_line + 1) / T < m.f_hi
    assert m.f_hi - m.f_lo < 4.0 / T
    assert m.t_lo == 0.0 and m.t_hi == 0.0
    assert isinstance(m, LineMask) and m.f_lo < f < m.f_hi
    d2 = d.with_masks(*ms)
    assert len(d2.masks) == 1


def test_glitch_flags_are_off_by_default_and_time_limited():
    arr = _arrays(seed=5, glitch=("L1", 17, 4.0))
    d = Data.from_arrays(arr, noise="running_median", timing="analytic")
    assert auto_linemask(d) == []
    ms = auto_linemask(d, glitch_z=6.0)
    tl = [m for m in ms if m.t_hi > 0]
    assert tl and all(m.detector == "L1" for m in tl)
    t17 = arr["L1"]["t_start"][17]
    assert all(m.t_lo == t17 + 1.0 and m.t_hi == t17 + T - 1.0 for m in tl)


def test_sft_files_and_arrays_agree(tmp_path):
    k_line = 100 * 1800 + 200
    d = Data.from_arrays(_arrays(seed=6, line=("L1", k_line, 1.2)), noise="running_median", timing="analytic")
    paths = d.to_sfts(tmp_path)
    d_file = Data.from_sfts(*paths, noise="running_median", timing="analytic")
    a = auto_linemask(d)
    b = auto_linemask(d_file)
    assert a == b and len(a) == 1 and a[0].detector == "L1"


def test_rowmean_significance_and_runs():
    p = np.ones((100, 8))
    p[:, 3] = 2.0
    s = rowmean_significance(p, 4)
    assert s[3] > 0 and abs(s[0] + s[3] / 3) < 1e-9
    with pytest.raises(ValueError):
        rowmean_significance(np.ones((3, 5)), 4)
    assert flag_runs(np.array([0, 1, 1, 0, 1], bool)) == [(1, 2), (4, 4)]


def test_line_in_both_detectors_is_left_to_curated_lists():
    k_line = 100 * 1800 + 150
    arr = _arrays(seed=7, line=("H1", k_line, 1.2))
    arr2 = _arrays(seed=8, line=("L1", k_line + 1, 1.2))
    arr["L1"] = arr2["L1"]
    d = Data.from_arrays(arr, noise="running_median", timing="analytic")
    assert auto_linemask(d) == []
    both = auto_linemask(d, single_detector_only=False)
    assert sorted(m.detector for m in both) == ["H1", "L1"]
