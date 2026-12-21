# SPDX-License-Identifier: GPL-3.0-or-later
"""Gap-aware stage law (python/vernier/gap_law.py) and its selection in the certificate."""
import copy
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from vernier import gap_law as gl  # noqa: E402

T_SFT = 1800.0
REF = 1_000_000_000.0


def _plan(N=4, T=7200.0, emit="power", coherent_last=True):
    """Two-stage toy plan: a stack of N power segments of length T, then (optionally) one coherent stage over L."""
    L = N * T
    spectra = [{"id": "coarse", "kind": "fft_seg", "emit": emit, "T_seg": T, "segments": {"select": "all", "count": N}}]
    stages = [{"T": T, "L": L, "N": N, "spectra": "coarse", "bank": {"kind": "fftgrid"},
               "combine": {"kind": "INCOH_DIRECT"}, "select": {"kind": "chi2_tail", "dof": 4 * N, "x": 4.0 * N + 40.0}}]
    if coherent_last:
        spectra.append({"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": T,
                        "segments": {"select": "all", "count": N}})
        stages.append({"T": L, "L": L, "N": 1, "spectra": "fine", "bank": {"kind": "children", "lattice": "a3star"},
                       "combine": {"kind": "COH_SEGCOMB", "G": N}, "select": {"kind": "union_final", "dof": 4, "x": 60.0}})
    return {"data": {"detectors": ["H1", "L1"], "window_gps": [REF - 1e7, REF + 1e7], "T_read": L, "T_sft": T_SFT},
            "box": {"ref_time_gps": REF}, "spectra": spectra, "stages": stages}


def _layout(plan, drop=None):
    """Contiguous SFTs over the read span (plus one SFT of margin); drop = {det: [(lo, hi), ...]} removes SFTs that
    start inside the given intervals (seconds relative to the read start)."""
    L = float(plan["data"]["T_read"])
    t0 = REF - 0.5 * L
    ts = np.arange(t0 - T_SFT, t0 + L + T_SFT, T_SFT)
    out = {}
    for X in plan["data"]["detectors"]:
        t = ts.copy()
        for lo, hi in (drop or {}).get(X, []):
            t = t[~((t >= t0 + lo) & (t < t0 + hi))]
        out[X] = t
    return {"detectors": list(plan["data"]["detectors"]), "T_sft": T_SFT, "t_start": out}


def test_full_coverage_is_one_over_duty():
    p = _plan()
    for f in gl.plan_gap_factors(p, _layout(p)):
        assert f["kappa"] == pytest.approx(1.0 / gl.DUTY_REF, rel=2e-3)   # guard only at interval edges inside
        assert f["dof_miss"] == f["dof_full"]
        assert f["amp"] == pytest.approx(1.0, abs=1e-6)
        assert f["n_seg_empty"] == 0


def test_missing_detector_segment_drops_dof_and_power():
    p = _plan(N=4, T=7200.0)
    lay = _layout(p, drop={"L1": [(7200.0 - 1.0, 14400.0 - 1.0)]})     # L1 empty in segment 1
    f0 = gl.stage_gap_factors(p, 0, lay)
    assert f0["dof_miss"] == f0["dof_full"] - 2          # power spectra: 2 dof per detector with data
    assert f0["kappa"] == pytest.approx((7.0 / 8.0) / gl.DUTY_REF, rel=5e-3)
    f1 = gl.stage_gap_factors(p, 1, lay)                 # coherent stage over the whole span: both detectors present
    assert f1["dof_miss"] == 4


def test_mismatch_amplification_bounds():
    p = _plan(N=1, T=4 * 7200.0, coherent_last=False)
    L = 4 * 7200.0
    mid = gl.stage_gap_factors(p, 0, _layout(p, drop={X: [(0.3 * L, 0.7 * L)] for X in ("H1", "L1")}))
    edge = gl.stage_gap_factors(p, 0, _layout(p, drop={X: [(0.0, 0.4 * L)] for X in ("H1", "L1")}))
    assert mid["amp"] > 1.3                    # covered times far from the centre: larger phase variance
    # a covered subset S of measure fraction phi has Var_S <= Var_full / phi in every direction: amp <= 1 / phi
    assert 1.0 <= edge["amp"] <= 1.0 / 0.6 * (1.0 + 0.1)
    full = gl.stage_gap_factors(p, 0, _layout(p))
    assert full["amp"] == pytest.approx(1.0, abs=1e-6)


def test_ladder_law_uses_gap_factors():
    from vernier import plan_law
    p = _plan(N=8, T=7200.0)
    stages = [{"dof": 32, "L": p["stages"][0]["L"], "x": 72.0, "mu": 0.3, "sigma": 0.0},
              {"dof": 4, "L": p["stages"][1]["L"], "x": 60.0, "mu": 0.3, "sigma": 0.0}]
    full, _ = gl.apply_to_ladder(stages, p, _layout(p))
    holes, fac = gl.apply_to_ladder(stages, p, _layout(p, drop={"H1": [(0.0, 4 * 7200.0)]}))
    assert holes[0]["dof"] < full[0]["dof"] and holes[0]["L"] < full[0]["L"]
    Df = plan_law.ladder_d90(full)
    Dh = plan_law.ladder_d90(holes)
    assert Dh < Df


def test_depth_scale_bounds():
    p = _plan(N=8, T=7200.0)
    full = gl.depth_scale(p, _layout(p))
    assert full["factor"] == pytest.approx(min(gl.GAP_FACTOR_MAX, (1.0 / gl.DUTY_REF) ** 0.5), rel=0.01)
    holes = gl.depth_scale(p, _layout(p, drop={"H1": [(0.0, 3 * 7200.0)], "L1": [(4 * 7200.0, 6 * 7200.0)]}))
    assert holes["factor"] < full["factor"]
    assert holes["factor_uncapped"] >= holes["factor"]


def test_selection_rule():
    assert not gl.is_gap_layout({"detectors": ["H1"], "T_read": 1.0})
    assert gl.is_gap_layout({"detectors": ["H1"], "T_sft": 1800.0, "t_start": {"H1": [0.0]}})


def test_twins_dof_power():
    from vernier import twins
    st = twins.StageModel(k=0, K=1.0, dof=16, x=40.0, L=1.0, law=twins.law_lattice(0.2))
    assert st.dof_power == 16
    st.dof_miss = 12
    assert st.dof_power == 12
    st2 = copy.copy(st)
    st2.dof_miss = 20                     # never more than the nominal dof
    assert st2.dof_power == 16
