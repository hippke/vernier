# SPDX-License-Identifier: GPL-3.0-or-later
"""Joint certificate: knob set, soundness fail-closed guard for segments.select 'list', dof4 rule,
condY/1 signal energy over the union of the stage spans."""
import copy
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import certjoint as CJ
from vernier import gap_law as GL
from vernier import plan as PLN
from vernier import plan_law as PL
from vernier import subbin_law as SB

PLAN = Path(__file__).resolve().parents[2] / "python" / "vernier" / "data"


def _scbcc_plan():
    from vernier import planner_atlas as pa
    for r in pa.load_atlas():
        p = r.get("plan")
        if isinstance(p, dict) and PL.plan_has_closed_form_law(p) and r.get("certified"):
            return copy.deepcopy(p), float(r["D"])
    pytest.skip("no closed-form atlas row")


def test_knob_default_and_parts(monkeypatch):
    monkeypatch.delenv("VERNIER_CERT_JOINT", raising=False)
    monkeypatch.delenv("VERNIER_CERT_JOINT_PARTS", raising=False)
    monkeypatch.delenv("VERNIER_SUBBIN_LAW", raising=False)
    assert CJ.enabled("ly") == (CJ.DEFAULT == "on")
    monkeypatch.setenv("VERNIER_CERT_JOINT", "on")
    assert CJ.enabled("ly") and CJ.enabled("dof4") and SB.v2_ly_enabled()
    monkeypatch.setenv("VERNIER_CERT_JOINT_PARTS", "dof4")
    assert not CJ.enabled("ly") and not SB.v2_ly_enabled() and CJ.enabled("dof4")
    monkeypatch.setenv("VERNIER_CERT_JOINT_PARTS", "ly")
    monkeypatch.setenv("VERNIER_SUBBIN_LAW", "v2_cosh")
    assert not SB.v2_ly_enabled()
    monkeypatch.setenv("VERNIER_CERT_JOINT", "off")
    monkeypatch.setenv("VERNIER_SUBBIN_LAW", "v2_ly")
    assert SB.v2_ly_enabled()
    with pytest.raises(ValueError):
        CJ.enabled("rc17")


def test_list_selection_fails_closed():
    """Soundness: a non-central 'list' provider is uncertifiable everywhere (plan.uncertifiable_reasons,
    plan_law.c1_c2_depth, gap_law); the list equal to the central selection stays certifiable."""
    p, D = _scbcc_plan()
    assert not GL.list_selection_reasons(p)
    sp = p["spectra"][0]
    seg = sp.setdefault("segments", {})
    T_read = float(p["data"]["T_read"])
    w0, w1 = (float(x) for x in p["data"]["window_gps"])
    ref = float(p["box"]["ref_time_gps"])
    T_bs = min(w1 - w0, T_read * float(sp.get("read_factor") or 1.0))
    T_seg = float(sp["T_seg"])
    n_total = max(1, int(math.floor(T_bs / T_seg + 1e-9)))
    n_seg = max(1, min(int(seg.get("count", n_total)), n_total))
    if n_seg >= n_total:
        n_seg = n_total - 1
        if n_seg < 1:
            pytest.skip("single-segment provider")
    t0 = min(max(w0, ref - 0.5 * T_bs), w1 - T_bs)
    t_part0 = t0 + 0.5 * (T_bs - n_total * T_seg) if T_bs >= n_total * T_seg else t0
    central = list(GL.central_segments(t_part0, T_seg, ref, n_total, n_seg))
    seg.update({"select": "list", "list": central, "count": n_seg})
    assert not GL.list_selection_reasons(p)
    seg["list"] = list(range(n_seg)) if central != list(range(n_seg)) else list(range(1, n_seg + 1))
    r = PLN.uncertifiable_reasons(p)
    assert any("select 'list'" in x for x in r)
    with pytest.raises(ValueError, match="not certifiable"):
        PL.c1_c2_depth(p, D)
    with pytest.raises(ValueError, match="not certifiable"):
        GL.stage_gap_factors(p, 0, {"detectors": ["H1", "L1"], "t_start": {"H1": [w0], "L1": [w0]}, "T_sft": 1800.0})


def test_dof4_nondegeneracy():
    p, _ = _scbcc_plan()
    w0, w1 = (float(x) for x in p["data"]["window_gps"])
    assert GL._single_det_nondegenerate(p, "H1", [(w0, w0 + 3 * 86400.0)])          # 3 days: D/AB ~ 1
    assert not GL._single_det_nondegenerate(p, "H1", [(w0, w0 + 60.0)])             # one grid point: D = 0
    assert not GL._single_det_nondegenerate(p, "H1", [])


def test_union_span_ge_largest_stage():
    p, _ = _scbcc_plan()
    U = PL._union_span(p)
    Lmax = max(b - a for k in range(len(p["stages"])) for a, b, _ in [(min(s[0] for s in GL.stage_segments(p, k)),
                                                                     max(s[1] for s in GL.stage_segments(p, k)), None)])
    assert U >= Lmax * (1 - 1e-12) - 1e-6


def test_condy_uses_union_energy(monkeypatch):
    from vernier import condy_law as CY
    monkeypatch.setenv("VERNIER_JOINT_LAW", "condy/1")
    st = [{"dof": 8, "x": 40.0, "L": 1.0e7, "L_raw": 1.0e7, "L_union": 3.0e7, "mu": 0.2, "sigma": 0.1, "nonquad": False},
          {"dof": 4, "x": 30.0, "L": 2.0e7, "L_raw": 2.0e7, "L_union": 3.0e7, "mu": 0.1, "sigma": 0.1, "nonquad": False}]
    monkeypatch.setattr(CY, "stage_table", lambda row, A_max, bgrid, sets: np.zeros(bgrid.size))   # only A_max is checked
    monkeypatch.setattr(CY, "atom_sets", lambda s, nq=400: [])
    cy = CY.CondY(st, D_lo=50.0)
    assert cy.A_max == pytest.approx(0.24 * 3.0e7)
