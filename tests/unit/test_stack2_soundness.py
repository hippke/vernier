# SPDX-License-Identifier: GPL-3.0-or-later
"""Soundness review of the stacked options (pattern children, orient '111' exact_cell, col_shift on the stacked tree).

 1. pattern_law.cdf_lb is a certified lower bound: Monte Carlo of v uniform on the A3* cell V lies above F(t) and
    below t_max, rounding term included (random geometry, small k).
 2. a pattern stage under a pattern parent is refused by pattern_law (the former gp / M branch certified t_max ~ 1e-3)
    and by the C plan decoder; children of a pattern stage must be minkowski_ellipsoid.
 3. condY/1 (VERNIER_JOINT_LAW=condy/1) uses a pattern stage's own offset atoms, and both laws count the missing mass
    of a pattern law as a miss.
 4. orient '111': the S^-1 of the exact_cell / pattern code maps the parity lattice onto itself and VN_A3_M111 S^-1 is a scaled rotation
    (so (gen_p S^-1) V is the parent's metric cell); C exact_setup and twins_bank.exact_cell_K use the same S^-1.
 5. col_shift spectra: only INCOH_DIRECT / COH_SEGCOMB may read them (Python validator + C decoder), and the group-streamed
    fstat_seg (FSTAT-STREAM) path never changes a col_shift result (it is ineligible for col_shift providers)."""
import copy
import itertools
import json
import os
import re
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
PLANS = ROOT / "bench" / "panel" / "plans"

from vernier import lowlevel, pattern_law as pl, planner_shapes as ps, twins_bank as tb  # noqa: E402
from vernier import plan as planmod  # noqa: E402
from vernier import plan_law as PL  # noqa: E402
from vernier import condy_law as CY  # noqa: E402
from vernier import retained as RT  # noqa: E402

SINV = np.array([[0.5, 0.0, 1.5], [0.5, 1.0, -1.5], [-0.5, 0.0, 0.5]])


def _load(ll, doc):
    s = json.dumps(doc).encode()
    pp = ll.ffi.new("vn_plan **")
    st = ll.lib.vn_plan_load_json(s, len(s), pp)
    if st == 0:
        ll.lib.vn_plan_free(pp[0])
    return st


# ---- 1. certified pattern CDF vs Monte Carlo ------------------------------------------------------------------
@pytest.mark.parametrize("seed", [1, 2])
def test_pattern_cdf_lb_dominated_by_mc(seed):
    rng = np.random.default_rng(seed)
    K = np.eye(3) * 2.0 + 0.2 * rng.standard_normal((3, 3))
    A = np.triu(rng.uniform(0.3, 1.0, (3, 3)))
    A = A / (np.linalg.norm(A @ K, 2) * 0.9)                       # parent cell of metric radius ~ 1 (fast partition)
    O = pl.kmeans_offsets(A, K, 6, n=6000, seed=seed, restarts=1)
    M = 16
    tg, F, info = pl.law_for_offsets(A, K, O, M, tol=0.2)
    v = pl.bcc_sample(40000, rng)
    w = v @ (A @ K).T
    # worst-case rounding e_j with |e_j|_inf <= 1/2 in fine units: pick a random corner per child (the bound must
    # hold for every rounding, so any choice is a valid test point)
    e = (rng.integers(0, 2, (len(O), 3)) - 0.5) / M
    C = (O + e) @ A.T
    t = ((w[:, None, :] - C[None, :, :]) ** 2).sum(2).min(1)
    assert t.max() <= info["t_max"]
    emp = np.searchsorted(np.sort(t), tg, side="right") / len(t)
    assert np.all(emp >= F - 4.0 * np.sqrt(np.maximum(F * (1 - F), 1e-6) / len(t)) - 2e-3)
    assert info["mass"] <= 1.0 and info["mass"] > 0.9


# ---- 2. pattern children of a pattern parent are refused ------------------------------------------------------
def _pattern_plan(n_pat=12):
    path = PLANS / "b1e22.plan.json"
    if not path.exists():
        pytest.skip("panel plan not in this tree")
    plan = json.loads(path.read_text())
    plan["box"]["f"] = [200.0, 200.002]
    pl.make_pattern_stage(plan, 1, n_pat, M=64, tol=0.2)
    return plan


def test_pattern_of_pattern_refused():
    plan = _pattern_plan()
    ps.conform_children(plan)
    ll = lowlevel.load()
    assert _load(ll, plan) == 0                                    # pattern -> minkowski_ellipsoid: accepted
    with pytest.raises(ValueError, match="pattern stage"):
        pl.make_pattern_stage(copy.deepcopy(plan), 2, 8, M=64, tol=0.2)
    bad = copy.deepcopy(plan)
    b2 = bad["stages"][2]["bank"]
    b2["enclosure"] = "pattern"
    b2["pattern"] = copy.deepcopy(plan["stages"][1]["bank"]["pattern"])
    b2["m_max"] = max(int(b2.get("m_max", 1)), len(b2["pattern"]["offsets"]))
    assert _load(ll, bad) != 0                                     # C decoder: pattern child of a pattern stage
    with pytest.raises(ValueError, match="pattern stage"):
        pl.stage_geometry(bad, 2)
    with pytest.raises(ValueError, match="pattern stage"):
        pl.plan_stage_law(bad, 2)


# ---- 3. condY/1 and the union law with a pattern law -----------------------------------------------------------
def _row(law=None, dof=8, x=30.0, L=2000.0, mu=0.3):
    r = {"k": 1, "dof": dof, "N": dof // 4, "L": L, "x": x, "mu": mu, "sigma": 0.0, "fine": False,
         "L_raw": L, "nonquad": False}
    if law is not None:
        r["law"] = law
    return r


def test_condy_and_union_use_pattern_law_and_count_missing_mass():
    # pattern-like law: atoms up to t = 1.8 (beyond the lattice law's t <= 1), total mass 0.7 (missing mass 0.3)
    t = np.array([0.2, 0.9, 1.8])
    w = np.array([0.3, 0.3, 0.1])
    row_pat, row_lat = _row((t, w)), _row()
    sets_pat = CY.atom_sets(row_pat)
    assert np.allclose(sets_pat[0][0], RT.retained(row_pat["mu"], t, 0.0)) and np.allclose(sets_pat[0][1], w)
    sets_lat = CY.atom_sets(row_lat)
    assert not np.array_equal(sets_lat[0][1], w)
    D = 1.0                                                        # very loud: lattice miss ~ 1e-9
    g = PL.c_grid_lo(40)
    m_union_pat = PL.ladder_miss([row_pat], D, nc=40)
    m_union_lat = PL.ladder_miss([row_lat], D, nc=40)
    assert np.all(m_union_pat >= 0.3 - 1e-12) and np.all(m_union_lat < 0.3)
    cy_pat = CY.CondY([row_pat], D_lo=D * 0.9, nq=400)
    cy_lat = CY.CondY([row_lat], D_lo=D * 0.9, nq=400)
    m_cy_pat = cy_pat.miss(D, g)
    m_cy_lat = cy_lat.miss(D, g)
    assert np.all(m_cy_pat >= 0.3 - 1e-9)                         # missing mass is a miss under condY too
    assert np.all(m_cy_pat >= m_cy_lat - 1e-12)


# ---- 4. orient '111' cell map ------------------------------------------------------------------------------------
def test_orient111_sinv_cell_map():
    M111 = np.array(tb.A3_M111, float)
    S = np.linalg.inv(SINV)                                        # half-integer: maps the parity lattice, not Z^3
    assert abs(abs(np.linalg.det(S)) - 1.0) < 1e-12
    R = M111 @ SINV
    RRt = R @ R.T
    assert np.allclose(RRt, RRt[0, 0] * np.eye(3), atol=1e-12)    # scaled rotation: Voronoi cell maps to Voronoi cell
    par = [np.array(n) for n in itertools.product(range(-3, 4), repeat=3) if len({v & 1 for v in n}) == 1]
    for n in par:                                                  # S^-1 and S map the parity lattice onto itself
        for Mx in (SINV, S):
            m = Mx @ n
            assert np.allclose(m, np.round(m))
            mi = np.round(m).astype(int)
            assert len({v & 1 for v in mi}) == 1
    # the same S^-1 in C (children.c exact_setup), twins_bank.exact_cell_K and pattern_law
    src = (ROOT / "src" / "bank" / "children.c").read_text()
    mC = re.search(r"Sinv\[3\]\[3\] = \{\{([^}]*)\}, \{([^}]*)\}, \{([^}]*)\}\}", src)
    assert mC
    C = np.array([[float(v) for v in mC.group(i).split(",")] for i in (1, 2, 3)])
    assert np.array_equal(C, SINV) and np.array_equal(pl._SINV_111, SINV)


# ---- 5. col_shift consumers ----------------------------------------------------------------------------------------
def test_col_shift_only_incoh_direct_and_coh_segcomb():
    import test_col_shift as TC
    from vernier.schema import SchemaError
    ll = lowlevel.load()
    good = TC._multistage_fstat_plan(col_shift="per_segment", fine_col_shift="per_segment")
    planmod.validate(good)
    lowlevel.Plan(ll, planmod.canonical_bytes(good))
    bad = copy.deepcopy(good)
    bad["stages"][1]["combine"] = {"kind": "INCOH_TREE", "variant": "auto"}
    errs = planmod.check_semantics(bad)
    assert any("col_shift" in e and "INCOH_DIRECT or COH_SEGCOMB" in e for e in errs)
    with pytest.raises(SchemaError):
        planmod.validate(bad)
    s = json.dumps(bad).encode()
    pp = ll.ffi.new("vn_plan **")
    assert ll.lib.vn_plan_load_json(s, len(s), pp) != 0


def test_col_shift_stream_path_never_changes_result(monkeypatch):
    import test_col_shift as TC
    from scipy import stats
    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")
    monkeypatch.setenv("VERNIER_FSTAT_STREAM_MIN_MB", "0")
    ll = lowlevel.load()
    p = TC._multistage_fstat_plan(col_shift="per_segment", fine_col_shift="per_segment", n_col_fd=5, seed=99)
    p["spectra"][1]["pad_bins"] = 64
    st2 = p["stages"][2]
    st2.update(T=4 * 3600.0, N=2)
    st2["combine"]["G"] = 4
    st2["select"] = {"kind": "empirical", "dof": 8, "x": float(stats.chi2.isf(0.2, 8)),
                     "cap": {"per_tile": 100000, "overflow": "declare"}}
    res = {}
    for flag in ("1", "0"):
        monkeypatch.setenv("VERNIER_FSTAT_STREAM", flag)
        cp, data, _ = TC._make_noise_data(ll, p, seed=5)
        res[flag] = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
    assert res["1"]["conformance"] == res["0"]["conformance"]
    assert len(res["1"]["candidates"]["stat"]) > 0
    for k in ("f", "fd", "fdd", "stat"):
        np.testing.assert_array_equal(res["1"]["candidates"][k], res["0"]["candidates"][k])
