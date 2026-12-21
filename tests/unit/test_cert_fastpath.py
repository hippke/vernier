# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests: exact equivalence of fast planner/certifier optimizations, memoisation, and fail-closed safety."""
import copy
import math
import time

import numpy as np
import pytest

from vernier import cert as C
from vernier import plan as P
from vernier import planner
from vernier import planner_adapters as A
from vernier import planner_shapes as S
from vernier import prices
from vernier import twins_bank as tb
from vernier import twins_survivor as ts


def _stage_centre_ref(plan, st):
    """Reference O(n) loop implementation of twins_bank._stage_centre from 9371cce."""
    w0, w1 = plan["data"]["window_gps"]
    W, T = w1 - w0, st["T"]
    n = int(math.floor(W / T + 1e-9))
    if n < 1 or not T > 0:
        return 0.0
    t0 = w0 + 0.5 * (W - n * T) - plan["box"]["ref_time_gps"]
    seg = st.get("segments", {"select": "central"})
    if seg.get("select") == "list":
        mids = [t0 + (g + 0.5) * T for g in seg["list"]]
    elif seg.get("select") == "all":
        mids = [t0 + (g + 0.5) * T for g in range(n)]
    else:
        N = min(st["N"], n)
        best, bestv = 0, math.inf
        for a in range(0, n - N + 1):
            c = t0 + (a + 0.5 * N) * T
            if abs(c) < bestv - 1e-9 * T:
                bestv, best = abs(c), a
        mids = [t0 + (g + 0.5) * T for g in range(best, best + N)]
    s = 0.0
    for m in mids:
        s += m
    c = s / len(mids) if mids else 0.0
    return 0.0 if abs(c) < 1e-9 * T else c


def test_stage_centre_o1_matches_reference_loop(atlas_rows):
    """O(1) _stage_centre matches the 9371cce O(n) loop across synthetic cases and atlas plans."""
    # Edge cases: symmetric, asymmetric, ties (half-integer optimum), all, list, clamped
    for ref_off in (-1e6, -350.0, -50.0, 0.0, 50.0, 123.45, 1e6):
        plan = {
            "data": {"window_gps": [1000.0, 1000.0 + 1000.0]},
            "box": {"ref_time_gps": 1500.0 + ref_off},
        }
        for sel in (
            {"select": "central"},
            {"select": "all"},
            {"select": "list", "list": [0, 2, 5, 9]},
        ):
            for N in (1, 2, 3, 7, 10):
                st = {"T": 100.0, "N": N, "segments": sel}
                got = tb._stage_centre(plan, st)
                ref = _stage_centre_ref(plan, st)
                assert got == pytest.approx(ref, rel=1e-13, abs=1e-11)

    # Spot-check across atlas rows of all shapes (sampling 60 rows covering short and long T)
    for r in atlas_rows[::20]:
        p = r.get("plan")
        if not isinstance(p, dict):
            continue
        for st in p["stages"]:
            got = tb._stage_centre(p, st)
            ref = _stage_centre_ref(p, st)
            assert got == pytest.approx(ref, rel=1e-12, abs=1e-9)


def test_min_det_pencil_matches_loop():
    """Vectorized NumPy _min_det_pencil matches the 481-point matrix-det loop."""
    rng = np.random.default_rng(42)
    for nd in (1, 2, 3):
        for _ in range(15):
            X = rng.normal(size=(nd, nd))
            A = (X @ X.T + 0.1 * np.eye(nd)).tolist()
            while len(A) < 3:
                A.append([0.0] * 3)
            for row in A:
                while len(row) < 3:
                    row.append(0.0)
            ci = [float(rng.uniform(0.1, 10.0)) for _ in range(3)]
            got_best, got_tb = tb._min_det_pencil(A, ci, nd)
            ref_best, ref_tb = math.inf, 1.0
            for k in range(481):
                t = 10.0 ** (-5.0 + 10.0 * k / 480.0)
                M = [[(1.0 + 1.0 / t) * A[i][j] + ((1.0 + t) * ci[i] if i == j else 0.0) for j in range(3)] for i in range(3)]
                d = tb._det(M, nd)
                if d < ref_best:
                    ref_best, ref_tb = d, t
            assert got_tb == pytest.approx(ref_tb, rel=1e-12)
            assert got_best == pytest.approx(ref_best, rel=1e-12)


def test_eval_le_target_and_cutoff_match_unpruned(atlas_by_id):
    """eval_le_target and arb_pair_tail_upper(cutoff=...) agree exactly with unpruned evaluation."""
    rows = atlas_by_id
    # Test across multi-stage shapes (fdmt, mtf, sc_bcc)
    sample_ids = [rid for rid in ("n2-cert-018", "n4-cert-012", "unify-0041") if rid in rows]
    assert sample_ids
    for rid in sample_ids:
        p = copy.deepcopy(rows[rid]["plan"])
        S.conform_plan(p, alpha=0.01, final_share=True)
        ev = S._FinalSizeEvaluator(p)
        x_fin = float(p["stages"][-1]["select"]["x"])
        for x_try in (x_fin * 0.85, x_fin * 0.99, x_fin, x_fin * 1.05):
            det = ev.eval_detail(x_try)
            for tgt in (det["bound"] * 0.5, det["bound"] * 0.999999, det["bound"] * 1.000001, det["bound"] * 2.0):
                assert ev.eval_le_target(x_try, tgt) == (det["bound"] <= tgt)

    # Check arb_pair_tail_upper >= q_a * q_b and cutoff monotonicity
    for (a, b, dp, dc, r2) in (
        (25.0, 30.0, 16, 4, 1.0),
        (40.0, 35.0, 32, 8, 0.5),
        (50.0, 45.0, 64, 16, 0.25),
        (120.0, 80.0, 64, 4, 0.8),
    ):
        qa = C.arb_chi2_sf(a, dp)
        qb = C.arb_chi2_sf(b, dc)
        full = ts.arb_pair_tail_upper(a, b, dp, dc, rho2_upper=r2, n_bins=64)
        assert C.arb_hi(full) >= C.arb_lo(qa * qb) * (1.0 - 1e-12)
        hi_val = C.arb_hi(full)
        # Cutoff strictly below full must return > cutoff; cutoff strictly above full must match full
        c_lo = ts.arb_pair_tail_upper(a, b, dp, dc, rho2_upper=r2, n_bins=64, cutoff=hi_val * 0.5)
        assert C.arb_hi(c_lo) > hi_val * 0.5
        c_hi = ts.arb_pair_tail_upper(a, b, dp, dc, rho2_upper=r2, n_bins=64, cutoff=hi_val * 2.0)
        assert C.arb_hi(c_hi) == pytest.approx(hi_val, rel=1e-12)


def test_size_final_threshold_memoisation_and_invalidation():
    """size_final_threshold & final_size_bound_detail memoise and invalidate on threshold/alpha/geometry changes."""
    S._SIZE_FINAL_CACHE.clear()
    S._FINAL_SIZE_DETAIL_CACHE.clear()
    p1 = S.build_plan_from_ladder(
        "fdmt_subcoh_zoom", [(3600.0, 64 * 3600.0), (64 * 3600.0, 64 * 3600.0)], 64 * 3600.0,
        box=S.REF_BOX, data_layout=S.REF_DATA_LAYOUT, alpha=0.01,
    )
    x1 = float(p1["stages"][-1]["select"]["x"])
    d1 = S.final_size_bound_detail(p1)
    assert d1["bound"] <= 0.01 * (1.0 - S.CAP_SIZE_SHARE)

    # Identical plan hits cache and gives bit-identical x_fin and detail
    p2 = copy.deepcopy(p1)
    p2["stages"][-1]["select"]["x"] = 4.0
    _, x2, d2 = S.size_final_threshold(p2, alpha=0.01, raise_only=False)
    assert x2 == x1
    assert d2 == d1

    # Changing final x invalidates final_size_bound_detail cache
    p_bad = copy.deepcopy(p1)
    p_bad["stages"][-1]["select"]["x"] = x1 - 2.0
    d_bad = S.final_size_bound_detail(p_bad)
    assert d_bad["bound"] > d1["bound"]

    # Changing alpha invalidates size_final_threshold cache
    p3 = copy.deepcopy(p1)
    _, x3, _ = S.size_final_threshold(p3, alpha=0.001, raise_only=False)
    assert x3 > x1


def test_rank_only_estimate_never_leaks_into_certificate():
    """rank_only=True is used only for ranking; planner.plan always certifies with proven arb bisection."""
    assert A.FINAL_SIZE_CHECK is True
    # Custom narrow benchmark box (exercises non-reference-box build_plan_from_ladder path)
    narrow_box = copy.deepcopy(S.REF_BOX)
    narrow_box["f"] = [200.0, 200.1]
    narrow_dl = copy.deepcopy(S.REF_DATA_LAYOUT)
    t0 = narrow_dl["window_gps"][0]
    narrow_dl["window_gps"] = [t0, t0 + 60.0 * S.DAY]
    narrow_dl["T_read"] = 60.0 * S.DAY

    t_start = time.perf_counter()
    p, c, r = planner.plan(
        narrow_box, narrow_dl, 100.0,
        prices=prices.resolve_table("paper-M2"), objective="core_s",
        shapes=["azf_zoom", "ss_chain", "fdmt_subcoh_zoom"],
        sa_steps=0, time_limit_s=6,
    )
    dt = time.perf_counter() - t_start
    assert dt < 15.0
    P.validate(p)
    C.validate(c)
    assert C.check_against_plan(c, p) == []
    # Proven final_size_bound must satisfy (1 - CAP_SIZE_SHARE) * alpha
    fb, _, _, _ = S.final_size_bound(p)
    assert fb <= 0.01 * (1.0 - S.CAP_SIZE_SHARE)
    # Lowering x_fin below the proven bisection root must fail closed in _build_certificate
    p_low = copy.deepcopy(p)
    p_low["stages"][-1]["select"]["x"] = float(p_low["stages"][-1]["select"]["x"]) - 1.5
    with pytest.raises(ValueError, match="final-stage size bound"):
        A._build_certificate(p_low, narrow_dl, r["D_cert"], r["cost_excl_b"], r["cost_incl_b"], prices.resolve_table("paper-M2"))
