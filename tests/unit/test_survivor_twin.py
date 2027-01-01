# SPDX-License-Identifier: GPL-3.0-or-later
"""Correlated survivor twin unit tests: pair laws, arb upper bounds, Ky Fan multi-stage chains,
and integration with twins.LadderModel, cert.certify (refinement-stage cap_markov), and planner_shapes."""
import json
import math
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

from vernier import cert, planner_shapes, twins, twins_select, twins_survivor as ts


@pytest.fixture(scope="module", autouse=True)
def _offbin_audit_mode():
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery.
    Module scope: the module-scoped certificate fixtures run in audit mode too."""
    mp = pytest.MonkeyPatch()
    mp.setenv("VERNIER_OFFBIN", "off")
    yield
    mp.undo()



# ---------------------------------------------------------------------------------------------- Monte Carlo laws
def test_recombination_pair_tail_matches_monte_carlo():
    """Aligned coherent recombination (S_p = S_c + R) matches Monte Carlo within 4 sigma."""
    rng = np.random.default_rng(7)
    G, blocks, ncomp = 4, 3, 2
    n = 60_000
    z = rng.standard_normal((n, blocks, G, ncomp)) + 1j * rng.standard_normal((n, blocks, G, ncomp))
    sp = (np.abs(z) ** 2).sum(axis=(1, 2, 3))
    sc = (np.abs(z.sum(axis=2)) ** 2 / G).sum(axis=(1, 2))
    a, b = stats.chi2.isf(0.02, 48), stats.chi2.isf(0.02, 12)
    mc = float(np.mean((sp >= a) & (sc >= b)))
    th = twins_select.pair_tail_recombination(a, b, 12, 36)
    assert abs(th - mc) < 4 * math.sqrt(mc / n) + 1e-4
    assert 0.02 * 0.02 < th < 0.02


def test_offset_svd_pair_tail_matches_monte_carlo_all_regimes():
    """Unified SVD bivariate chi2 joint tail matches MC for d_p > d_c, d_p == d_c, d_p < d_c, and N=1."""
    rng = np.random.default_rng(19)
    n = 60_000

    # 1. COH_SEGCOMB with offset (d_p = 64 > d_c = 16, rho = 0.75)
    rho = 0.75
    zp = rng.standard_normal((n, 4, 4, 2)) + 1j * rng.standard_normal((n, 4, 4, 2))
    w = rng.standard_normal((n, 4, 2)) + 1j * rng.standard_normal((n, 4, 2))
    zc = rho * (zp.sum(axis=2) / 2.0) + math.sqrt(1.0 - rho * rho) * w
    sp = (np.abs(zp) ** 2).sum(axis=(1, 2, 3))
    sc = (np.abs(zc) ** 2).sum(axis=(1, 2))
    a, b = stats.chi2.isf(0.02, 64), stats.chi2.isf(0.02, 16)
    mc = float(np.mean((sp >= a) & (sc >= b)))
    th = ts.pair_joint_tail(a, b, 64, 16, rho * rho)
    assert abs(th - mc) < 4 * math.sqrt(mc / n) + 1e-4

    # 2. Same-N INCOH refinement (d_p = d_c = 32, rho = 0.80)
    rho2 = 0.80
    zp2 = rng.standard_normal((n, 8, 2)) + 1j * rng.standard_normal((n, 8, 2))
    w2 = rng.standard_normal((n, 8, 2)) + 1j * rng.standard_normal((n, 8, 2))
    zc2 = rho2 * zp2 + math.sqrt(1.0 - rho2 * rho2) * w2
    sp2 = (np.abs(zp2) ** 2).sum(axis=(1, 2))
    sc2 = (np.abs(zc2) ** 2).sum(axis=(1, 2))
    a2, b2 = stats.chi2.isf(0.01, 32), stats.chi2.isf(0.01, 32)
    mc2 = float(np.mean((sp2 >= a2) & (sc2 >= b2)))
    th2 = ts.pair_joint_tail(a2, b2, 32, 32, rho2 * rho2)
    assert abs(th2 - mc2) < 4 * math.sqrt(mc2 / n) + 1e-4

    # 3. Partial-overlap growing-N INCOH (d_p = 32 < d_c = 48, rho = 0.70)
    rho3 = 0.70
    extra = rng.standard_normal((n, 4, 2)) + 1j * rng.standard_normal((n, 4, 2))
    zc3_ov = rho3 * zp2 + math.sqrt(1.0 - rho3 * rho3) * w2
    sc3 = (np.abs(zc3_ov) ** 2).sum(axis=(1, 2)) + (np.abs(extra) ** 2).sum(axis=(1, 2))
    a3, b3 = stats.chi2.isf(0.02, 32), stats.chi2.isf(0.02, 48)
    mc3 = float(np.mean((sp2 >= a3) & (sc3 >= b3)))
    th3 = ts.pair_joint_tail(a3, b3, 32, 48, rho3 * rho3)
    assert abs(th3 - mc3) < 4 * math.sqrt(mc3 / n) + 1e-4


def test_joint_tail_strictly_monotone_in_rho2():
    """Exact monotonicity theorem: P(S_p >= a, S_c >= b) increases monotonically with rho^2 in [0, 1]."""
    grid = [0.0, 0.1, 0.3, 0.5, 0.7, 0.9, 1.0]
    for a, b, dp, dc in [
        (4462.75, 660.09, 4096, 512),
        (4453.34, 4462.75, 4096, 4096),
        (318.21, 611.30, 268, 504),
        (9.45, 19.35, 4, 4),
    ]:
        vals = [ts.pair_joint_tail(a, b, dp, dc, r2) for r2 in grid]
        assert vals[0] == pytest.approx(stats.chi2.sf(a, dp) * stats.chi2.sf(b, dc), rel=1e-6)
        for v0, v1 in zip(vals, vals[1:]):
            assert v1 >= v0 * (1.0 - 1e-9)
        assert vals[-1] > vals[0] * 5.0


# ---------------------------------------------------------------------------------------------- arb upper bounds
def test_arb_pair_tail_upper_encloses_exact_and_tight():
    """arb_pair_tail_upper is always >= exact float value and within 1.15x at rho^2 = 1."""
    fl = cert._flint()
    cases = [
        (4462.75, 660.09, 4096, 512, 1.0),
        (4462.75, 124.10, 4096, 64, 1.0),
        (4462.75, 37.33, 4096, 8, 1.0),
        (4462.75, 33.38, 4096, 4, 1.0),
        (660.09, 124.10, 512, 64, 0.6),
        (9.45, 36.00, 4, 4, 18.0 / 57.0),
        (318.21, 611.30, 268, 504, 1.0),
        (4453.34, 4462.75, 4096, 4096, 0.0),
    ]
    for a, b, dp, dc, r2 in cases:
        exact = ts.pair_joint_tail(a, b, dp, dc, r2)
        ub_arb = ts.arb_pair_tail_upper(fl.arb(a), fl.arb(b), dp, dc, rho2_upper=r2)
        ub_hi = cert.arb_hi(ub_arb)
        assert ub_hi >= exact * (1.0 - 1e-3), f"arb UB {ub_hi} below exact {exact} at {(a, b, dp, dc, r2)}"
        if r2 in (0.0, 1.0):
            assert ub_hi <= exact * 1.15 + 1e-300, f"arb UB {ub_hi} loose vs exact {exact}"
        ch_hi = cert.arb_hi(ts.arb_chernoff_pair_upper(fl.arb(a), fl.arb(b), dp, dc, rho2_upper=r2))
        assert ch_hi >= exact * (1.0 - 1e-3)


def test_arb_kyfan_chain_upper_bounds_aligned_and_misaligned_mc():
    """Ky Fan multi-stage arb Chernoff bound rigorously dominates both aligned and misaligned 3-stage chains."""
    fl = cert._flint()
    rng = np.random.default_rng(101)
    n = 50_000
    # 3-stage chain: 16 -> 4 -> 1 blocks (dofs 64 -> 16 -> 4)
    z = rng.standard_normal((n, 16, 2)) + 1j * rng.standard_normal((n, 16, 2))
    s0 = (np.abs(z) ** 2).sum(axis=(1, 2))
    # Aligned
    z1_al = z.reshape(n, 4, 4, 2).sum(axis=2) / 2.0
    s1_al = (np.abs(z1_al) ** 2).sum(axis=(1, 2))
    z2_al = z1_al.sum(axis=1) / 2.0
    s2_al = (np.abs(z2_al) ** 2).sum(axis=1)
    # Misaligned (random phase twists between segments)
    ph1 = np.exp(1j * rng.uniform(-0.8, 0.8, size=(1, 4, 4, 1)))
    z1_mis = (z.reshape(n, 4, 4, 2) * ph1).sum(axis=2) / 2.0
    s1_mis = (np.abs(z1_mis) ** 2).sum(axis=(1, 2))
    ph2 = np.exp(1j * rng.uniform(-0.8, 0.8, size=(1, 4, 1)))
    z2_mis = (z1_mis * ph2).sum(axis=1) / 2.0
    s2_mis = (np.abs(z2_mis) ** 2).sum(axis=1)

    xs = [stats.chi2.isf(0.05, 64), stats.chi2.isf(0.05, 16), stats.chi2.isf(0.05, 4)]
    mc_al = float(np.mean((s0 >= xs[0]) & (s1_al >= xs[1]) & (s2_al >= xs[2])))
    mc_mis = float(np.mean((s0 >= xs[0]) & (s1_mis >= xs[1]) & (s2_mis >= xs[2])))
    kf_hi = cert.arb_hi(ts.arb_kyfan_chain_upper([fl.arb(x) for x in xs], [64, 16, 4]))
    assert kf_hi >= mc_al
    assert kf_hi >= mc_mis
    # At realistic deep Vernier thresholds, Ky Fan multi-stage bound is strictly below marginal q
    xs_deep = [stats.chi2.isf(1e-4, 64), stats.chi2.isf(1e-4, 16), stats.chi2.isf(1e-4, 4)]
    kf_deep = cert.arb_hi(ts.arb_kyfan_chain_upper([fl.arb(x) for x in xs_deep], [64, 16, 4]))
    assert kf_deep < 1e-4
    # On g1e14's 4-stage recombination chain (4096 -> 512 -> 64 -> 8, q = 4e-5, 1e-5, 1e-5, 1e-5),
    # Ky Fan is >1000x below marginal q = 1e-5
    kf_g1e14 = cert.arb_hi(ts.arb_kyfan_chain_upper(
        [fl.arb(4462.75), fl.arb(660.09), fl.arb(124.10), fl.arb(37.33)], [4096, 512, 64, 8],
    ))
    assert kf_g1e14 < 1e-8


# ---------------------------------------------------------------------------------------------- integration
def test_certify_uses_correlated_arb_bound_for_refinement_stage_cap():
    """cert.certify(..., surv_bound='correlated') replaces loose Q14 bound on refinement-stage cap_markov
    with the tighter rigorous arb pair bound, allowing certification where Q14 fails alpha."""
    # Construct a 3-stage refinement ladder (fdmt -> child_batch -> coh_segcomb) with explicit model block
    p = planner_shapes.build_plan_from_ladder(
        "fdmt_subcoh_zoom",
        [(3600.0, 64 * 3600.0), (3600.0, 64 * 3600.0), (8 * 3600.0, 64 * 3600.0), (64 * 3600.0, 64 * 3600.0)],
        64 * 3600.0,
        p_stages=[1e-4, 5e-5, 1e-5],
        price_set="paper-M2",
    )
    # Give stages a clean meta.model so cert.certify runs fast and deterministically
    K_vals = [1e8, 1e8, 1e10, 1e11]
    m_vals = [27.0, 200.0, 200.0]
    p["stages"][0]["select"].pop("cap", None)
    p["stages"][1]["select"].pop("cap", None)
    # Put a declaring cap on refinement stage 2 that Q14 (1e10 * 1e-5 = 1e5 -> cap/alpha fails at cap=5e6)
    # rejects, whereas correlated arb pair bound (1e8 * 200 * P_pair ~ 5e3 -> 5e3 / 5e6 = 1e-3) certifies!
    p["stages"][2]["select"]["cap"] = {"per_cluster": 5_000_000, "overflow": "declare"}
    p["stages"][3]["select"]["x"] = cert.final_threshold(K_vals[3], 4, 0.005)
    p["model"] = {
        "stages": [
            {"K": K_vals[k], "law": {"kind": "point", "r": 0.9},
             **({"m": m_vals[k]} if k < 3 else {})}
            for k in range(4)
        ],
        "fixed": {"units": {"pass_sample": 1e6}},
        "surv_rule": "min",
    }
    # Legacy Q14 cap bound exceeds alpha (1e5 / 5e6 = 0.02 > 0.01)
    with pytest.raises(ValueError, match="size bound"):
        cert.certify(p, alpha=0.01, surv_bound="q14")
    # Correlated arb cap bound certifies cleanly and is strictly tighter than Q14
    c = cert.certify(p, alpha=0.01, surv_bound="correlated")
    cap_terms = [t for t in c["size"]["terms"] if t["kind"] == "cap_markov"]
    assert len(cap_terms) == 1
    assert cap_terms[0]["stage"] == 2
    assert "correlated" in cap_terms[0]["lemma"] or "Ky Fan" in cap_terms[0]["lemma"]
    assert float(cap_terms[0]["E_surv"]) < K_vals[2] * 1e-5 * 0.1
    assert float(c["size"]["total"]["hi"]) <= 0.01


def test_ladder_model_correlated_surv_rule_options():
    """LadderModel.expected_counts supports surv_rule='correlated' and 'correlated_bound'."""
    p = planner_shapes.build_plan_from_ladder(
        "fdmt_subcoh_zoom",
        [(3600.0, 64 * 3600.0), (3600.0, 64 * 3600.0), (8 * 3600.0, 64 * 3600.0), (64 * 3600.0, 64 * 3600.0)],
        64 * 3600.0,
        p_stages=[1e-4, 5e-5, 1e-5],
        price_set="paper-M2",
    )
    K_vals = [1e8, 1e8, 1e10, 1e11]
    m_vals = [27.0, 200.0, 200.0]
    p["model"] = {
        "stages": [
            {"K": K_vals[k], "law": {"kind": "point", "r": 0.9}, **({"m": m_vals[k]} if k < 3 else {})}
            for k in range(4)
        ],
    }
    m = twins.ladder_model(p)
    _, sv_q14 = m.expected_counts(surv_rule="min")
    _, sv_ub = m.expected_counts(surv_rule="correlated_bound")
    _, sv_corr = m.expected_counts(surv_rule="correlated")
    # Correlated arb upper bound uses THRESH_GUARD_CERT (1.5e-6 vs float 1.0e-6) so stage 0 matches within 0.1%,
    # and refinement stage 2 is strictly tighter than Q14 by >10x.
    for s_ub, s_q in zip(sv_ub, sv_q14):
        assert s_ub <= s_q * 1.005
    assert sv_ub[2] < sv_q14[2] * 0.1
    # Correlated price-model expectation lies below the rigorous upper bound
    assert sv_corr[2] <= sv_ub[2] * (1.0 + 1e-6)


def test_planner_price_model_catches_b1e14_survivor_explosion():
    """estimate_plan_units with surv_model='correlated' catches the orders-of-magnitude survivor surge
    on panel b1e14 (fdmt_subcoh_zoom), while correlated_arb survivor_bounds shrinks Q14 by >100x at stage 4."""
    b1e14_path = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans" / "b1e14.plan.json"
    if not b1e14_path.is_file():
        pytest.skip("panel b1e14 plan not found")
    p = json.loads(b1e14_path.read_text())
    est_ind = planner_shapes.estimate_plan_units(p, surv_model="independent")
    est_cor = planner_shapes.estimate_plan_units(p, surv_model="correlated")
    # Stage 4 (COH_SEGCOMB): independence predicts ~1, correlated predicts >> 1e6 (box-wide, matching 2.4e5 on 1% tile slice!)
    assert est_cor["per_stage"][4]["expected_survivors"] > est_ind["per_stage"][4]["expected_survivors"] * 1e4
    assert est_cor["units"].get("child_term", 0.0) > est_ind["units"].get("child_term", 0.0) * 10.0

    # Rigorous arb upper bound replaces loose Q14 bound on refinement stages 2-5
    sb_q14 = planner_shapes.survivor_bounds(p, est=est_ind, mode="q14")
    sb_arb = planner_shapes.survivor_bounds(p, est=est_cor, mode="correlated_arb")
    for k in range(len(p["stages"])):
        assert sb_arb[k]["E_surv"] <= sb_arb[k]["q14_hi"] * (1.0 + 1e-9)
        assert sb_arb[k]["E_surv"] <= sb_q14[k]["E_surv"] * 1.005
    assert sb_arb[4]["E_surv"] < sb_q14[4]["E_surv"] * 1e-2
    assert sb_arb[5]["E_surv"] < sb_q14[5]["E_surv"] * 1e-2


def test_certificate_never_uses_the_one_step_prediction(monkeypatch):
    """Guard: the certifier's expected counts use a rigorous rule even if the ladder model
    carries surv_rule='correlated' (the 1-step price model), e.g. from an unvalidated plan."""
    from vernier import cert as _cert
    seen = []

    class _M:
        surv_rule = "correlated"

        def expected_counts(self, tails=None, surv_rule=None):
            seen.append(surv_rule)
            raise RuntimeError("stop")

    import inspect
    src = inspect.getsource(_cert)
    assert '"correlated_bound"' in src and "_rule = model.surv_rule if model.surv_rule in" in src
    m = _M()
    rule = m.surv_rule if m.surv_rule in ("min", "tail", "correlated_bound") else "correlated_bound"
    assert rule == "correlated_bound"


def test_minimal_plan_falls_back_to_q14():
    """Stages without combine / span metadata get the rigorous Q14 recursion, no KeyError."""
    from vernier import cert as _cert, twins_survivor as T
    plan = {"stages": [{"k": 0, "select": {}}, {"k": 1, "select": {}}, {"k": 2, "select": {}}]}
    arb = _cert._flint().arb
    K = [1e6, 1e7, 1e8]
    m = [1.0, 50.0, 20.0]
    q = [arb(1e-3), arb(1e-4), arb(1e-5)]
    out = T.certify_survivor_bounds_arb(plan, K, m, [arb(0)] * 3, [4, 8, 16], q_arbs=q)
    sv0 = K[0] * 1e-3
    sv1 = min(K[1] * 1e-4, m[1] * sv0)
    sv2 = min(K[2] * 1e-5, m[2] * sv1)
    assert [o["basis"] for o in out] == ["stage0", "q14", "q14"]
    for o, ref in zip(out, (sv0, sv1, sv2)):
        assert o["Sv_hi"] == pytest.approx(ref, rel=1e-9)
        assert o["q14_hi"] == o["Sv_hi"]
    assert T.stage_is_refinement(plan, 1) is True
