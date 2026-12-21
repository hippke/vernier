# SPDX-License-Identifier: GPL-3.0-or-later
"""Restricted caps from survivor bounds: cap_markov terms in the certificate,
survivor RAM. Refinement stages (child re-tests mostly the parent's data) use the rigorous Q14 bound, stage 0 and
new-data stages the planner's expectation; plans whose caps cannot keep the Markov terms small are measured-only."""
import copy

import pytest

from vernier import planner_adapters as A, planner_shapes as S, prices


@pytest.fixture(scope="module")
def atlas(atlas_by_id):
    return atlas_by_id


def _plan(row):
    p, *_ = A.AtlasShapeAdapter(row["shape"])._plan_from_row(
        copy.deepcopy(row), S.REF_BOX, S.REF_DATA_LAYOUT, "paper-V2", "b_incl", 1e20, validate=True
    )
    return p


def _sc_bcc(atlas):
    """A certifiable, capped sc_bcc design with refinement stages, chosen independently of atlas order."""
    rows = [
        r for r in atlas.values()
        if r.get("shape") == "sc_bcc"
        and isinstance(r.get("plan"), dict)
        and len(r["plan"].get("stages", [])) > 1
        and any(not S.stage_tests_new_data(r["plan"], k) for k in range(1, len(r["plan"]["stages"])))
    ]
    # Prefer already-certified designs with moderate budget (certifiable caps) to avoid scanning measured-only rows
    rows.sort(key=lambda r: (not bool(r.get("certified")), abs(float(r.get("C_incl") or 1e18) - 1e18), r["id"]))
    for row in rows:
        p = _plan(row)
        pf = (p.get("meta") or {}).get("planfix", {})
        if (not pf.get("uncertified") and "cap_eps" in pf and len(p["stages"]) > 1
                and any(not S.stage_tests_new_data(p, k) for k in range(1, len(p["stages"])))):
            return p
    pytest.skip("no certifiable sc_bcc design in the atlas")


def test_refinement_stage_cap_uses_the_q14_bound(atlas, monkeypatch):
    """A refinement stage's cap / cap_markov term uses a RIGOROUS
    bound: the Q14 recursion or the correlated arb bound (min of Q14, SVD-monotone pair bounds, Ky Fan chains), so never
    above Q14 and never the 1-step correlated price-model prediction."""
    p = _sc_bcc(atlas)
    est = S.estimate_plan_units(p)
    S.conform_caps(p, est=est)    # raising caps to the rigorous instance bound is idempotent
    sb = S.survivor_bounds(p, est)
    eps = p["meta"]["planfix"]["cap_eps"]
    refin = [k for k in range(1, len(p["stages"])) if not S.stage_tests_new_data(p, k)]
    assert refin, "sc_bcc: stages after 0 re-test the same year of data"
    for k in range(1, len(p["stages"])):
        st = p["stages"][k]
        if k in refin:
            assert sb[k]["basis"] != "correlated" and sb[k]["basis"] != "planner"
            assert sb[k]["E_surv"] <= float(sb[k]["q14_hi"]) * (1 + 1e-9)    # rigorous and never above Q14
            cap = st["select"].get("cap")
            if cap:
                assert (cap.get("per_tile") or cap.get("per_cluster")) >= sb[k]["E_surv"] / eps * (1 - 1e-9)
    # the certificate's term for a refinement stage carries the rigorous value
    monkeypatch.setattr(A, "FINAL_SIZE_CHECK", False)   # cap terms only; final size: test_survivor_bounds
    c = A._build_certificate(p, S.REF_DATA_LAYOUT, 50.0, 1e18, 1e18, prices.resolve_table("paper-V2"))
    terms = {t["stage"]: t for t in c["size"]["terms"] if t["kind"] == "cap_markov"}
    k = refin[0]
    assert "Q14" in terms[k]["lemma"] or "Ky Fan" in terms[k]["lemma"] or "SVD" in terms[k]["lemma"]
    assert float(terms[k]["E_surv"]) <= float(sb[k]["q14_hi"]) * (1 + 1e-8)
    assert float(c["size"]["total"]["hi"]) <= 0.01


def test_new_data_stage_is_bounded_rigorously(atlas):
    """A new-data stage re-tests half of its parent's data, so the planner expectation
    E_eval q_k (independence) is no bound (measured 6-8x above it on e1600_jagged): every stage k >= 1 gets the
    rigorous instance-basis bound, and stage 0 the exact expectation K_0 Q(x'_0) on the executor's bank."""
    # Pre-filter rows whose stored plan already has a new-data stage so we only conform 1 plan instead of scanning ~40
    rows = [
        r for r in atlas.values()
        if r.get("shape") == "mtf"
        and isinstance(r.get("params"), dict)
        and isinstance(r.get("plan"), dict)
        and any(S.stage_tests_new_data(r["plan"], k) for k in range(1, len(r["plan"]["stages"])))
    ]
    rows.sort(key=lambda r: r["id"])
    for r in rows:
        p = _plan(r)
        news = [k for k in range(1, len(p["stages"])) if S.stage_tests_new_data(p, k)]
        if news:
            sb = S.survivor_bounds(p)
            assert all(sb[k]["basis"] != "planner" for k in news)
            assert sb[0]["basis"] == "stage0"
            return
    pytest.skip("no mtf atlas row with a new-data stage")


@pytest.mark.smoke
def test_unsizable_caps_omit_cap_instead_of_refusing():
    """FIX-PLAN B4: when need = ceil(E0 #surv / eps) > CAP_MAX (int64), omit 'cap' instead of stamping
    measured-only (plan.c supports cap-less stages with an unbounded buffer, loud VN_ENOMEM, and zero Markov FA)."""
    p = {"meta": {}, "stages": [
        {"k": 0, "L": 1.0, "select": {"kind": "chi2_tail", "x": 1.0, "dof": 4, "cap": {"per_tile": 200000, "overflow": "declare"}},
         "bank": {"kind": "fftgrid"}},
        {"k": 1, "L": 1.0, "select": {"kind": "union_final", "x": 50.0, "dof": 4, "alpha": 0.01}, "bank": {"kind": "children", "m_max": 8}}]}
    est = {"per_stage": [{"evaluated": 1e30, "expected_survivors": 1e29, "K_full": 1e30},
                         {"evaluated": 8e29, "expected_survivors": 1.0, "K_full": 1e30}]}
    S.conform_caps(p, est=est)
    assert "uncertified" not in p["meta"]["planfix"]
    assert p["meta"]["planfix"]["caps_omitted"] == [0]
    assert "cap" not in p["stages"][0]["select"]
    assert S.cap_markov_terms(p, est=est) == []


def test_survivor_memory_enters_the_ram_model(atlas):
    rows = [r for r in atlas.values() if r.get("shape") == "sc_bcc" and isinstance(r.get("plan"), dict)]
    p = _plan(rows[-1])
    sv = S.survivor_ram_bytes(p)
    assert S.estimate_ram_bytes(p) >= sv
    q = copy.deepcopy(p)
    ram = S.fit_tile_to_ram(q, int(14e9))
    if ram <= 14e9:
        assert S.survivor_ram_bytes(q) <= sv * 1.0001
        assert S._tile_band_components(q)["n_tiles"] >= S._tile_band_components(p)["n_tiles"]
