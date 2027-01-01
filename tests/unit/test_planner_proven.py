# SPDX-License-Identifier: GPL-3.0-or-later
"""The planner ranks proven certificates first: a best-effort (unproven) certificate never outranks a proven candidate;
it is picked only when no proven candidate fits the budget, and the report flags it (certificate_proven False)."""
import os

import pytest

from vernier import planner, planner_shapes as S, prices

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REF_PRICES = os.path.join(ROOT, "tests", "data", "prices", "bench_prices_ref.json")


def _cert(**meta):
    return {"meta": meta}


def test_cert_proven_records():
    P = planner.cert_proven
    assert P(_cert())                                                   # closed-form ladder: no fidelity record
    assert P(_cert(mtf_fidelity={"verdict": "gap", "transfer": "proven (equal executed signature)"}))
    assert not P(_cert(mtf_fidelity={"verdict": "gap", "transfer": "unproven: the row-level certificate certifies another"}))
    assert not P(_cert(mtf_fidelity={"verdict": "gap"}))                 # best effort without a transfer verdict
    assert P(_cert(n2_stage0_fidelity={"verdict": "covered: equal executed geometry", "transfer": "proven",
                                       "stages_ge1": {"verdict": "proven: combined executed-geometry certificate"}}))
    assert not P(_cert(n2_stage0_fidelity={"verdict": "covered: equal executed geometry", "transfer": "proven",
                                           "stages_ge1": {"verdict": "unproven at stages >= 1: executed child lattices"}}))
    assert not P(_cert(n2_stage0_fidelity={"verdict": "gap: stage 0 not certified as executed"}))
    assert P(_cert(ss_fidelity={"verdict": "covered: equal executed key", "transfer": "proven"}))
    assert not P(_cert(ss_fidelity={"verdict": "unproven: SS-chain stages not certified as executed"}))


@pytest.mark.slow
@pytest.mark.timeout(900)
def test_best_effort_never_outranks_proven():
    """core_s 1 core-h on the reference box (the 41-budget sweep's h+0.0): the SS-chain Js > 1 row unify-0367 has a
    best-effort certificate of 17.23 (unproven), the N2 row sl_m10_n2_k5_s_41 a proven certificate (15.76 under N2 law
    v5; 17.56 under law v6 (per-box shift mixtures); 17.39 with the per-segment off-bin law, min(v6, offbin_seg/3)); the proven one wins and every unproven candidate is listed below the proven ones."""
    if not os.path.exists(REF_PRICES):
        pytest.skip("reference prices not present")
    tab = prices.resolve_table(REF_PRICES)
    p, c, r = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, 3600.0, prices=tab, objective="core_s",
                           knobs={"rebalance": False}, sa_steps=0, time_limit_s=600.0)
    assert r["certificate_proven"] is True and planner.cert_proven(c)
    assert p["meta"]["atlas_id"] == "sl_m10_n2_k5_s_41" and r["D_cert"] == pytest.approx(17.39, abs=0.005)   # min(law v6, offbin_seg/3)
    lb = r["leaderboard"]
    flags = [e["proven"] for e in lb]
    assert flags == sorted(flags, reverse=True)          # every best-effort entry ranks after every proven one
    # law v6 lifts the proven N2 pick above unify-0367's best-effort 17.23; the SS-chain candidate stays ranked below
    # every proven entry (the deeper-unproven case itself is test_cert_proven_records + the ordering assertion above)
    unproven = [e for e in lb if not e["proven"]]
    assert any(e["shape"] == "ss_chain" for e in unproven)
