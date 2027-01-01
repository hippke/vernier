# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests for high-budget atlas additions (1e22..1e26 quarter-decade grid) and unify-0167..0171 repair."""
import math

from vernier import lowlevel, plan, planner_atlas, prices, twins_bank


def test_unify_0167_0171_full_ladders_and_c_decode():
    rows = {r["id"]: r for r in planner_atlas.load_atlas()}
    ll = lowlevel.load()
    for i in range(167, 172):
        rid = f"unify-{i:04d}"
        r = rows[rid]
        # These 1-yr designs need 1e10-4e11 GiB even after tile fitting -> certified=False (reference RAM)
        assert r["certified"] is True or "reference RAM" in (r.get("uncertified_reason") or "")
        assert r["shape"] == "coherent_prefix"
        assert len(r["ladder"]) == 9, f"{rid}: expected 9 stages, got {len(r['ladder'])}"
        assert len(r["plan"]["stages"]) == 9
        assert math.isclose(r["T_K"], 365.0 * 86400.0, rel_tol=1e-6)
        assert math.isclose(r["ladder"][-1][1], 365.0 * 86400.0, rel_tol=1e-6)
        plan.validate(r["plan"])
        assert plan.uncertifiable_reasons(r["plan"]) == []
        cp = lowlevel.Plan(ll, plan.canonical_bytes(r["plan"]))
        assert cp.sha256 == plan.sha256(r["plan"])
        assert cp.n_tiles() >= 1
        del cp


def test_stagesweep_dense_quarter_decade_rows_valid_and_monotone():
    rows = planner_atlas.load_atlas()
    ss_rows = [r for r in rows if r["id"].startswith("ss-")]
    sc_rows = [r for r in ss_rows if r["id"].startswith("ss-scbcc-")]
    cp_rows = [r for r in ss_rows if r["id"].startswith("ss-cohpref-")]
    k1_rows = [r for r in ss_rows if r["id"].startswith("ss-k1coh-")]
    assert len(sc_rows) >= 17
    assert len(cp_rows) >= 17
    assert len(k1_rows) >= 3

    ll = lowlevel.load()
    v2 = prices.load_builtin("paper-V2")
    for r in ss_rows:
        # Fail-closed rows (ss-k1coh-e2650/2675/2700, unrealisable A3* bank) are
        # certified=False with a reason; their plans must still be valid
        assert r["certified"] is True or r.get("uncertified_reason") or (r.get("cert_audit") or {}).get("uncertified_reason"), r["id"]
        if not r["certified"]:
            plan.validate(r["plan"])
            continue
        assert "wp6_arb_cert" in r["plan"]["meta"]
        plan.validate(r["plan"])
        assert plan.uncertifiable_reasons(r["plan"]) == []
        cp = lowlevel.Plan(ll, plan.canonical_bytes(r["plan"]))
        assert cp.sha256 == plan.sha256(r["plan"])
        assert cp.n_tiles() >= 1
        del cp
        for k in range(len(r["plan"]["stages"])):
            g = twins_bank.plan_bank_geom(r["plan"], k)
            assert g["f_bin_hz"] > 0
        wc = prices.plan_wall_cost(r["plan"], v2, objective="b_incl", pick_variants=False, best_exact=False)
        assert wc["b_incl"] > 0 and math.isfinite(wc["b_incl"])

    # Dense frontier monotonicity from 1e22 to 1e26 (quarter decades)
    buds = [10.0 ** (22.0 + 0.25 * i) for i in range(17)]
    fc = planner_atlas.frontier_curve(rows, buds, objective="b_incl", certified_only=True)
    assert fc[0]["D"] >= 125.22   # executed-provider sigma + window antenna factor (was 132.30); re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert fc[4]["D"] >= 131.74   # executed-provider sigma + window antenna factor (was 133.69); re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert fc[8]["D"] >= 131.74   # executed-provider sigma + window antenna factor (was 133.69); re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert fc[12]["D"] >= 131.74   # executed-provider sigma + window antenna factor (was 133.69); re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert fc[16]["D"] >= 131.74   # executed-provider sigma + window antenna factor (was 133.69); re-certified, 59 GiB reference RAM, label-only estimates uncertified
    for a, b in zip(fc, fc[1:]):
        assert b["D"] >= a["D"] - 1e-12
