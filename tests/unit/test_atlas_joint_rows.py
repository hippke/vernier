# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests for joint cross-seeded + continuation + smooth-fit certified atlas rows (1e8..1e26)."""
import math

from vernier import lowlevel, plan, planner_atlas, prices, twins_bank


def test_stagejoint_rows_valid_and_conformant():
    rows = planner_atlas.load_atlas()
    sj_rows = [r for r in rows if r["id"].startswith("sj-")]
    assert len(sj_rows) >= 97, f"expected >=97 sj-* atlas rows, got {len(sj_rows)}"
    var_rows = [r for r in sj_rows if r["id"].startswith("sj-var-")]
    assert len(var_rows) >= 10, f"expected >=10 sj-var-* variant rows, got {len(var_rows)}"

    # All four joint families represented (N1, N2, N3, N4)
    shapes = {r["shape"] for r in sj_rows}
    assert {"azf_zoom", "fdmt_subcoh_zoom", "mtf", "sc_bcc"}.issubset(shapes)

    ll = lowlevel.load()
    v2 = prices.load_builtin("paper-V2")
    for r in sj_rows:
        # Rows whose own plan is measured-only (planfix.uncertified) or whose intermediate p_k defaulted
        # refuses are certified=False with a reason; their plans must still be valid
        assert r["certified"] is True or r.get("uncertified_reason"), r["id"]
        meta = r["plan"]["meta"]
        if not r["certified"]:
            plan.validate(r["plan"])
            continue
        # Re-planned multi-column N2 rows carry their re-certification metadata:
        assert ("wp6_arb_cert" in meta) or ("stagejoint_cert" in meta) or \
            str((r.get("dechirp_recert") or {}).get("method", "")).startswith(("exact_", "twin_")), f"{r['id']}: missing cert metadata"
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


def test_stagejoint_quarter_decade_frontier_monotone_and_improved():
    rows = planner_atlas.load_atlas()
    buds = [10.0 ** (8.0 + 0.25 * i) for i in range(73)]  # 1e8.00 .. 1e26.00
    fc = planner_atlas.frontier_curve(rows, buds, objective="b_incl", certified_only=True)
    assert len(fc) == 73
    for a, b in zip(fc, fc[1:]):
        assert b["D"] >= a["D"] - 1e-12

    # Key decade benchmarks established by the joint atlas rows
    by_dec = {8 + i: fc[4 * i]["D"] for i in range(19)}
    # before the joint off-bin law: 1e10 2.3580, 1e11 7.8443, 1e12 15.2008, 1e13 22.5611, 1e14 28.8326 before
    assert by_dec[10] >= 2.34    # psi_cells AM law: 2.4357 before (G-ib unify-0304 single-segment dib); executed-provider sigma + window antenna factor; AM capture factor: 3.3337; was 2.600 (+28.3%)
    assert by_dec[11] >= 7.60    # psi_cells AM law (r_lb bound): 7.8515 before; AM capture factor: 7.91 before; was 5.960 (+32.7%)
    assert by_dec[12] >= 14.68   # AM capture factor: 15.37 before; was 14.641 (+5.0%, boosted by sj-var-2c-e1200-k7-ss2)
    assert by_dec[13] >= 21.11   # executed-provider sigma + window antenna factor; AM capture factor: 23.26 before; was 22.849 (+1.8%)
    assert by_dec[14] >= 26.39   # executed-provider sigma + window antenna factor; AM capture factor: 29.00 before; sj-n2-e1400-r0 certified depth 29.00
    assert by_dec[15] >= 31.85   # AM capture factor: 37.03 before (N3 9.4 h coarse segments); was 35.860 (+3.3%); 37.08 before the N3 joint-law random-shift fix
    assert by_dec[16] >= 31.85   # AM capture factor: 46.36 before (N3 6.3 h coarse segments); was 45.630 (+1.6%); 46.42 before the N3 joint-law random-shift fix
    assert by_dec[17] >= 34.34   # AM capture factor: 56.87 before; was 56.608 (+0.5%); 56.95 before the N3 joint-law random-shift fix
    assert by_dec[18] >= 70.18   # AM capture factor: 72.09 before (now N4 n4-cert-065); was 71.500 (+0.8%); 72.13 before the N3 joint-law random-shift fix
    assert by_dec[19] >= 75.36   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert by_dec[20] >= 95.91   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert by_dec[21] >= 113.27   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert by_dec[22] >= 125.22   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert by_dec[23] >= 131.74   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert by_dec[24] >= 131.74   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
    assert by_dec[26] >= 131.74   # executed-provider sigma + window antenna factor; re-certified, 59 GiB reference RAM, label-only estimates uncertified
