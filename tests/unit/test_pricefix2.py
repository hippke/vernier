# SPDX-License-Identifier: GPL-3.0-or-later
"""Rows-attached kernels tables are valid planner inputs; rows_scope "sc_bcc" prices only the SC-BCC family
with the production rows; the planner knob "price_rows" is on by default (False = probe prices)."""
import json
from pathlib import Path

import pytest

from vernier import planner, prices as P, price_rows as PR
from vernier.schema import SchemaError

ROOT = Path(__file__).resolve().parents[2]
PLANS = {p.name.split(".")[0]: p for p in (ROOT / "tests/data/plans").glob("*.plan.json")}
TAB = ROOT / "tests/data/prices/bench_baseline_ref.json"


def _plan(name):
    return json.loads(PLANS[name].read_text())


def test_rows_table_passes_the_schema_check():
    tab = P.resolve_table(str(TAB))
    t2 = P.attach_price_rows(tab, PR.default_rows())
    assert P.resolve_table(t2) is t2          # was a SchemaError (planner.plan rejected rows tables)
    t3 = P.attach_price_rows(tab, PR.default_rows(), rows_scope="sc_bcc")
    assert P.resolve_table(t3)["rows_scope"] == "sc_bcc" and t3["name"].endswith(":sc_bcc")
    with pytest.raises(ValueError):
        P.attach_price_rows(tab, PR.default_rows(), rows_scope="bogus")
    bad = dict(t2, price_rows={"schema": "nope"})
    with pytest.raises(SchemaError):
        P.check_table(bad)


def test_rows_apply_family_gate():
    assert PR.rows_apply(_plan("b1e20")) and PR.rows_apply(_plan("b1e25"))
    for n in ("b1e08", "b1e10", "b1e16", "b3e10", "delta_1e13"):
        assert not PR.rows_apply(_plan(n)), n
        assert PR.rows_apply(_plan(n), "all")


@pytest.mark.parametrize("name", ["b1e20", "b1e16", "b1e10"])
def test_sc_bcc_scope_prices_only_the_family_with_rows(name):
    tab = P.resolve_table(str(TAB))
    plan = _plan(name)
    base = P.plan_wall_cost(plan, tab)
    t_all = P.attach_price_rows(tab, PR.default_rows())
    t_sc = P.attach_price_rows(tab, PR.default_rows(), rows_scope="sc_bcc")
    w_all = P.plan_wall_cost(plan, t_all)
    w_sc = P.plan_wall_cost(plan, t_sc)
    if PR.rows_apply(plan):
        assert w_sc["pricing_mode"] == "kernels+rows"
        assert w_sc["core_s_raw"] == pytest.approx(w_all["core_s_raw"], rel=1e-12)
    else:
        assert w_sc["pricing_mode"] == "kernels"
        assert w_sc["core_s_raw"] == pytest.approx(base["core_s_raw"], rel=1e-12)


def test_planner_knob_price_rows():
    tab = P.resolve_table(str(TAB))
    assert planner._price_rows_table(tab, None, "core_s")["rows_scope"] == "sc_bcc"      # default on
    assert planner._price_rows_table(tab, {"price_rows": False}, "core_s") is tab
    assert planner._price_rows_table(tab, {"price_rows": True}, "b_incl") is tab      # operation counts: never
    t = planner._price_rows_table(tab, {"price_rows": True}, "core_s")
    assert t["price_rows"]["fingerprint"] == PR.load_named(planner.PRICE_ROWS_KNOB_TABLE)["fingerprint"] and t["rows_scope"] == "sc_bcc"
    t2 = planner._price_rows_table(tab, {"price_rows": "all"}, "core_s")
    assert t2.get("rows_scope", "all") == "all"
    assert planner._price_rows_table(t, {"price_rows": True}, "core_s") is t          # already carries rows


def test_rows_s3_ship_knob_table_and_s0k():
    """rows-ref-s3 is the knob table; its rows were measured with the s0k stage-0 kernels, so the s0k price factor is 1 under it."""
    import hashlib
    from vernier import price_rows as _pr
    doc = PR.load_named("s3")
    body = json.dumps(doc["rows"], sort_keys=True, default=float)
    assert hashlib.sha256(body.encode()).hexdigest()[:12] == doc["fingerprint"]
    assert planner.PRICE_ROWS_KNOB_TABLE == "s3" and doc.get("s0k_in_rows") is True
    assert {r["key"]["kernel"] for r in doc["rows"]} == {r["key"]["kernel"] for r in PR.load_named("rc21")["rows"]}
    tab = P.resolve_table(str(TAB))
    plan = _plan("b1e20")
    with _pr.s0k_price_set(True):
        a = PR.plan_cost(plan, tab, doc)["core_s_raw"]
    b = PR.plan_cost(plan, tab, doc)["core_s_raw"]
    assert a == pytest.approx(b, rel=1e-12)
    assert P.resolve_table("local-epyc4565p-s3")["schema"] == "vernier-prices/1"


def test_rows_r77_ship_and_resolve_exec_res_per_kernel():
    import copy
    import hashlib
    from vernier import planner_execres as X
    doc = PR.load_named("r77")
    body = json.dumps(doc["rows"], sort_keys=True, default=float)
    assert hashlib.sha256(body.encode()).hexdigest()[:12] == doc["fingerprint"]
    assert PR.default_rows()["version"] == "r33"            # the default rows (rebalance knob) are unchanged
    assert doc.get("tile_ws") is False
    tab = P.resolve_table(str(TAB))
    plan = _plan("b1e20")
    t77 = P.attach_price_rows(tab, doc, rows_scope="sc_bcc")
    t33 = P.attach_price_rows(tab, PR.default_rows(), rows_scope="sc_bcc")
    assert X.rows_priced(plan, t77) and not X.rows_priced(plan, t33) and not X.rows_priced(plan, tab)
    assert not X.rows_priced(_plan("b1e16"), t77)
    v = {"shift": "coarse", "pc": 1, "cc": 2, "pf": 1, "cf": 1}
    q = X.apply(plan, v, factor=1.0, source=X.ROWS_PRICE_SOURCE)
    assert q["meta"]["exec_res"]["price_factor"] == 1.0
    c0 = PR.plan_cost(plan, tab, doc)
    c1 = PR.plan_cost(q, tab, doc)
    k0 = c0["per_stage"][0]["parts"]["combine"]
    assert c1["per_stage"][0]["parts"]["combine"] > k0 * 1.05     # coarse columns x2 cost stage 0 (cc_exp)
    # r33 rows: no exec_res terms (bit-identical prices for older row files)
    a = PR.plan_cost(plan, tab, PR.default_rows())["per_stage"][0]["parts"]["combine"]
    b = PR.plan_cost(q, tab, PR.default_rows())["per_stage"][0]["parts"]["combine"]
    assert a == pytest.approx(b, rel=1e-12)


def test_execres_search_per_kernel_uses_factor_one():
    from vernier import planner_execres as X
    plan = _plan("b1e20")
    seen = []

    def ev(q):
        seen.append((q.get("meta") or {}).get("exec_res"))
        return 1.0 + 0.01 * len(seen), 10.0, None
    best = X.search(plan, ev, budget=10.0, grid={"shift": ("none", "coarse"), "pc": (1,), "cc": (1, 4), "pf": (1,), "cf": (1,)},
                    per_kernel=True)
    assert best is not None and best[1] == pytest.approx(10.0)     # cost not multiplied by a whole-plan factor
    assert all(m is None or m["price_factor"] == 1.0 for m in seen)
    assert len(seen) == 4                                           # cc 4 is offered when priced per kernel
    seen.clear()
    X.search(plan, ev, budget=100.0, grid={"shift": ("none", "coarse"), "pc": (1,), "cc": (1, 4), "pf": (1,), "cf": (1,)})
    assert len(seen) == 2                                           # legacy: only variants with a measured factor


def test_rc21_n2_rows_and_scope():
    import hashlib
    doc = PR.load_named("rc21")
    body = json.dumps(doc["rows"], sort_keys=True, default=float)
    assert hashlib.sha256(body.encode()).hexdigest()[:12] == doc["fingerprint"]
    for n in ("b1e12", "b1e14", "b3e10"):
        assert PR.rows_apply(_plan(n), "n2"), n
        assert PR.rows_apply(_plan(n), "sc_bcc+n2"), n
    assert PR.rows_apply(_plan("b1e20"), "sc_bcc+n2")
    assert not PR.rows_apply(_plan("b1e20"), "n2")
    for n in ("b1e16", "b1e18"):   # N3 mtf plans excluded until the executed stage-0 law
        assert not PR.rows_apply(_plan(n), "n2"), n
        assert not PR.rows_apply(_plan(n), "sc_bcc+n2"), n
        assert PR.rows_apply(_plan(n), "all"), n
    tab = P.resolve_table(str(TAB))
    t = planner._price_rows_table(tab, {"price_rows": "sc_bcc+n2"}, "core_s")
    assert t["rows_scope"] == "sc_bcc+n2"
    # the n2 scopes attach the knob table (s3 = rc21's N2 rows x measured B/A); rc21 when the knob table is r77
    assert t["price_rows"]["fingerprint"] == PR.load_named(planner.PRICE_ROWS_KNOB_TABLE)["fingerprint"]
    assert planner._price_rows_table(tab, {"price_rows": "sc_bcc+n2"}, "b_incl") is tab


def test_grid_total_per_tile_and_braking_wedge():
    import copy
    from vernier import planner_shapes as S, price_counts as PC
    pl = copy.deepcopy(_plan("b1e16"))
    pl["box"]["rect_at_fmax"] = "per_tile"
    pl["box"]["f"] = [20.0, 1500.0]
    pl["box"]["fd"] = {"rule": "age", "tau_s": 10414008000.0}
    pl["box"]["fdd"] = {"rule": "braking", "n_lo": 0.0, "n_hi": 7.0}
    est = S.estimate_plan_units(pl)
    nt = float(S._tile_band_components(pl)["n_tiles"])
    Kg, how = PC.grid_total(pl, 1, est, nt)
    Kf = float(est["per_stage"][1]["K_full"])
    assert how == "geom_per_tile"
    assert 0.1 * Kf <= Kg <= 3.0 * Kf


def test_time_price_atlas_cache_hits_across_load_atlas_calls():
    from vernier import planner_adapters as PAD, planner_atlas as PA, planner_shapes as S
    a1 = PA.load_atlas(None, antenna_ab=False, antenna_f=None, keep_mask=False)[:2]
    a2 = list(a1)
    assert id(a1) != id(a2)
    tab = P.resolve_table(str(TAB))
    c1 = PAD.time_price_atlas(a1, S.REF_BOX, S.REF_DATA_LAYOUT, tab, objective="core_s")
    c2 = PAD.time_price_atlas(a2, S.REF_BOX, S.REF_DATA_LAYOUT, tab, objective="core_s")
    assert c1 is c2
