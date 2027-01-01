# SPDX-License-Identifier: GPL-3.0-or-later
"""Degenerate-box regression: a narrow box fd = (-1e-10, 0), fdd = (0, 0) on 30 d of synthetic
data at "10 core-s" got an 'h' design with D 3.25 while the age box that contains it got mtf with D 20.97. A smaller
box must never certify shallower. Cause: shape routing (planner._select_shapes) and atlas seeding
(planner_atlas.nearest_seeds) scaled the budget by box_volume_ratio, which sits at its 1e-12 floor on a degenerate box
(eff_b ~6e22 b: only the sc_bcc / coherent_prefix / h regime was searched), while the rows' PRICES on such a box are
stage-0 template counts. Degenerate boxes now route and seed by the rows' prices on the box."""
import math

import pytest

import vernier
from vernier import planner as P
from vernier import planner_adapters as pa
from vernier import planner_atlas as pat
from vernier import planner_shapes as ps
from vernier import prices as pr

SKY = dict(ra="23h23m27.9s", dec="+58d48m42s")
F = (200.0, 200.5)


@pytest.fixture(scope="module")
def setup(vernier_lib):
    d = vernier.Data.synthetic(F, duration_days=30.0, detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0, duty=0.75,
                               seed=42)
    t_mid = 0.5 * (d.window_gps[0] + d.window_gps[1])
    thin = vernier.Target(f=F, fd=(-1e-10, 0.0), fdd=(0.0, 0.0), **SKY)
    age = vernier.Target(f=F, age_yr=330, **SKY)
    return d, thin, age, thin.to_box(ref_time=t_mid), age.to_box(ref_time=t_mid)


def _best_feasible(tc, budget):
    best = {}
    for c, D, sh in tc.values():
        if c <= budget * (1 + 1e-9) and D > best.get(sh, 0.0):
            best[sh] = D
    return best


@pytest.mark.timeout(300)
def test_degenerate_box_routes_by_its_own_prices(setup):
    """The thin box is degenerate and is routed / seeded by priced rows; its searched shapes include the shape that
    wins the containing box, and its best priced feasible depth is not below the containing box's."""
    d, _, _, b_thin, b_age = setup
    assert ps.box_is_degenerate(b_thin) and not ps.box_is_degenerate(b_age)
    table = pr.resolve_table("paper-M2")
    atlas = pat.load_atlas()
    tc_thin = pa.time_price_atlas(atlas, b_thin, d.layout, table, objective="core_s")
    assert tc_thin, "degenerate box: rows must be priced on the box"
    assert pa.time_price_atlas(atlas, b_age, d.layout, table, objective="core_s") is None   # unchanged path
    sel_thin = P._select_shapes("auto", 10.0, b_thin, "core_s", None, table=table, time_costs=tc_thin)
    sel_age = P._select_shapes("auto", 10.0, b_age, "core_s", None, table=table, time_costs=None)
    assert "mtf" in sel_age and "mtf" in sel_thin, (sel_thin, sel_age)   # before: thin ['sc_bcc', 'coherent_prefix', 'h']
    # the containing box's rows priced by volume (its own routing): best feasible depth per shape
    tc_age = {}
    for sh in sel_age:
        ad = pa.get_adapter(sh)
        for s in ad.seeds(atlas, 10.0, b_age, objective="core_s", table=table):
            r = s["atlas_row"]
            try:
                _, D, c, *_ = ad._scale_row(r, b_age, d.layout, table, "core_s", price_only=True, read_only=True)
            except Exception:  # noqa: BLE001
                continue
            tc_age[r["id"]] = (c, D, sh)
    best_thin = max(_best_feasible(tc_thin, 10.0).values())
    best_age = max(_best_feasible(tc_age, 10.0).values())
    assert best_thin >= best_age, (best_thin, best_age)
    # seeds of the thin box are near its budget in priced cost (before: the most expensive rows of the atlas)
    seeds = pat.nearest_seeds(atlas, 10.0, shape="mtf", objective="core_s", n=12, box=b_thin, table=table,
                              time_costs=tc_thin)
    assert seeds and any(tc_thin[s["id"]][0] <= 10.0 for s in seeds if s["id"] in tc_thin)
    # degenerate boxes do not share the cache entry of another degenerate box with the same volume floor
    b2 = dict(b_thin, fd={"rule": "range", "lo": -1e-9, "hi": 0.0})
    assert ps.box_is_degenerate(b2)
    assert pa.time_price_atlas(atlas, b2, d.layout, table, objective="core_s") is not tc_thin


@pytest.mark.slow
@pytest.mark.timeout(900)
def test_narrow_box_never_certifies_shallower_than_its_container(setup):
    """End to end (vernier.plan_search, 10 core-s): the narrow box's certified depth >= the containing age box's
    (before the fix: 3.25 vs 20.97)."""
    d, thin, age, _, _ = setup
    des_thin = vernier.plan_search(thin, d, budget="10 core-s", time_limit_s=30.0)
    des_age = vernier.plan_search(age, d, budget="10 core-s", time_limit_s=30.0)
    assert math.isfinite(des_thin.depth) and des_thin.depth >= des_age.depth, (des_thin.depth, des_age.depth)
