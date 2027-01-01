# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner stage-0 price count and certificate union bounds of per-tile braking wedges.

- the planner prices stage 0 of a per-tile braking wedge at the executed bank (sum over the fd x fdd cells, each a padded
  bank region; exec.c evaluated[0] = vn_bank_count per tile), not at the rectangle x area factor / A3* continuum model;
- per_tile_cell_bound_fast (closed form, O(f tiles)) is a rigorous upper bound of the vectorised per-cell bound;
- the per-cell union bound on stage-k children (k >= 1) covers every cell's children region (cell fd / fdd ranges,
  f widened by the stage-0 pads and the minkowski children reach) and is below the global rectangle bound;
- non-braking boxes are unchanged (the new paths return inf / are not entered)."""
import copy
import json
import math
from pathlib import Path

import pytest

from vernier import planner_shapes as S
from vernier import twins_bank as tb

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"


def _atlas_plan(row_id):
    path = Path(S.__file__).resolve().parent / "data" / "frontier.jsonl"
    for line in path.read_text().splitlines():
        r = json.loads(line)
        if r["id"] == row_id:
            return copy.deepcopy(r["plan"])
    raise KeyError(row_id)


def _wedge(p, band, cells=(3, 1), n=(0.0, 7.0), df=None):
    q = copy.deepcopy(p)
    q["box"]["rect_at_fmax"] = "per_tile"
    q["box"]["f"] = list(band)
    q["box"]["fdd"] = {"rule": "braking", "n_lo": n[0], "n_hi": n[1]}
    if df:
        q["prep"]["tile"]["df_hz"] = df
    lo, hi = tb.box_bounds(q["box"])
    q["prep"]["tile"]["dfd"] = (hi[1] - lo[1]) / cells[0] * (1 + 1e-9)
    if cells[1] > 1:
        q["prep"]["tile"]["dfdd"] = (hi[2] - lo[2]) / cells[1] * (1 + 1e-9)
    else:
        q["prep"]["tile"].pop("dfdd", None)
    return q


def _drift(band=(195.0, 215.0), cells=(3, 1)):
    return _wedge(json.loads((PLANS / "b1e16.plan.json").read_text()), band, cells)


def _a3(band=(200.0, 200.4), cells=(4, 2), df=0.1):
    return _wedge(_atlas_plan("n4-cert-064"), band, cells, df=df)


def _exact(p):
    return sum(S._stage0_bank_tile(p, t).count() for t in tb.plan_tiles(p))


@pytest.mark.parametrize("mk", [_drift, _a3])
def test_fast_bound_is_upper_bound_of_cell_bound(mk):
    p = mk()
    exact = _exact(p)
    cell = S.per_tile_cell_bound(p, 0)
    fast = S.per_tile_cell_bound_fast(p, 0)
    assert exact <= cell <= fast
    lattice = S._stage0_bank_tile(p, tb.plan_tiles(p, [0])[0]).kind
    assert fast <= (1.0 + 1e-6) * cell + 2 * S._n_tiles_of(p) if lattice in (1, 2) else fast <= 1.5 * cell


@pytest.mark.parametrize("mk", [_drift, _a3])
def test_price_count_is_the_executed_count(mk, monkeypatch):
    """estimate_plan_units prices stage 0 of a per-tile braking wedge at the executed bank: the exact per-tile twin
    sum (= vn_bank_count, test_boxtile) for small tilings, else the closed-form rigorous bound (>= exact, tight)."""
    p = mk()
    exact = _exact(p)
    S._WEDGE_K0_CACHE.clear()
    monkeypatch.setattr(S, "WEDGE_PRICE_EXACT_MAX", 10 ** 9)
    assert S.estimate_plan_units(p)["per_stage"][0]["K_full"] == float(exact)
    S._WEDGE_K0_CACHE.clear()
    monkeypatch.setattr(S, "WEDGE_PRICE_EXACT_MAX", 0)
    v = S.estimate_plan_units(p)["per_stage"][0]["K_full"]
    S._WEDGE_K0_CACHE.clear()
    assert exact <= v <= 1.1 * S.per_tile_cell_bound(p, 0)
    assert v == S.per_tile_cell_bound_fast(p, 0)


def test_price_count_fallback_without_closed_form(monkeypatch):
    """an age-capped wedge (no closed form) is priced with the vectorised cell bound / exact sum (>= exact)."""
    p = _a3()
    p["box"]["fdd"]["k_hi"] = 7.0
    assert S.per_tile_cell_bound_fast(p, 0) == math.inf
    S._WEDGE_K0_CACHE.clear()
    monkeypatch.setattr(S, "WEDGE_PRICE_EXACT_MAX", 0)
    v = S.stage0_price_count(p)
    S._WEDGE_K0_CACHE.clear()
    assert v >= float(_exact(p))


def test_union_bound_covers_children_regions():
    """Children of stage k are clipped to their cell's fd / fdd region and lie within the f reach of their stage-0
    ancestors (cell f range + stage-0 pads + children reach): the twin's exact count of the stage-k lattice in that
    region, summed over the cells, is <= per_tile_union_bound <= the global rectangle bound."""
    p = _a3(band=(200.0, 200.02), cells=(2, 2), df=0.01)
    seed = (p.get("rng") or {}).get("seed", 0)
    lo, hi = tb.box_bounds(p["box"])
    t0 = tb.plan_tiles(p, [0])[0]
    bt0 = tb.BankTile(p["stages"][0], p["box"], t0, seed=seed, **tb.plan_bank_geom(p, 0))
    p0p, p0m = bt0.pad([1.0, 0, 0]), bt0.pad([-1.0, 0, 0])
    k = 1
    r = S.children_f_reach(p, k)
    assert math.isfinite(r) and r > 0
    geom = tb.plan_bank_geom(p, k)
    tot = 0
    for t in tb.plan_tiles(p):
        tm = dict(t, f=[max(lo[0], t["f"][0] - p0m - r), min(hi[0], t["f"][1] + p0p + r)])
        bt = tb.BankTile(p["stages"][k], p["box"], tm, seed=seed, **geom)
        bt.region = bt._region(tile_faces=True)
        tot += bt.count()
    u = S.per_tile_union_bound(p, k)
    S._SBC_CACHE.clear()
    t_box = S._whole_box_tile(p)
    btb = tb.BankTile(p["stages"][k], p["box"], t_box, seed=seed, **geom)
    glob, _ = S._region_box_bound(btb, btb._region(tile_faces=False))
    assert tot <= u <= glob
    assert S.stage_box_count(p, k)[0] == min(glob, float(math.ceil(u)))


def test_children_reach_bounds_enclosure():
    """children_f_reach >= sum_j |gen[0][j]| sqrt(E_c[j][j]) of every stage (children.c enum_parent column ranges)."""
    p = _a3()
    seed = (p.get("rng") or {}).get("seed", 0)
    t0 = tb.plan_tiles(p, [0])[0]
    acc = 0.0
    for k in range(1, len(p["stages"])):
        bt = tb.BankTile(p["stages"][k], p["box"], t0, seed=seed, **tb.plan_bank_geom(p, k))
        Ec, nd, _ = tb.enclosure_c(bt, p["stages"][k - 1])
        acc += sum(abs(bt.gen[0][j]) * math.sqrt(Ec[j][j]) for j in range(nd))
        assert S.children_f_reach(p, k) >= acc


@pytest.mark.parametrize("rule", ["age", "rect"])
def test_non_braking_boxes_untouched(rule):
    """age-rule per-tile and rect boxes never enter the per-tile wedge paths."""
    p = copy.deepcopy(_atlas_plan("n4-cert-064"))
    if rule == "age":
        p["box"]["rect_at_fmax"] = "per_tile"
    assert not S.is_braking_per_tile(p["box"])
    assert S.per_tile_cell_bound_fast(p, 0) == math.inf
    assert S.per_tile_union_bound(p, 1) == math.inf


@pytest.mark.parametrize("mk,cells", [(_drift, (3, 1)), (_drift, (5, 2)), (_a3, (4, 2)), (_a3, (1, 1))])
def test_band_model_is_the_worst_cell(mk, cells):
    """_tile_band_components of a per-tile braking box: the halo / read band of the widest cell (tiles.c band_hz from
    the cell's own fd / fdd ranges), not of the global braking span n_hi fd_max^2 / f_lo (10-100x wider)."""
    import numpy as np
    p = mk(cells=cells)
    tc = S._tile_band_components(p)
    grid = tb._tile_grid(p)
    T = tb.plan_tile_arrays(p, 0, grid[6], _grid=grid)
    real = float(np.max(tb._band_arrays(p, T)))
    assert real <= tc["read_bw"] <= real * (1 + 1e-6)
    dfd, dfdd = S.braking_cell_extents(p)
    assert dfd >= float(np.max(T["fd1"] - T["fd0"])) and dfdd >= float(np.max(T["fdd1"] - T["fdd0"]))
