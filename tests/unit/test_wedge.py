# SPDX-License-Identifier: GPL-3.0-or-later
"""Braking-index wedge as a user parameter. The braking rule takes an optional age cap (box.fdd k_hi / tau_s:
fdd <= k_hi f / tau^2, the wedge AND the age box); the C tiler / region and the bank twin agree on every tile, plans
without the cap decode and hash as before, and Target(braking_index="default") selects the (0, 7) wedge."""
import copy
import json
import math
from pathlib import Path

import pytest

import vernier
from vernier import lowlevel, plan as planmod, planner_shapes as S
from vernier import twins_bank as tb

from test_boxtile import PLANS, c_tiles_counts

YR = 365.25 * 86400.0


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def wedge(p, band, n, k=None, tau_cap=None):
    q = copy.deepcopy(p)
    q["box"]["rect_at_fmax"] = "per_tile"
    q["box"]["f"] = list(band)
    q["box"]["fdd"] = {"rule": "braking", "n_lo": n[0], "n_hi": n[1]}
    if k is not None:
        q["box"]["fdd"]["k_hi"] = k
    if tau_cap is not None:
        q["box"]["fdd"]["tau_s"] = tau_cap
    return q


@pytest.mark.parametrize("name,band,n,k", [("b1e14", (100.0, 112.0), (0.0, 50.0), 7.0),
                                           ("b1e16", (20.0, 30.0), (0.5, 20.0), 5.0),
                                           ("b1e16", (1480.0, 1500.0), (0.0, 100.0), 7.0),
                                           ("b3e10", (40.0, 120.0), (1.0, 10.0), 3.0),
                                           ("b1e20", (200.0, 204.0), (0.0, 1000.0), 7.0)])
def test_capped_wedge_twin_equals_c(ll, name, band, n, k):
    """capped per-tile wedge: tiles.c ranges and bank.c counts = twin on every tile; the cap is the tile's fdd face"""
    p = wedge(json.loads((PLANS / f"{name}.plan.json").read_text()), band, n, k)
    cres = c_tiles_counts(ll, p)
    tw = tb.plan_tiles(p)
    assert len(tw) == len(cres)
    tau = p["box"]["fd"]["tau_s"]
    for (ct, nc), t in zip(cres, tw):
        for key in ("f", "fd", "fdd"):
            assert list(ct[key]) == t[key], (key, ct[key], t[key])
        assert S._stage0_bank_tile(p, t).count() == nc
        fe = min(t["f"][1] + tb.plan_fpad(p), band[1])
        assert t["fdd"][1] <= k * fe / tau ** 2 * (1 + 1e-15)
    # rectangle mode: every C tile carries the capped global bounds (tiles.c box_bounds) = twin box_bounds
    r = copy.deepcopy(p)
    r["box"]["rect_at_fmax"] = True
    lo, hi = tb.box_bounds(r["box"])
    t0 = lowlevel.Plan(ll, planmod.canonical_bytes(r)).tile(0)
    assert list(t0["fdd"]) == [lo[2], hi[2]]
    assert hi[2] <= k * band[1] / tau ** 2 * (1 + 1e-15)


@pytest.mark.parametrize("name,band", [("b1e14", (100.0, 112.0)), ("b1e16", (20.0, 60.0))])
def test_cap_reduces_and_large_cap_is_identity(ll, name, band):
    base = json.loads((PLANS / f"{name}.plan.json").read_text())
    unc = [nc for _, nc in c_tiles_counts(ll, wedge(base, band, (0.0, 50.0)))]
    cap7 = [nc for _, nc in c_tiles_counts(ll, wedge(base, band, (0.0, 50.0), 7.0))]
    big = [nc for _, nc in c_tiles_counts(ll, wedge(base, band, (0.0, 50.0), 1e6))]
    assert sum(cap7) < sum(unc)
    assert big == unc
    # the age box with the same k contains the capped wedge
    box = copy.deepcopy(base)
    box["box"]["rect_at_fmax"] = "per_tile"
    box["box"]["f"] = list(band)
    box["box"]["fdd"] = {"rule": "age", "k_hi": 7.0, "tau_s": base["box"]["fd"]["tau_s"]}
    agebox = [nc for _, nc in c_tiles_counts(ll, box)]
    assert sum(cap7) <= sum(agebox)


def test_cap_tau_and_decoder(ll):
    base = json.loads((PLANS / "b1e14.plan.json").read_text())
    tau = base["box"]["fd"]["tau_s"]
    a = wedge(base, (100.0, 112.0), (0.0, 50.0), 7.0)
    b = wedge(base, (100.0, 112.0), (0.0, 50.0), 7.0 * 4.0, 2.0 * tau)     # same cap: k' / (2 tau)^2 = k / tau^2
    ta, tb_ = tb.plan_tiles(a), tb.plan_tiles(b)
    for x, y in zip(ta, tb_):
        assert x["fdd"] == pytest.approx(y["fdd"], rel=1e-14, abs=0.0)
    assert [n for _, n in c_tiles_counts(ll, a)] == [n for _, n in c_tiles_counts(ll, b)]
    bad = wedge(base, (100.0, 112.0), (0.0, 50.0), None, tau)              # tau_s without k_hi
    with pytest.raises(Exception):
        lowlevel.Plan(ll, planmod.canonical_bytes(bad))
    neg = wedge(base, (100.0, 112.0), (0.0, 50.0), -1.0)
    with pytest.raises(Exception):
        lowlevel.Plan(ll, planmod.canonical_bytes(neg))


def test_uncapped_plans_unchanged():
    """a braking plan without the cap keeps its canonical bytes (no new keys) and its twin geometry"""
    base = json.loads((PLANS / "b1e16.plan.json").read_text())
    p = wedge(base, (195.0, 205.0), (2.0, 7.0))
    assert set(p["box"]["fdd"]) == {"rule", "n_lo", "n_hi"}
    assert b'"k_hi"' not in planmod.canonical_bytes(p).split(b'"fdd"')[1].split(b"}")[0]
    assert tb.braking_cap(p["box"], 200.0) == math.inf


def test_planner_span_capped():
    base = json.loads((PLANS / "b1e16.plan.json").read_text())
    unc = wedge(base, (20.0, 1500.0), (0.0, 50.0))["box"]
    cap = wedge(base, (20.0, 1500.0), (0.0, 50.0), 7.0)["box"]
    tau = unc["fd"]["tau_s"]
    assert S.box_fdd_span(cap) == pytest.approx(7.0 * 1500.0 / tau ** 2)
    assert S.box_fdd_span(cap) < S.box_fdd_span(unc)


def test_target_default_wedge_and_cap_roundtrip():
    t = vernier.Target("23h23m27.9s", "+58d48m42s", (20.0, 1500.0), age_yr=330, braking_index="default",
                       box_mode="per_tile")
    assert t.braking_index == vernier.Target.DEFAULT_BRAKING_INDEX == (0.0, 7.0)
    box = t.to_box(1e9)
    assert box["fdd"] == {"rule": "braking", "n_lo": 0.0, "n_hi": 7.0}
    assert vernier.Target.from_box(box).braking_index == (0.0, 7.0)
    c = vernier.Target("23h23m27.9s", "+58d48m42s", (20.0, 1500.0), age_yr=330, braking_index=(0.0, 50.0),
                       braking_k_hi=7.0, box_mode="per_tile")
    cb = c.to_box(1e9)
    assert cb["fdd"] == {"rule": "braking", "n_lo": 0.0, "n_hi": 50.0, "k_hi": 7.0}
    back = vernier.Target.from_box(cb)
    assert back.braking_k_hi == pytest.approx(7.0) and back.braking_index == (0.0, 50.0)
    tau = 330 * YR
    assert c.fdd_range[1] == pytest.approx(7.0 * 1500.0 / tau ** 2)
    assert c.with_band(100.0, 200.0).braking_k_hi == 7.0
    with pytest.raises(ValueError):
        vernier.Target(0.1, 0.2, (20.0, 30.0), age_yr=330, braking_index="lvk")
    with pytest.raises(ValueError):
        vernier.Target(0.1, 0.2, (20.0, 30.0), age_yr=330, braking_k_hi=7.0)      # cap without a wedge
    with pytest.raises(ValueError):
        vernier.Target(0.1, 0.2, (20.0, 30.0), age_yr=330, braking_index=(0, 7), braking_k_hi=-1.0)
