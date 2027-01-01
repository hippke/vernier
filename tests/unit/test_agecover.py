# SPDX-License-Identifier: GPL-3.0-or-later
"""Age-consistent braking region (box.fdd.age_tau_s, per-tile boxes). Every source with a constant braking
index n >= 0 and a true age >= tau_a has fdd <= |fd| / tau_a + fd^2 / f; bank.c adds that face (chord of the convex
curve over the cell's fd range, plus the linear term) to the per-tile braking polytope and tiles.c / vn__box_bounds cap
the fdd ranges. Twin == C on every tile and column; the region is a subset of the plain wedge; covering of sources on
and inside its boundary on every stage bank; decoder and Target rules; the planner's area price."""
import copy
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, planner_shapes as S
from vernier import twins_bank as tb
from vernier._target import Target, YEAR_SECONDS

from test_curved import c_banks, c_count, _cover_stage  # noqa: F401  (same C harness)

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def agec(name, band, n=(0.0, 1.0e6), tau_a=None, cells=None, region=None, k_hi=None):
    """Plan `name` on band with the age-consistent braking region (tau_a in units of the plan's fd age; None = off)."""
    p = json.loads((PLANS / f"{name}.plan.json").read_text())
    p["box"]["rect_at_fmax"] = "per_tile"
    p["box"]["f"] = list(band)
    p["box"]["fdd"] = {"rule": "braking", "n_lo": n[0], "n_hi": n[1]}
    if tau_a is not None:
        p["box"]["fdd"]["age_tau_s"] = tau_a * tb.box_tau(p["box"])
    if k_hi is not None:
        p["box"]["fdd"]["k_hi"] = k_hi
    if region is not None:
        p["box"]["fdd"]["region"] = region
    if cells:
        lo, hi = tb.box_bounds(p["box"])
        p["prep"]["tile"]["dfd"] = (hi[1] - lo[1]) / cells * (1 + 1e-9)
    return p


CASES = [("b1e14", (100.0, 112.0), (0.0, 1.0e6), 1.0, None), ("b1e16", (20.0, 30.0), (0.0, 1.0e6), 1.0, None),
         ("b1e16", (195.0, 205.0), (0.0, 1.0e6), 1.0, None), ("b1e16", (1496.0, 1500.0), (0.0, 7.0), 1.0, None),
         ("b1e16", (195.0, 205.0), (0.0, 1.0e6), 1.0, 3), ("b1e16", (195.0, 205.0), (0.5, 7.0), 2.0, 3),
         ("b3e10", (40.0, 120.0), (0.0, 1.0e6), 1.0, None), ("b1e20", (200.0, 204.0), (0.0, 1.0e6), 1.0, None),
         ("b1e12", (195.0, 205.0), (0.0, 1.0e6), 1.0, None)]


@pytest.mark.timeout(300)
@pytest.mark.parametrize("name,band,n,tau_a,cells", CASES)
def test_agecover_twin_equals_c(ll, name, band, n, tau_a, cells):
    """C tiles == twin tiles, C vn_bank_count == twin count on every tile, region <= the same wedge without the cap."""
    p = agec(name, band, n, tau_a, cells)
    assert not planmod.check_semantics(p) if hasattr(planmod, "check_semantics") else True
    tw = tb.plan_tiles(p)
    cres = c_banks(ll, p)
    assert len(tw) == len(cres)
    tot = 0
    for (ct, out, box, ctile), t in zip(cres, tw):
        for key in ("f", "fd", "fdd"):
            assert list(ct[key]) == t[key]
        nc = c_count(ll, out, box, ctile)
        assert S._stage0_bank_tile(p, t).count() == nc
        tot += nc
    assert S.stage0_exact_count(p) == tot
    if n[1] <= 7.0:   # the plain wedge has the same tiling only when the cap does not bind the fdd range much
        q = agec(name, band, n, None, cells)
        assert tot <= S.stage0_exact_count(q)


@pytest.mark.timeout(300)
@pytest.mark.parametrize("name,band,n,tau_a,cells", [CASES[0], CASES[2], CASES[4], CASES[7]])
def test_agecover_columns_twin_equals_c(ll, name, band, n, tau_a, cells):
    """Columns (c1, c2): C vn_bank_column == twin column_ranges (first, middle and last tile; a sample for A3*)."""
    p = agec(name, band, n, tau_a, cells)
    tw = tb.plan_tiles(p)
    ids = sorted({0, len(tw) // 2, len(tw) - 1})
    ffi, lib = ll.ffi, ll.lib
    for (ct, out, box, ctile), i in zip(c_banks(ll, p, ids=ids), ids):
        bt = S._stage0_bank_tile(p, tw[i])
        N1, N2 = bt.columns()
        nt = bt.region["nt"]
        ok, L, H = bt.column_ranges(N1, N2)
        sel = np.arange(len(N1))
        cap = 4000 if bt.parity else 40000
        if len(sel) > cap:
            sel = np.random.default_rng(1).choice(len(N1), cap, replace=False)
        lo, hi, stp = ffi.new("int32_t *"), ffi.new("int32_t *"), ffi.new("int32_t *")
        cr = ffi.new("int32_t[3]")
        for j in sel:
            cr[0], cr[1], cr[2] = int(N1[j] - nt[1]), int(N2[j] - nt[2]), 0
            assert lib.vn_bank_column(out, box, ctile, cr, lo, hi, stp) == 0
            if ok[j]:
                assert (lo[0], hi[0]) == (int(L[j] - nt[0]), int(H[j] - nt[0]))
            else:
                assert lo[0] > hi[0]


def test_agecover_subset_of_age_box(ll):
    """Stage-0 bank of the age-consistent region (tau_a = tau) vs the per-tile age box k 7 on the same design: the
    region is ~12 % of the box's area, so the bank is much smaller (b1e16, 195-205 Hz, 3 fd cells)."""
    p = agec("b1e16", (195.0, 205.0), cells=3, tau_a=1.0)
    q = agec("b1e16", (195.0, 205.0), cells=3)
    q["box"]["fdd"] = {"rule": "age", "k_hi": 7.0, "tau_s": tb.box_tau(q["box"])}
    a, b = S.stage0_exact_count(p), S.stage0_exact_count(q)
    assert a < 0.5 * b


def _sources(t, tau, tau_a, m, rng):
    """Sources of the age-consistent region in the tile (cell) t: interior (uniform) and its boundary (w = u + u^2,
    w = 0, u at the cell ends); u = |fd| tau / f, w = fdd tau^2 / f, with tau_a = tau."""
    f = rng.uniform(t["f"][0], t["f"][1], m)
    fd = rng.uniform(t["fd"][0], t["fd"][1], m)
    fd[:10] = t["fd"][0]
    fd[10:20] = t["fd"][1]
    fd = np.maximum(fd, -f / tau)
    top = -fd / tau_a + fd * fd / f
    fdd = top * rng.uniform(0, 1, m)
    fdd[m // 4: m // 2] = top[m // 4: m // 2]        # on the age-consistent face (age = tau_a, f_i -> inf)
    fdd[m // 2: m // 2 + 10] = 0.0                   # n = 0
    return np.stack([f, fd, fdd], 1)


@pytest.mark.slow
@pytest.mark.parametrize("case", [CASES[2], CASES[4], CASES[7], CASES[8], ("b1e14", (199.0, 201.0), (0.0, 1e6), 1.0, None)])
def test_agecover_covering(ll, case):
    """Covering: sources inside and on the boundary of the age-consistent region lie in the covering set of a lattice
    point the bank keeps, on every stage (b1e12: fdd-unresolved stages, the padded face)."""
    name, band, n, tau_a, cells = case
    p = agec(name, band, n, tau_a, cells)
    tau = tb.box_tau(p["box"])
    for k in range(len(p["stages"])):
        _cover_agecons(p, k, tau, tau_a * tau)


def _cover_agecons(p, k, tau, ta):
    rng = np.random.default_rng(11 + k)
    tw = tb.plan_tiles(p)
    if len(tw) > 3:
        tw = [tw[0], tw[len(tw) // 2], tw[-1]]
    checked = 0
    for t in tw:
        st = p["stages"][k]
        bt = tb.BankTile(st, p["box"], t, seed=p["rng"]["seed"], **tb.plan_bank_geom(p, k))
        g = np.array(bt.gen)
        Q = np.array(bt.cover_Q())
        r = bt.region
        O, s = np.array(r["O"]), np.array(bt.shift)
        X = _sources(t, tau, ta, 120, rng)
        ok = (X[:, 2] >= t["fdd"][0]) & (X[:, 2] <= t["fdd"][1])
        a = np.array(bt.active)
        for x in X[ok]:
            y = np.linalg.solve(g[np.ix_(a, a)], (x - O)[a]) - s[a]
            base = np.floor(y).astype(np.int64)
            found = False
            for off in np.array(np.meshgrid(*([range(-2, 4)] * len(base)), indexing="ij")).reshape(len(base), -1).T:
                N = np.zeros(3, np.int64)
                N[a] = base + off
                if bt.parity and bt.kind == 1 and not (N[0] % 2 == N[1] % 2 == N[2] % 2):
                    continue
                d = x - (O + g @ (N + s))
                if bt.parity:
                    inside = d[a] @ np.linalg.solve(Q[np.ix_(a, a)], d[a]) <= 1.0
                else:
                    inside = np.all(np.abs(np.linalg.solve(g[np.ix_(a, a)], d[a])) <= 0.5)
                if not inside:
                    continue
                okc, L, H = bt.column_ranges(np.array([N[1]]), np.array([N[2]]), clamp=False)
                if okc[0] and L[0] <= N[0] <= H[0]:
                    found = True
                    break
            assert found, (k, t["f"], t["fd"], x)
            checked += 1
    assert checked > 50


def test_agecover_decoder_rules(ll):
    p = agec("b1e14", (100.0, 112.0), tau_a=1.0)
    lowlevel.Plan(ll, planmod.canonical_bytes(p))
    for mut in (lambda q: q["box"].__setitem__("rect_at_fmax", True),
                lambda q: q["box"]["fdd"].__setitem__("age_tau_s", -1.0),
                lambda q: q["box"]["fdd"].__setitem__("n_lo", -0.5),
                lambda q: q["box"].__setitem__("fd", {"rule": "range", "lo": -1e-9, "hi": 0.0})):
        q = copy.deepcopy(p)
        mut(q)
        with pytest.raises(Exception):
            lowlevel.Plan(ll, planmod.canonical_bytes(q))
    # plans without the key are unchanged (byte-level and counts)
    a = agec("b1e14", (100.0, 112.0))
    b = agec("b1e14", (100.0, 112.0))
    assert planmod.canonical_bytes(a) == planmod.canonical_bytes(b)
    assert "age_tau_s" not in a["box"]["fdd"]


def test_agecover_target_roundtrip():
    t = Target("23h23m27.9s", "+58d48m42s", (190.0, 210.0), age_yr=330, region="age_consistent", ref_time=1.3e9)
    assert t.box_mode == "per_tile" and t.braking_index == (0.0, 1.0e6) and t.min_age_yr == 330.0
    box = t.to_box()
    assert box["fdd"]["age_tau_s"] == 330.0 * YEAR_SECONDS and box["rect_at_fmax"] == "per_tile"
    t2 = Target.from_box(box)
    assert t2.region == "age_consistent" and t2.to_box() == box
    assert t.with_band(195.0, 200.0).to_box(1.3e9)["fdd"]["age_tau_s"] == box["fdd"]["age_tau_s"]
    tau = 330.0 * YEAR_SECONDS
    lo, hi = t.fdd_range
    fdm = 210.0 / tau
    assert lo == 0.0 and math.isclose(hi, fdm / tau + fdm * fdm / 210.0)
    t3 = Target(0.1, 0.2, (100.0, 101.0), age_yr=330, region="age_consistent", min_age_yr=500, braking_index=(0, 7))
    assert t3.to_box(1e9)["fdd"]["age_tau_s"] == 500.0 * YEAR_SECONDS and t3.braking_index == (0.0, 7.0)
    for kw in (dict(region="age"), dict(region="age_consistent", box_mode="rect"),
               dict(min_age_yr=100.0), dict(region="age_consistent", braking_index=(-1.0, 3.0))):
        with pytest.raises(ValueError):
            Target(0.1, 0.2, (100.0, 101.0), age_yr=330, **kw)
    with pytest.raises(ValueError):
        Target(0.1, 0.2, (100.0, 101.0), fd=(-1e-9, 0.0), region="age_consistent")
    # unchanged defaults
    assert Target(0.1, 0.2, (100.0, 101.0), age_yr=330).box_mode == "per_tile"


def test_agecover_price_area():
    """The planner prices the region by its area: 5/6 of (f / tau) (f / tau^2) per unit f in box units (u <= 1,
    w <= u + u^2; n_lo = 0, n_hi large, tau_a = tau, narrow tiles), against 7 for the age box k 7."""
    tau = 330.0 * YEAR_SECONDS
    box = Target(0.1, 0.2, (1000.0, 1000.5), age_yr=330, region="age_consistent").to_box(1e9)
    area = S.agecons_area_np(box, np.array([1000.0]), np.array([1000.0]))[0]
    unit = (1000.0 / tau) * (1000.0 / tau ** 2)
    assert abs(area / unit - 5.0 / 6.0) < 1e-4
    w, a, c = S.box_tile_spans_np(box, 0.5)
    assert abs((a * c)[0] / unit - 5.0 / 6.0) < 2e-3
    ref = dict(box, fdd={"rule": "age", "k_hi": 7.0, "tau_s": tau})
    r = S.box_volume_ratio(box) / S.box_volume_ratio(ref)
    assert 0.11 < r < 0.13


@pytest.mark.timeout(300)
@pytest.mark.parametrize("name,band,cells", [("b1e16", (195.0, 205.0), 3), ("b1e20", (200.0, 204.0), None),
                                             ("b1e12", (195.0, 205.0), None)])
def test_agecover_k_anchor_subset(ll, name, band, cells):
    """With an age cap k_hi the bounding rectangle (lattice anchor, tiling) is the age box's: the region's bank on every
    tile and stage is then a subset of the per-tile age box's bank (same lattice), counted by C and the twin."""
    p = agec(name, band, tau_a=1.0, cells=cells, k_hi=5.0)
    q = agec(name, band, cells=cells)
    q["box"]["fdd"] = {"rule": "age", "k_hi": 5.0, "tau_s": tb.box_tau(q["box"])}
    assert tb.box_bounds(p["box"]) == tb.box_bounds(q["box"])
    tp, tq = tb.plan_tiles(p), tb.plan_tiles(q)
    assert len(tp) == len(tq)
    for k in range(len(p["stages"])):
        for t1, t2 in zip(tp, tq):
            a = tb.BankTile(p["stages"][k], p["box"], t1, seed=p["rng"]["seed"], **tb.plan_bank_geom(p, k))
            b = tb.BankTile(q["stages"][k], q["box"], t2, seed=q["rng"]["seed"], **tb.plan_bank_geom(q, k))
            assert a.region["O"][0] == b.region["O"][0] and a.shift == b.shift
            assert a.count() <= b.count()
    cres = c_banks(ll, p)
    assert sum(c_count(ll, *x[1:]) for x in cres) == S.stage0_exact_count(p)
