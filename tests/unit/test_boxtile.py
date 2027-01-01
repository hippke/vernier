# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-tile box (box.rect_at_fmax = "per_tile"). Each f tile carries the age box at its own f_hi plus the
plan's largest covering f pad (tiles.c per_tile_ranges); the bank twin mirrors the C tiler and region exactly, the
per-tile bank is a subset of the rectangle bank on the same global lattice, and rect_at_fmax true / false plans are
unchanged (their tiles carry the global ranges)."""
import copy
import json
from pathlib import Path

import pytest

from vernier import lowlevel, plan as planmod, planner_shapes as S
from vernier import twins_bank as tb

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def per_tile(p):
    q = copy.deepcopy(p)
    q["box"]["rect_at_fmax"] = "per_tile"
    return q


def c_tiles_counts(ll, p, k=0, ids=None):
    """[(tile dict from vn_plan_tile, vn_bank_count of stage k on it)] over the plan's tiles (or ids)."""
    ffi, lib = ll.ffi, ll.lib
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    st = ffi.new("vn_stage_spec *", cp.stage(k))
    box = ffi.new("vn_box *", cp.box())
    Sk = p["stages"][k]
    purpose = 2 if Sk["bank"]["kind"] == "children" else 1
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(p["rng"]["seed"], k, 0xFFFFFFFF, purpose,
                                                            Sk["bank"].get("rng_stream", 0)))
    out = ffi.new("vn_bank_tile *")
    n = ffi.new("int64_t *")
    res = []
    for i in (range(cp.n_tiles()) if ids is None else ids):
        t = cp.tile(i)
        ct = ffi.new("vn_tile_geom *")
        for key in ("f", "fd", "fdd"):
            setattr(ct, key, t[key])
        for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
            setattr(ct, key, t[key])
        assert lib.vn_bank_realise(st, box, ct, rng, out) == 0
        assert lib.vn_bank_count(out, box, ct, n) == 0
        res.append((t, int(n[0])))
    return res


@pytest.mark.parametrize("name", ["b1e10", "b1e12", "b1e14", "b3e10"])
def test_per_tile_twin_equals_c(ll, name):
    p = per_tile(json.loads((PLANS / f"{name}.plan.json").read_text()))
    cres = c_tiles_counts(ll, p)
    tw = tb.plan_tiles(p)
    assert len(tw) == len(cres)
    delta = tb.plan_fpad(p)
    assert delta > 0.0
    for (ct, nc), t in zip(cres, tw):
        for key in ("f", "fd", "fdd"):
            assert list(ct[key]) == t[key], (key, ct[key], t[key])
        for key in ("f_c", "fd_c", "fdd_c"):
            assert ct[key] == t[key]
        bt = S._stage0_bank_tile(p, t)
        assert bt.count() == nc
        assert nc > 0          # every tile keeps templates (an unresolved fd / fdd row sits at the tile's centre)
    # the top tile is the rectangle's tile; lower tiles are strictly smaller
    r = json.loads((PLANS / f"{name}.plan.json").read_text())
    rres = c_tiles_counts(ll, r, ids=[0, len(cres) - 1])
    assert rres[1][1] == cres[-1][1]
    assert cres[0][1] < rres[0][1]
    assert list(rres[1][0]["fd"]) == list(cres[-1][0]["fd"])
    assert cres[0][0]["band_hz"] < rres[0][0]["band_hz"]


@pytest.mark.parametrize("name", ["b1e12", "b1e20"])
def test_rect_plans_unchanged(ll, name):
    """rect_at_fmax true: every tile carries the global rectangle (bit-identical geometry to before per-tile boxes)."""
    p = json.loads((PLANS / f"{name}.plan.json").read_text())
    lo, hi = tb.box_bounds(p["box"])
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    for i in (0, cp.n_tiles() // 2, cp.n_tiles() - 1):
        t = cp.tile(i)
        assert list(t["fd"]) == [lo[1], hi[1]] and list(t["fdd"]) == [lo[2], hi[2]]


@pytest.mark.parametrize("name,band,cells,braking_n", [("b1e14", (100.0, 112.0), (3, 1), None),
                                                       ("b1e16", (20.0, 30.0), (4, 2), None),
                                                       ("b1e16", (195.0, 205.0), (3, 1), (2.0, 7.0)),
                                                       ("b1e20", (200.0, 202.0), (2, 1), (2.0, 7.0))])
def test_per_tile_cells_twin_equals_c(ll, name, band, cells, braking_n):
    """fd / fdd tiling of per-tile boxes: each f tile's own ranges are cut into the plan's n_fd x n_fdd cells (tiles.c),
    twin == C on every cell; the cells cover the per-tile range (first lo / last hi = the f tile's box)."""
    p = per_tile(json.loads((PLANS / f"{name}.plan.json").read_text()))
    p["box"]["f"] = list(band)
    if braking_n:
        p["box"]["fdd"] = {"rule": "braking", "n_lo": braking_n[0], "n_hi": braking_n[1]}
    lo, hi = tb.box_bounds(p["box"])
    p["prep"]["tile"]["dfd"] = (hi[1] - lo[1]) / cells[0] * (1 + 1e-9)
    if cells[1] > 1:
        p["prep"]["tile"]["dfdd"] = (hi[2] - lo[2]) / cells[1] * (1 + 1e-9)
    cres = c_tiles_counts(ll, p)
    tw = tb.plan_tiles(p)
    assert len(tw) == len(cres)
    for (ct, nc), t in zip(cres, tw):
        for key in ("f", "fd", "fdd"):
            assert list(ct[key]) == t[key], (key, ct[key], t[key])
        for key in ("f_c", "fd_c", "fdd_c"):
            assert ct[key] == t[key]
        assert S._stage0_bank_tile(p, t).count() == nc
    # first f tile: its fd cells tile [-f_eff / tau, 0]
    first = [t for t in tw if t["f"][0] == band[0]]
    assert min(t["fd"][0] for t in first) < 0 and max(t["fd"][1] for t in first) == 0.0
    assert min(t["fd"][0] for t in first) >= lo[1]


def test_per_tile_decoder_rules(ll):
    p = per_tile(json.loads((PLANS / "b1e12.plan.json").read_text()))
    lowlevel.Plan(ll, planmod.canonical_bytes(p))
    q = copy.deepcopy(p)
    q["box"]["rect_at_fmax"] = "per_frequency"
    with pytest.raises(Exception):
        lowlevel.Plan(ll, planmod.canonical_bytes(q))


def braking(p, band, n=(2.0, 7.0)):
    q = per_tile(p)
    q["box"]["f"] = list(band)
    q["box"]["fdd"] = {"rule": "braking", "n_lo": n[0], "n_hi": n[1]}
    return q


@pytest.mark.parametrize("name,band", [("b1e14", (100.0, 112.0)), ("b1e16", (20.0, 30.0)), ("b1e16", (1480.0, 1500.0)),
                                       ("b3e10", (40.0, 120.0)), ("b1e20", (200.0, 204.0))])
def test_per_tile_braking_twin_equals_c(ll, name, band):
    """Per-tile braking bounding box (tiles.c) + chord / tangent polytope (bank.c) = twin, every tile."""
    p = braking(json.loads((PLANS / f"{name}.plan.json").read_text()), band)
    cres = c_tiles_counts(ll, p)
    tw = tb.plan_tiles(p)
    assert len(tw) == len(cres)
    for (ct, nc), t in zip(cres, tw):
        for key in ("f", "fd", "fdd"):
            assert list(ct[key]) == t[key], (key, ct[key], t[key])
        assert S._stage0_bank_tile(p, t).count() == nc
        assert nc > 0


def test_braking_rect_vs_per_tile_wide_band(ll):
    """Wide band (20-475 Hz, n in [2, 7]): the rectangle's fdd bound n_hi (f_hi/tau)^2 / f_lo is ~24x the top tile's."""
    base = json.loads((PLANS / "b1e14.plan.json").read_text())
    p = braking(base, (20.0, 475.0))
    rect = copy.deepcopy(p)
    rect["box"]["rect_at_fmax"] = True
    cp_r = lowlevel.Plan(ll, planmod.canonical_bytes(rect))
    cp_t = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    top_r, top_t = cp_r.tile(cp_r.n_tiles() - 1), cp_t.tile(cp_t.n_tiles() - 1)
    assert top_r["fdd"][1] / top_t["fdd"][1] > 20.0


def test_planner_per_tile_factors():
    """Staircase factors: per-tile 20-1500 Hz age box at 2 Hz tiles = 0.3385 of the rectangle (per-f integral 0.3378);
    the vectorised spans equal the scalar ones; box_volume_ratio carries the factor; rect boxes are unchanged."""
    import numpy as np
    b = dict(copy.deepcopy(S.REF_BOX), rect_at_fmax=True)
    assert S.box_volume_ratio(b, b) == 1.0 and S.box_area_factor(b) == 1.0
    pf = dict(b, rect_at_fmax=False)
    assert abs(S.box_area_factor(pf) - (1500.0 ** 3 - 20.0 ** 3) / (3 * 1500.0 ** 2 * 1480.0)) < 1e-12
    pt = dict(b, rect_at_fmax="per_tile")
    f = S.box_area_factor(pt, 2.0)
    assert S.box_area_factor(pf) < f < S.box_area_factor(pf) * 1.01
    assert S.box_volume_ratio(pt, b) == f and S.is_reference_box(pt)
    for box in (pt, dict(pt, f=[20.0, 475.0], fdd={"rule": "braking", "n_lo": 2.0, "n_hi": 7.0})):
        w, a, c = S.box_tile_spans_np(box, 2.0)
        sc = S.box_tile_spans(box, 2.0)
        assert np.allclose(w, [x[0] for x in sc], rtol=1e-14) and np.allclose(a, [x[1] for x in sc], rtol=1e-14)
        assert np.allclose(c, [x[2] for x in sc], rtol=1e-12)


def test_fit_tile_to_ram_keeps_per_tile_box():
    p = per_tile(json.loads((PLANS / "b1e16.plan.json").read_text()))
    q = copy.deepcopy(p)
    S.fit_tile_to_ram(q, 2 << 30)
    assert q["box"]["rect_at_fmax"] == "per_tile"
    r = copy.deepcopy(p); r["box"]["rect_at_fmax"] = True
    S.fit_tile_to_ram(r, 2 << 30)
    assert q["prep"] == r["prep"]


@pytest.mark.parametrize("name,band,cells,braking_n", [("b1e14", (100.0, 130.0), (3, 1), None),
                                                       ("b1e16", (20.0, 40.0), (4, 2), None),
                                                       ("b1e16", (195.0, 215.0), (3, 1), (2.0, 7.0)),
                                                       ("b1e20", (200.0, 204.0), (2, 1), None)])
def test_per_tile_cell_bound(name, band, cells, braking_n):
    """The vectorised per-cell bound (large per-tile tilings) is >= the exact per-cell sum and within a few per cent;
    its cells equal the twin tiler's."""
    import numpy as np
    p = per_tile(json.loads((PLANS / f"{name}.plan.json").read_text()))
    p["box"]["f"] = list(band)
    if braking_n:
        p["box"]["fdd"] = {"rule": "braking", "n_lo": braking_n[0], "n_hi": braking_n[1]}
    lo, hi = tb.box_bounds(p["box"])
    p["prep"]["tile"]["dfd"] = (hi[1] - lo[1]) / cells[0] * (1 + 1e-9)
    if cells[1] > 1:
        p["prep"]["tile"]["dfdd"] = (hi[2] - lo[2]) / cells[1] * (1 + 1e-9)
    tw = tb.plan_tiles(p)
    fl, fh, dl, dh, ddl, ddh, g = S._per_tile_cell_arrays(p)
    assert len(fl) == len(tw)
    for i, t in enumerate(tw):
        assert np.allclose([fl[i], fh[i], dl[i], dh[i], ddl[i], ddh[i]], t["f"] + t["fd"] + t["fdd"], rtol=1e-12, atol=0)
    exact = sum(S._stage0_bank_tile(p, t).count() for t in tw)
    bound = S.per_tile_cell_bound(p, 0)
    assert bound >= exact
    assert bound <= (2.6 if braking_n else 1.25) * exact + 1000   # braking: the bound ignores the polytope faces


def per_f(p):
    q = copy.deepcopy(p)
    q["box"]["rect_at_fmax"] = False
    return q


@pytest.mark.parametrize("name", ["b1e10", "b1e12", "b3e10"])
def test_per_f_box_unresolved_row_inside_every_tile(ll, name):
    """Per-f box (rect_at_fmax false): a dimension the stage-0 bank does not resolve keeps its one row at the centre of
    the tile's per-f range (bank.c vn__region_make; it was the global box centre, outside low-f tiles). C == twin on
    every tile and no tile is empty."""
    p = per_f(json.loads((PLANS / f"{name}.plan.json").read_text()))
    cres = c_tiles_counts(ll, p)
    tw = tb.plan_tiles(p)
    assert len(tw) == len(cres)
    for (ct, nc), t in zip(cres, tw):
        assert S._stage0_bank_tile(p, t).count() == nc
        assert nc > 0, (name, ct["f"])


def test_braking_box_with_the_age_span_is_not_the_reference_box():
    """n in [2, 7] (n_hi - n_lo = k_hi = 5) had the age box's fdd span before the per-tile braking box fix; is_reference_box compares the
    rules too, so the planner never hands back the reference age-box plan for a braking target."""
    b = copy.deepcopy(S.REF_BOX)
    assert S.is_reference_box(b, S.REF_DATA_LAYOUT)
    b["fdd"] = {"rule": "braking", "n_lo": 2.0, "n_hi": 7.0}
    assert not S.is_reference_box(b, S.REF_DATA_LAYOUT)
    r = copy.deepcopy(S.REF_BOX)
    r["fd"] = {"rule": "range", "lo": -S.REF_F_HI / S.REF_TAU_S, "hi": 0.0}
    assert not S.is_reference_box(r, S.REF_DATA_LAYOUT)


def _braking_pt(name, band, n=(2.0, 7.0), cells=None):
    p = json.loads((PLANS / f"{name}.plan.json").read_text())
    p["box"]["rect_at_fmax"] = "per_tile"
    p["box"]["f"] = list(band)
    p["box"]["fdd"] = {"rule": "braking", "n_lo": n[0], "n_hi": n[1]}
    if cells:
        lo, hi = tb.box_bounds(p["box"])
        p["prep"]["tile"]["dfd"] = (hi[1] - lo[1]) / cells * (1 + 1e-9)
    return p


@pytest.mark.timeout(300)
@pytest.mark.parametrize("name,band,cells", [("b1e12", (195.0, 205.0), None), ("b1e16", (195.0, 205.0), 3)])
def test_braking_polytope_covers_sources_on_unresolved_stages(ll, name, band, cells):
    """Per-tile braking box fix (found with the curved region): sources drawn from the braking region n fd^2 / f (incl. n = n_lo, n_hi and fd at the
    cell ends) each lie in the covering set of a lattice point the bank keeps, on every stage. b1e12's stage 0 does not
    resolve fdd: its row stands for the tile's fdd range, so the braking faces are padded by the half range (before the
    fix sources at small |fd| were cut). Membership through the twin region (== C, test_boxtile parity tests)."""
    import numpy as np
    n = (2.0, 7.0)
    p = _braking_pt(name, band, n, cells)
    unresolved = 0
    for k in range(len(p["stages"])):
        rng = np.random.default_rng(7 + k)
        tw = tb.plan_tiles(p)
        tau = tb.box_tau(p["box"])
        if len(tw) > 3:
            tw = [tw[0], tw[len(tw) // 2], tw[-1]]
        checked = 0
        for t in tw:
            bt = tb.BankTile(p["stages"][k], p["box"], t, seed=p["rng"]["seed"], **tb.plan_bank_geom(p, k))
            unresolved += int(not bt.active[2])
            g = np.array(bt.gen)
            Q = np.array(bt.cover_Q())
            O, s = np.array(bt.region["O"]), np.array(bt.shift)
            m = 120
            f = rng.uniform(t["f"][0], t["f"][1], m)
            fd_lo = max(t["fd"][0], -f.max() / tau)
            u = rng.uniform(0, 1, m)
            u[: m // 5] = 0.0
            u[m // 5: 2 * m // 5] = 1.0
            fd = fd_lo + (t["fd"][1] - fd_lo) * rng.uniform(0, 1, m) ** 0.5
            fd[:10] = fd_lo
            fd[10:20] = t["fd"][1] - (t["fd"][1] - fd_lo) * 1e-3
            fdd = (n[0] + (n[1] - n[0]) * u) * fd * fd / f
            ok = (fd >= -f / tau) & (fdd >= t["fdd"][0]) & (fdd <= t["fdd"][1])
            act = np.array(bt.active)
            for x in np.stack([f, fd, fdd], 1)[ok]:
                y = np.linalg.solve(g[np.ix_(act, act)], (x - O)[act]) - s[act]
                base = np.floor(y).astype(np.int64)
                found = False
                for off in np.array(np.meshgrid(*([range(-2, 4)] * len(base)), indexing="ij")).reshape(len(base), -1).T:
                    N = np.zeros(3, np.int64)
                    N[act] = base + off
                    if bt.parity and bt.kind == 1 and not (N[0] % 2 == N[1] % 2 == N[2] % 2):
                        continue
                    d = x - (O + g @ (N + s))
                    if bt.parity:
                        inside = d[act] @ np.linalg.solve(Q[np.ix_(act, act)], d[act]) <= 1.0
                    else:
                        inside = np.all(np.abs(np.linalg.solve(g[np.ix_(act, act)], d[act])) <= 0.5)
                    if not inside:
                        continue
                    okc, L, H = bt.column_ranges(np.array([N[1]]), np.array([N[2]]), clamp=False)
                    if okc[0] and L[0] <= N[0] <= H[0]:
                        found = True
                        break
                assert found, (k, t["f"], x)
                checked += 1
        assert checked > 100
    if name == "b1e12":
        assert unresolved > 0      # the case the fix is about
    # the C bank applies the same faces: stage-0 vn_bank_count == twin count (first / middle / last tile)
    tw = tb.plan_tiles(p)
    ids = sorted({0, len(tw) // 2, len(tw) - 1})
    for (t, nc), i in zip(c_tiles_counts(ll, p, 0, ids), ids):
        assert S._stage0_bank_tile(p, tw[i]).count() == nc


def _atlas_plan(row_id):
    from vernier import _atlas
    for r in _atlas.load_rows() if hasattr(_atlas, "load_rows") else []:
        if r["id"].endswith(row_id):
            return copy.deepcopy(r["plan"])
    path = Path(planmod.__file__).resolve().parent / "data" / "frontier.jsonl"
    for line in path.read_text().splitlines():
        r = json.loads(line)
        if r["id"].endswith(row_id):
            return r["plan"]
    raise KeyError(row_id)


def test_sc_a_auto_columns_have_taps():
    """No auto-R SC-A column has R = 0 any more (rect and per-tile; the g1e14 design of the failing pairs),
    and the planner prices the centre column with its neighbours' R."""
    from vernier import twins_spectra as ts
    p = _atlas_plan("-n2-e1400-clean2")      # the b_incl 1e14 pick (id suffix)
    sp = next(s for s in p["spectra"] if s["kind"] == "sc_a")
    assert int(sp.get("sc_R", 0)) == 0 and sp["cols"]["fd"] % 2 == 1
    T = float(sp["T_seg"])
    for mode in (True, "per_tile"):
        q = copy.deepcopy(p)
        q["box"]["rect_at_fmax"] = mode
        fd_lo = -9.8e-9 if mode == "per_tile" else -1.44e-7
        ctx = {"plan": q, "dt": 1.0 / 2.7, "n_det": 2,
               "tile": {"f": [100.0, 102.0], "fd": [fd_lo, 0.0], "fdd": [0.0, 0.0], "fd_c": 0.5 * fd_lo, "fdd_c": 0.0}}
        Rs = ts.ScATwin(sp, ctx)._column_Rs(ts.ScATwin(sp, ctx)._geom())
        assert len(Rs) == 3 and min(Rs) >= 1 and Rs[1] == Rs[0] == Rs[2], Rs
    u_rect = S.estimate_plan_units(p)
    assert u_rect is not None
