# SPDX-License-Identifier: GPL-3.0-or-later
"""Exact curved braking region (box.fdd.region = "curved", per-tile boxes). Every bank keeps the lattice points
whose axis covering box meets n_lo fd^2 / f <= fdd <= n_hi fd^2 / f (bank.c vn__curved_fbounds, one f interval per
lattice column, on top of the per-tile braking polytope). Twin == C on every tile and on every column; the curved bank is a
subset of the polytope bank; covering: every point of the braking region is within the covering box of a kept point."""
import copy
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, planner_shapes as S
from vernier import twins_bank as tb

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def braking(name, band, n=(2.0, 7.0), region="curved", cells=None):
    p = json.loads((PLANS / f"{name}.plan.json").read_text())
    p["box"]["rect_at_fmax"] = "per_tile"
    p["box"]["f"] = list(band)
    p["box"]["fdd"] = {"rule": "braking", "n_lo": n[0], "n_hi": n[1]}
    if region is not None:
        p["box"]["fdd"]["region"] = region
    if cells:
        lo, hi = tb.box_bounds(p["box"])
        p["prep"]["tile"]["dfd"] = (hi[1] - lo[1]) / cells * (1 + 1e-9)
    return p


def c_banks(ll, p, k=0, ids=None):
    """[(tile, C bank, box, ctile)] of stage k over the plan's tiles (vn_bank_realise as the executor builds it)."""
    ffi, lib = ll.ffi, ll.lib
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    st = ffi.new("vn_stage_spec *", cp.stage(k))
    box = ffi.new("vn_box *", cp.box())
    Sk = p["stages"][k]
    purpose = 2 if Sk["bank"]["kind"] == "children" else 1
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(p["rng"]["seed"], k, 0xFFFFFFFF, purpose,
                                                            Sk["bank"].get("rng_stream", 0)))
    res = []
    for i in (range(cp.n_tiles()) if ids is None else ids):
        t = cp.tile(i)
        ct = ffi.new("vn_tile_geom *")
        for key in ("f", "fd", "fdd"):
            setattr(ct, key, t[key])
        for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
            setattr(ct, key, t[key])
        out = ffi.new("vn_bank_tile *")
        assert lib.vn_bank_realise(st, box, ct, rng, out) == 0
        res.append((t, out, box, ct))
    return res


def c_count(ll, out, box, ct):
    n = ll.ffi.new("int64_t *")
    assert ll.lib.vn_bank_count(out, box, ct, n) == 0
    return int(n[0])


CASES = [("b1e14", (100.0, 112.0), (2.0, 7.0), None), ("b1e16", (20.0, 30.0), (2.0, 7.0), None),
         ("b1e16", (195.0, 205.0), (2.0, 7.0), None), ("b1e16", (1496.0, 1500.0), (0.0, 5.0), None),
         ("b1e16", (195.0, 205.0), (2.0, 7.0), 3), ("b3e10", (40.0, 120.0), (2.0, 7.0), None),
         ("b1e20", (200.0, 204.0), (2.0, 7.0), None), ("b1e20", (200.0, 202.0), (3.0, 3.0), 2)]


@pytest.mark.timeout(300)
@pytest.mark.parametrize("name,band,n,cells", CASES)
def test_curved_twin_equals_c(ll, name, band, n, cells):
    """C vn_bank_count == twin count on every tile (cell); curved <= polytope; the stage-0 bank shrinks."""
    p = braking(name, band, n, cells=cells)
    q = braking(name, band, n, region=None, cells=cells)
    tw = tb.plan_tiles(p)
    cres = c_banks(ll, p)
    qres = c_banks(ll, q)
    assert len(tw) == len(cres) == len(qres)
    tot_c = tot_q = 0
    for (ct, out, box, ctile), (_, qout, qbox, qctile), t in zip(cres, qres, tw):
        for key in ("f", "fd", "fdd"):
            assert list(ct[key]) == t[key]
        nc = c_count(ll, out, box, ctile)
        nq = c_count(ll, qout, qbox, qctile)
        assert S._stage0_bank_tile(p, t).count() == nc
        assert nc <= nq
        tot_c += nc
        tot_q += nq
    assert tot_c <= tot_q
    if name in ("b1e16", "b1e20") and band[0] >= 195.0:   # fdd-resolved stage-0 banks: strictly fewer
        assert tot_c < tot_q


@pytest.mark.timeout(300)
@pytest.mark.parametrize("name,band,n,cells", CASES[:3] + CASES[6:7])
def test_curved_columns_twin_equals_c(ll, name, band, n, cells):
    """Columns (c1, c2) (all, or a random 40000 / 4000 for A3*): C vn_bank_column == twin column_ranges (first, middle and last tile)."""
    p = braking(name, band, n, cells=cells)
    tw = tb.plan_tiles(p)
    ids = sorted({0, len(tw) // 2, len(tw) - 1})
    ffi, lib = ll.ffi, ll.lib
    for (ct, out, box, ctile), i in zip(c_banks(ll, p, ids=ids), ids):
        bt = S._stage0_bank_tile(p, tw[i])
        N1, N2 = bt.columns()
        nt = bt.region["nt"]
        ok, L, H = bt.column_ranges(N1, N2)
        sel = np.arange(len(N1))
        cap = 4000 if bt.parity else 40000       # A3*: vn_bank_column rebuilds the metric per call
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


def _wbox(bt):
    E = [[1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0]]
    M = [[-1.0, 0, 0], [0, -1.0, 0], [0, 0, -1.0]]
    return [max(bt.pad(E[d]), bt.pad(M[d])) for d in range(3)]


COVER_CASES = [(c, reg) for c in (CASES[2], CASES[4], CASES[6], ("b1e12", (195.0, 205.0), (2.0, 7.0), None),
                                  ("b1e14", (199.0, 201.0), (2.0, 7.0), None))
               for reg in ("curved", None)]


@pytest.mark.slow
@pytest.mark.parametrize("case,region", COVER_CASES)
def test_curved_covering(ll, case, region):
    """Covering: sources drawn from the braking region (incl. its edges n = n_lo, n_hi, fd at the cell ends) each lie in
    the covering set of a lattice point the curved bank keeps (A3*: covering ellipsoid; rect grids: the cell). The
    nearest lattice points are found in index space and tested with the C region (vn_bank_contains via the twin).
    region None = the per-tile braking polytope (b1e12: stage 0 does not resolve fdd; its row stands for the tile's fdd range,
    so the braking faces are padded by the half range, the fix of the polytope made here). Every stage's bank."""
    name, band, n, cells = case
    p = braking(name, band, n, region=region, cells=cells)
    for k in range(len(p["stages"])):
        _cover_stage(p, k, n)


def _cover_stage(p, k, n):
    rng = np.random.default_rng(7 + k)
    tw = tb.plan_tiles(p)
    tau = tb.box_tau(p["box"])
    checked = 0
    if len(tw) > 3:
        tw = [tw[0], tw[len(tw) // 2], tw[-1]]
    for t in tw:
        st = p["stages"][k]
        bt = tb.BankTile(st, p["box"], t, seed=p["rng"]["seed"], **tb.plan_bank_geom(p, k))
        g = np.array(bt.gen)
        Q = np.array(bt.cover_Q())
        r = bt.region
        O, s = np.array(r["O"]), np.array(bt.shift)
        m = 120
        f = rng.uniform(t["f"][0], t["f"][1], m)
        fd_lo = max(t["fd"][0], -f.max() / tau)
        u = rng.uniform(0, 1, m)
        u[: m // 5] = 0.0
        u[m // 5: 2 * m // 5] = 1.0
        fd = fd_lo + (t["fd"][1] - fd_lo) * rng.uniform(0, 1, m) ** 0.5
        fd[:10] = fd_lo
        fd[10:20] = t["fd"][1] - (t["fd"][1] - fd_lo) * 1e-3
        nb = n[0] + (n[1] - n[0]) * u
        fdd = nb * fd * fd / f
        ok = (fd >= -f / tau) & (fdd >= t["fdd"][0]) & (fdd <= t["fdd"][1])
        for x in np.stack([f, fd, fdd], 1)[ok]:
            y = np.linalg.solve(g[np.ix_(bt.active, bt.active)], (x - O)[bt.active]) - s[bt.active]
            base = np.floor(y).astype(np.int64)
            found = False
            rngs = [range(-2, 4)] * len(base)
            for off in np.array(np.meshgrid(*rngs, indexing="ij")).reshape(len(base), -1).T:
                N = np.zeros(3, np.int64)
                N[np.array(bt.active)] = base + off
                if bt.parity and bt.kind == 1 and not (N[0] % 2 == N[1] % 2 == N[2] % 2):
                    continue
                lam = O + g @ (N + s)
                d = x - lam
                if bt.parity:
                    a = np.array(bt.active)
                    inside = d[a] @ np.linalg.solve(Q[np.ix_(a, a)], d[a]) <= 1.0
                else:
                    z = np.linalg.solve(g[np.ix_(bt.active, bt.active)], d[bt.active])
                    inside = np.all(np.abs(z) <= 0.5)
                if not inside:
                    continue
                okc, L, H = bt.column_ranges(np.array([N[1]]), np.array([N[2]]), clamp=False)
                if okc[0] and L[0] <= N[0] <= H[0]:
                    found = True
                    break
            assert found, (k, t["f"], x)
            checked += 1
    assert checked > 100


def test_curved_decoder_rules(ll):
    p = braking("b1e14", (100.0, 112.0))
    lowlevel.Plan(ll, planmod.canonical_bytes(p))
    q = copy.deepcopy(p)
    q["box"]["rect_at_fmax"] = True
    with pytest.raises(Exception):
        lowlevel.Plan(ll, planmod.canonical_bytes(q))
    assert any("curved" in e for e in planmod.check_semantics(q)) if hasattr(planmod, "check_semantics") else True
    q = copy.deepcopy(p)
    q["box"]["fdd"]["region"] = "exact"
    with pytest.raises(Exception):
        lowlevel.Plan(ll, planmod.canonical_bytes(q))
    # region "polytope" == absent (per-tile braking polytope), byte-level plans without the key are unchanged
    a = braking("b1e14", (100.0, 112.0), region="polytope")
    b = braking("b1e14", (100.0, 112.0), region=None)
    ca = [c_count(ll, *x[1:]) for x in c_banks(ll, a)]
    cb = [c_count(ll, *x[1:]) for x in c_banks(ll, b)]
    assert ca == cb


@pytest.mark.gpu
def test_curved_gpu_fallback(tmp_path):
    """The curved region is CPU-only: a curved plan is not GPU-eligible and a GPU-backend run gives the CPU result bit for bit
    (the executor runs it on the CPU)."""
    import sys
    tools = Path(__file__).resolve().parents[2] / "tools"
    tw_dir = next((d for d in sorted(tools.glob("*")) if (d / "tile_worker.py").is_file()), None) if tools.is_dir() else None
    if tw_dir is None:
        pytest.skip("needs the repository's injection-data tooling")
    sys.path.insert(1, str(tw_dir))
    import tile_worker as tw
    from vernier.run import run as vernier_run
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    p = braking("b1e12", (200.0, 200.3))
    p["prep"]["tile"]["df_hz"] = 0.3 * (1 + 1e-9)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 0
    data = tw.build_synthetic_noise_data(p, cp.tile(0), seed=5)
    src = {"f": 200.15, "fd": -1.2e-8, "fdd": 4.5 * 1.44e-16 / 200.15, "cosi": 0.2, "psi": 0.3, "phi0": 0.4, "h0": 0.08}
    r_g = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "g", tiles=[0], lib=str(ll.path),
                      backend="gpu", inject=[src])
    r_c = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "c", tiles=[0], lib=str(ll.path),
                      backend="avx2", inject=[src])
    np.testing.assert_array_equal(np.asarray(r_g.candidates["stat"]), np.asarray(r_c.candidates["stat"]))
    np.testing.assert_array_equal(np.asarray(r_g.candidates["f"]), np.asarray(r_c.candidates["f"]))
