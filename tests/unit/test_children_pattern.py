# SPDX-License-Identifier: GPL-3.0-or-later
"""The 'pattern' children enclosure and its certified offset law.

On decoded plan stages (bench/panel b1e25 / b1e22, stage 1 converted to a k-point pattern):
 - the C pattern children of a parent are the fine Z^3 points nearest to p + gen_c o_j (k per parent);
 - EVERY pattern child of an interior parent passes vn_bank_contains (no A3* parity drop, bug 1 of the pattern review);
 - a near-boundary source inside the box whose rule pattern child lies outside the unpadded box up to
   sqrt(mu * t_max) passes vn_bank_contains (R2/R3 box padding uses mu * t_max * G^-1, bug 2 of the pattern review);
 - for theta uniform on the parent's Voronoi cell the mismatch to the nearest pattern child is <= mu t_max, and the
   empirical CDF of t lies above the certified lower bound F(t);
 - lineage into stage 2: the stage-2 Voronoi rule template of theta is among the stage-2 children of its pattern
   child (minkowski_ellipsoid enclosure with mu t_max);
 - orient '111' stage-0 parents are supported with (gen_p S^-1) V;
 - the plan decoder accepts the pattern bank and rejects inconsistent ones."""
import copy
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, pattern_law as pl, planner_shapes as ps, twins_bank as tb

ROOT = Path(__file__).resolve().parents[2]
PLANS = ROOT / "bench" / "panel" / "plans"


def _load(ll, doc):
    s = json.dumps(doc).encode()
    pp = ll.ffi.new("vn_plan **")
    st = ll.lib.vn_plan_load_json(s, len(s), pp)
    return st, pp[0]


def _bcc_nearest(x):
    e = 2 * np.round(x / 2)
    o = 2 * np.round((x - 1) / 2) + 1
    return np.where((((x - e) ** 2).sum(1) <= ((x - o) ** 2).sum(1))[:, None], e, o)


@pytest.mark.parametrize("name,n_pat,orient", [("b1e25", 2, "100"), ("b1e22", 12, "100"), ("b1e22", 12, "111")])
def test_pattern_children_law_lineage_and_contains(name, n_pat, orient):
    path = PLANS / f"{name}.plan.json"
    if not path.exists():
        pytest.skip("panel plan not in this tree")
    plan = json.loads(path.read_text())
    plan["box"]["f"] = [200.0, 200.002]      # one narrow tile (the fine pattern lattice's c box stays int32-safe)
    if orient == "111":
        plan["stages"][0]["bank"]["orient"] = "111"
        plan["stages"][0]["bank"].pop("f_stride_q0", None)
    info = pl.make_pattern_stage(plan, 1, n_pat, M=64, tol=0.1)
    ps.conform_children(plan)
    tg, F, t_max = info["t_grid"], info["F"], plan["stages"][1]["bank"]["pattern"]["t_max"]
    ll = lowlevel.load()
    ffi, lib = ll.ffi, ll.lib
    st, P = _load(ll, plan)
    assert st == 0
    s0, s1, s2 = (ffi.new("vn_stage_spec *") for _ in range(3))
    for k, s in enumerate((s0, s1, s2)):
        ll.check(lib.vn_plan_stage(P, k, s), "stage")
    assert s1.bank.enclosure == 5 and s1.bank.pattern_k == n_pat and s1.bank.pattern_M == 64
    box = ffi.new("vn_box *")
    ll.check(lib.vn_plan_box(P, box), "box")
    t = tb.plan_tiles(plan, [0])[0]
    tile = ffi.new("vn_tile_geom *")
    tile.f[0], tile.f[1] = t["f"]
    tile.fd[0], tile.fd[1] = t["fd"]
    tile.fdd[0], tile.fdd[1] = t["fdd"]
    tile.f_c, tile.fd_c, tile.fdd_c = t["f_c"], t["fd_c"], t["fdd_c"]
    banks = []
    for k, s in enumerate((s0, s1, s2)):
        b = ffi.new("vn_bank_tile *")
        rng = lib.vn_rng_stream_make(11, k, 0 if k == 0 else 0xFFFFFFFF, 4, s.bank.rng_stream)
        ll.check(lib.vn_bank_realise(s, box, tile, ffi.new("vn_rng_stream *", rng), b), "realise")
        banks.append(b)
    assert banks[1].is_pattern == 1
    G = [np.array([[b.gen[i][j] for j in range(3)] for i in range(3)]) for b in banks]
    O = [np.array(list(b.origin)) for b in banks]
    S = [np.array(list(b.shift)) for b in banks]
    # Check BankTile twin matches C pat_cover_Q and pad
    bt1 = tb.BankTile(plan["stages"][1], plan["box"], t, seed=11, **tb.plan_bank_geom(plan, 1))
    Qc = np.array([[banks[1].pat_cover_Q[i][j] for j in range(3)] for i in range(3)])
    assert np.allclose(bt1.cover_Q(), Qc, rtol=1e-12, atol=0.0)
    # stage-1 metric frame: A = U gen_coarse / sqrt(mu); fine gen = gen_coarse / M
    coarse = json.loads(path.read_text())
    coarse["box"]["f"] = [200.0, 200.002]
    if orient == "111":
        coarse["stages"][0]["bank"]["orient"] = "111"
        coarse["stages"][0]["bank"].pop("f_stride_q0", None)
    A, K, _ = pl.stage_geometry(coarse, 1)
    gc_coarse = G[1] * 64.0
    gp_cell = G[0] @ pl._SINV_111 if orient == "111" else G[0]
    ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, ar), "arena")
    rng = np.random.default_rng(3)
    lo = np.array([banks[0].lo[d] for d in range(3)], float)
    hi = np.array([banks[0].hi[d] for d in range(3)], float)
    s2.bank.m_max = 1 << 20

    def children(cs, cb, ps_, lam):
        surv = ffi.new("vn_survivors *")
        ll.check(lib.vn_survivors_alloc(ar[0], len(lam), 0, surv), "surv")
        surv.t.n = len(lam)
        for d in range(3):
            np.frombuffer(ffi.buffer(surv.t.lam[d], len(lam) * 8), dtype=np.float64)[:] = lam[:, d]
        for i in range(len(lam)):
            surv.flags[i] = 0
        out, mx = ffi.new("vn_templates *"), ffi.new("int64_t *")
        ll.check(lib.vn_children_box(cs, cb, ps_, surv, 0, len(lam), box, tile, ar[0], out, ffi.NULL, mx), "ch")
        c = np.array([[out.c[d][m] for d in range(3)] for m in range(out.n)], np.int64).reshape(-1, 3)
        lamc = np.array([[out.lam[d][m] for d in range(3)] for m in range(out.n)]).reshape(-1, 3)
        return c, lamc, int(mx[0])

    tq = []
    mixed_parity_seen = 0
    blo, bhi = tb.box_bounds(plan["box"])
    blo, bhi = np.array(blo, float), np.array(bhi, float)
    t_ctr = np.array([t["f_c"], t["fd_c"], t["fdd_c"]])
    for _ in range(6):
        th_in = blo + rng.uniform(0.25, 0.75, 3) * (bhi - blo) - t_ctr
        z0_in = np.linalg.solve(gp_cell, th_in - O[0] - G[0] @ S[0])
        N_cell = _bcc_nearest(z0_in[None, :])[0]
        p = O[0] + G[0] @ S[0] + gp_cell @ N_cell
        c1, lam1, mx = children(s1, banks[1], s0, p[None, :])
        assert mx == n_pat and 1 <= len(c1) <= n_pat
        # bug 1 regression: EVERY pattern child of an interior parent must pass vn_bank_contains,
        # including mixed-parity coordinates (c0, c1, c2) on the fine Z^3 grid!
        for row in c1:
            if not ((row[0] & 1) == (row[1] & 1) == (row[2] & 1)):
                mixed_parity_seen += 1
            arr = ffi.new("int32_t[4]", [int(row[0]), int(row[1]), int(row[2]), 0])
            assert lib.vn_bank_contains(banks[1], box, tile, arr, 0) == 1
        # positions: within the rounding of p + gen_c o_j
        target = p[None, :] + np.array(plan["stages"][1]["bank"]["pattern"]["offsets"]) @ gc_coarse.T
        diff = (lam1[:, None, :] - target[None, :, :]).reshape(-1, 3)
        dz = np.linalg.solve(gc_coarse, diff.T).T.reshape(len(lam1), len(target), 3)
        assert np.abs(dz).max(axis=2).min(axis=1).max() <= 0.5 / 64 + 1e-9
        # theta in the parent cell: nearest pattern child, t <= t_max, lineage into stage 2
        v = pl.bcc_sample(1500, rng)
        th = p[None, :] + v @ gp_cell.T
        z = np.linalg.solve(gc_coarse, (th[:, None, :] - lam1[None, :, :]).reshape(-1, 3).T).T.reshape(len(th), len(lam1), 3)
        tt = ((z @ A.T) ** 2).sum(2)
        j = tt.argmin(1)
        tq.append(tt.min(1))
        assert tt.min(1).max() <= t_max
        for jj in np.unique(j):
            c2, _, _ = children(s2, banks[2], s1, lam1[jj][None, :])
            have = {tuple(r) for r in c2}
            zz = np.linalg.solve(G[2], (th[j == jj] - O[2]).T).T - S[2]
            need = {tuple(r) for r in _bcc_nearest(zz).astype(np.int64)}
            assert need <= have
    assert mixed_parity_seen > 0
    # bug 2 regression: source right on the box lower f-face -> its rule pattern child must pass vn_bank_contains
    th_edge = np.array([blo[0] + 1e-12, 0.5 * (blo[1] + bhi[1]), 0.5 * (blo[2] + bhi[2])]) - t_ctr
    z0 = np.linalg.solve(gp_cell, th_edge - O[0]) - (np.linalg.solve(gp_cell, G[0] @ S[0]))
    if orient == "100":
        p_edge = O[0] + G[0] @ (_bcc_nearest(z0[None, :])[0] + S[0])
        c1e, lam1e, _ = children(s1, banks[1], s0, p_edge[None, :])
        ze = np.linalg.solve(gc_coarse, (th_edge[None, :] - lam1e).T).T
        j_rule = int(((ze @ A.T) ** 2).sum(1).argmin())
        row_rule = c1e[j_rule]
        arr = ffi.new("int32_t[4]", [int(row_rule[0]), int(row_rule[1]), int(row_rule[2]), 0])
        assert lib.vn_bank_contains(banks[1], box, tile, arr, 0) == 1
    tq = np.concatenate(tq)
    emp = np.searchsorted(np.sort(tq), tg, side="right") / len(tq)
    assert np.all(emp >= F - 4.0 * np.sqrt(F * (1 - F) / len(tq)) - 0.01)
    lib.vn_plan_free(P)


def test_pattern_decoder_rules():
    path = PLANS / "b1e25.plan.json"
    if not path.exists():
        pytest.skip("panel plan not in this tree")
    plan = json.loads(path.read_text())
    pl.make_pattern_stage(plan, 1, 2, M=64, tol=0.2)
    ps.conform_children(plan)
    ll = lowlevel.load()
    st, P = _load(ll, plan)
    assert st == 0
    ll.lib.vn_plan_free(P)
    bad = copy.deepcopy(plan)
    bad["stages"][1]["bank"]["m_max"] = 1                  # m_max < k
    assert _load(ll, bad)[0] != 0
    bad = copy.deepcopy(plan)
    del bad["stages"][1]["bank"]["pattern"]                # pattern enclosure without offsets
    assert _load(ll, bad)[0] != 0
    bad = copy.deepcopy(plan)
    bad["stages"][2]["bank"]["enclosure"] = "exact_cell"   # exact_cell under a pattern parent
    assert _load(ll, bad)[0] != 0
    # the certifier rejects a plan whose t_max is below the certified one
    bad = copy.deepcopy(plan)
    bad["stages"][1]["bank"]["pattern"]["t_max"] = 0.5
    with pytest.raises(ValueError):
        pl.plan_stage_law(bad, 1)
