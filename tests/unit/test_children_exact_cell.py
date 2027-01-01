# SPDX-License-Identifier: GPL-3.0-or-later
"""The exact_cell children enclosure (A3* parent and child lattices).

Checks on decoded plan stages (bench/panel plans): the C child set of single parents equals an independent numpy
separating-axis reference built from the realised banks, it is a subset of the minkowski_ellipsoid set, and every
point of the parent's Voronoi cell has its child Voronoi rule template in the set (lineage, Monte Carlo); the twin's
expected count matches the measured mean; the plan decoder accepts exact_cell only between A3* lattices."""
import copy
import itertools
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, planner_shapes as ps, twins_bank as tb

ROOT = Path(__file__).resolve().parents[2]
PLANS = ROOT / "bench" / "panel" / "plans"
VERT = np.array(sorted({tuple(a * b for a, b in zip(v, s)) for v in itertools.permutations((0, .5, 1))
                        for s in itertools.product((1, -1), repeat=3)}))
NORM = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]], float)
EDGE = np.array([[1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1], [0, 1, 1], [0, 1, -1]], float)
ENCL_EXACT = 4


def _bcc_nearest(x):
    e = 2 * np.round(x / 2)
    o = 2 * np.round((x - 1) / 2) + 1
    return np.where((((x - e) ** 2).sum(1) <= ((x - o) ** 2).sum(1))[:, None], e, o)


def _voronoi(n, rng):
    out = []
    while sum(len(o) for o in out) < n:
        x = rng.uniform(-1, 1, size=(4 * n, 3))
        out.append(x[np.abs(x).sum(1) <= 1.5])
    return np.concatenate(out)[:n]


class _Setup:
    def __init__(self, name, k, n_par, seed=5):
        path = PLANS / f"{name}.plan.json"
        if not path.exists():
            pytest.skip(f"{path} not in this tree")
        self.plan = json.loads(path.read_text())
        ll = self.ll = lowlevel.load()
        ffi, lib = self.ffi, self.lib = ll.ffi, ll.lib
        s = json.dumps(self.plan).encode()
        pp = ffi.new("vn_plan **")
        ll.check(lib.vn_plan_load_json(s, len(s), pp), "plan")
        self._p = pp[0]
        self.ps, self.cs = ffi.new("vn_stage_spec *"), ffi.new("vn_stage_spec *")
        ll.check(lib.vn_plan_stage(self._p, k - 1, self.ps), "ps")
        ll.check(lib.vn_plan_stage(self._p, k, self.cs), "cs")
        self.box = ffi.new("vn_box *")
        ll.check(lib.vn_plan_box(self._p, self.box), "box")
        t = self.t = tb.plan_tiles(self.plan, [0])[0]
        tile = self.tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1] = t["f"]
        tile.fd[0], tile.fd[1] = t["fd"]
        tile.fdd[0], tile.fdd[1] = t["fdd"]
        tile.f_c, tile.fd_c, tile.fdd_c = t["f_c"], t["fd_c"], t["fdd_c"]
        self.pb, self.cb = ffi.new("vn_bank_tile *"), ffi.new("vn_bank_tile *")
        r0 = lib.vn_rng_stream_make(11, k - 1, 0, 4, self.ps.bank.rng_stream)
        r1 = lib.vn_rng_stream_make(11, k, 0xFFFFFFFF, 4, self.cs.bank.rng_stream)
        ll.check(lib.vn_bank_realise(self.ps, self.box, tile, ffi.new("vn_rng_stream *", r0), self.pb), "pb")
        ll.check(lib.vn_bank_realise(self.cs, self.box, tile, ffi.new("vn_rng_stream *", r1), self.cb), "cb")
        m = lambda b: np.array([[b.gen[i][j] for j in range(3)] for i in range(3)])
        self.gp, self.gc = m(self.pb), m(self.cb)
        self.op, self.oc = np.array(list(self.pb.origin)), np.array(list(self.cb.origin))
        self.sp, self.sc = np.array(list(self.pb.shift)), np.array(list(self.cb.shift))
        rng = self.rng = np.random.default_rng(seed)
        lo = np.array([self.pb.lo[d] for d in range(3)], float)
        hi = np.array([self.pb.hi[d] for d in range(3)], float)
        mid, span = 0.5 * (lo + hi), 0.25 * (hi - lo)
        pars = []
        while len(pars) < n_par:
            N = np.round(mid + rng.uniform(-1, 1, 3) * span)
            N[1] += (N[1] - N[0]) % 2
            N[2] += (N[2] - N[0]) % 2
            pars.append(self.op + self.gp @ (N + self.sp))
        self.pars = np.array(pars)
        ar = ffi.new("vn_arena **")
        ll.check(lib.vn_arena_create(0, ar), "arena")
        self.ar = ar[0]
        self.surv = ffi.new("vn_survivors *")
        ll.check(lib.vn_survivors_alloc(self.ar, n_par, k - 1, self.surv), "surv")
        self.surv.t.n = n_par
        for d in range(3):
            np.frombuffer(ffi.buffer(self.surv.t.lam[d], n_par * 8), dtype=np.float64)[:] = self.pars[:, d]
        for i in range(n_par):
            self.surv.flags[i] = 0
        self.cs.bank.m_max = 1 << 20

    def children(self, encl, i):
        ffi = self.ffi
        self.cs.bank.enclosure = encl
        out, mx = ffi.new("vn_templates *"), ffi.new("int64_t *")
        self.ll.check(self.lib.vn_children_box(self.cs, self.cb, self.ps, self.surv, i, i + 1, self.box, self.tile,
                                               self.ar, out, ffi.NULL, mx), "children")
        c = {tuple(int(out.c[d][m]) for d in range(3)) for m in range(out.n)}
        assert len(c) == int(mx[0])            # parents in the tile middle: nothing clipped
        return c


@pytest.mark.parametrize("name", ["b1e25", "b1e22"])
def test_exact_cell_reference_subset_lineage(name):
    S = _Setup(name, 1, 40)
    gci = np.linalg.inv(S.gc)
    K = gci @ S.gp
    A = np.concatenate([NORM @ np.linalg.inv(K), NORM, np.array([np.cross(a, b) for a in EDGE @ K.T for b in EDGE])])
    A = A[np.linalg.norm(A, axis=1) > 1e-12]
    A /= np.linalg.norm(A, axis=1)[:, None]
    PV = VERT @ K.T
    hsum = np.abs(PV @ A.T).max(0) + np.abs(VERT @ A.T).max(0)
    R = np.abs(PV).max(0) + 1.0
    V = _voronoi(400, S.rng)
    enc_old = S.cs.bank.enclosure
    n_old = n_new = 0
    for i in range(len(S.pars)):
        new, old = S.children(ENCL_EXACT, i), S.children(enc_old, i)
        n_old, n_new = n_old + len(old), n_new + len(new)
        y = gci @ (S.pars[i] - S.oc) - S.sc
        g = np.stack(np.meshgrid(*[np.arange(np.ceil(y[d] - R[d]) - 1, np.floor(y[d] + R[d]) + 2) for d in range(3)],
                                 indexing="ij"), -1).reshape(-1, 3)
        g = g[(np.mod(g[:, 0] - g[:, 1], 2) == 0) & (np.mod(g[:, 0] - g[:, 2], 2) == 0)]
        d = np.abs((g - y) @ A.T)
        strict = {tuple(r) for r in g[(d <= hsum - 1e-6).all(1)].astype(np.int64)}
        loose = {tuple(r) for r in g[(d <= hsum + 1e-6).all(1)].astype(np.int64)}
        assert strict <= new <= loose
        assert new <= old
        z = (S.pars[i] + V @ S.gp.T - S.oc) @ gci.T - S.sc
        assert {tuple(r) for r in _bcc_nearest(z).astype(np.int64)} <= new
    assert n_new < 0.72 * n_old                 # 1.4-1.65x fewer children (L6 E1)
    # twin: expected count (uniform child shift) vs the measured mean of these parents
    bt = tb.BankTile(S.plan["stages"][1], S.plan["box"], S.t, **tb.plan_bank_geom(S.plan, 1))
    e, m = tb.exact_cell_counts(bt, S.plan["stages"][0], tb.plan_bank_geom(S.plan, 0))
    assert abs(n_new / len(S.pars) - e) < 0.08 * e
    assert m >= max(len(S.children(ENCL_EXACT, i)) for i in range(5))


def test_exact_cell_plan_conversion_and_decoder():
    path = PLANS / "b1e25.plan.json"
    if not path.exists():
        pytest.skip("panel plan not in this tree")
    p = json.loads(path.read_text())
    q = copy.deepcopy(p)
    assert ps.use_exact_cells(q) == [1, 2]
    r = ps.conform_children(q)
    assert q["stages"][1]["bank"]["enclosure"] == "exact_cell"
    assert r[1][1] < p["stages"][1]["bank"]["m_max"] and 9.0 < r[1][2] < 10.5
    ll = lowlevel.load()
    for doc, ok in ((q, True),):
        s = json.dumps(doc).encode()
        pp = ll.ffi.new("vn_plan **")
        assert (ll.lib.vn_plan_load_json(s, len(s), pp) == 0) == ok
        ll.lib.vn_plan_free(pp[0])
    # exact_cell under a non-A3* parent is rejected by the decoder
    bad = copy.deepcopy(q)
    bad["stages"][1]["bank"]["lattice"] = "fftgrid"
    s = json.dumps(bad).encode()
    pp = ll.ffi.new("vn_plan **")
    assert ll.lib.vn_plan_load_json(s, len(s), pp) != 0
    # children_f_reach is finite and matches minkowski_ellipsoid (exact_cell is a subset)
    assert ps.children_f_reach(q, len(q["stages"]) - 1) == pytest.approx(
        ps.children_f_reach(p, len(p["stages"]) - 1), rel=1e-12
    )


def test_exact_cell_orient111_reference_subset_lineage():
    """exact_cell children of a [111]-oriented A3* stage-0 parent: P = (gen_p S^-1) V."""
    path = PLANS / "b1e25.plan.json"
    if not path.exists():
        pytest.skip(f"{path} not in this tree")
    plan = json.loads(path.read_text())
    plan["stages"][0]["bank"]["orient"] = "111"
    plan["stages"][0]["bank"].pop("f_stride_q0", None)
    plan["stages"][0]["bank"]["contraction"] = 0.85  # non-trivial whitened-f contraction
    # Check decoder accepts orient '111' + exact_cell
    q = copy.deepcopy(plan)
    assert ps.use_exact_cells(q) == [1, 2]
    r = ps.conform_children(q)
    assert q["stages"][1]["bank"]["enclosure"] == "exact_cell"
    assert r[1][1] > 0 and r[1][2] > 0
    ll = lowlevel.load()
    ffi, lib = ll.ffi, ll.lib
    sq = json.dumps(q).encode()
    pp = ffi.new("vn_plan **")
    ll.check(lib.vn_plan_load_json(sq, len(sq), pp), "plan_111_exact")
    p_c = pp[0]
    ps_c, cs_c = ffi.new("vn_stage_spec *"), ffi.new("vn_stage_spec *")
    ll.check(lib.vn_plan_stage(p_c, 0, ps_c), "ps")
    ll.check(lib.vn_plan_stage(p_c, 1, cs_c), "cs")
    box = ffi.new("vn_box *")
    ll.check(lib.vn_plan_box(p_c, box), "box")
    t = tb.plan_tiles(q, [0])[0]
    tile = ffi.new("vn_tile_geom *")
    tile.f[0], tile.f[1] = t["f"]
    tile.fd[0], tile.fd[1] = t["fd"]
    tile.fdd[0], tile.fdd[1] = t["fdd"]
    tile.f_c, tile.fd_c, tile.fdd_c = t["f_c"], t["fd_c"], t["fdd_c"]
    pb, cb = ffi.new("vn_bank_tile *"), ffi.new("vn_bank_tile *")
    r0 = lib.vn_rng_stream_make(17, 0, 0, 4, ps_c.bank.rng_stream)
    r1 = lib.vn_rng_stream_make(17, 1, 0xFFFFFFFF, 4, cs_c.bank.rng_stream)
    ll.check(lib.vn_bank_realise(ps_c, box, tile, ffi.new("vn_rng_stream *", r0), pb), "pb")
    ll.check(lib.vn_bank_realise(cs_c, box, tile, ffi.new("vn_rng_stream *", r1), cb), "cb")
    m = lambda b: np.array([[b.gen[i][j] for j in range(3)] for i in range(3)])
    gp, gc = m(pb), m(cb)
    Sinv = np.array([[0.5, 0.0, 1.5], [0.5, 1.0, -1.5], [-0.5, 0.0, 0.5]])
    gp_vor = gp @ Sinv
    op, oc = np.array(list(pb.origin)), np.array(list(cb.origin))
    sp, sc = np.array(list(pb.shift)), np.array(list(cb.shift))
    rng = np.random.default_rng(7)
    lo = np.array([pb.lo[d] for d in range(3)], float)
    hi = np.array([pb.hi[d] for d in range(3)], float)
    mid, span = 0.5 * (lo + hi), 0.25 * (hi - lo)
    n_par = 30
    pars = []
    while len(pars) < n_par:
        N = np.round(mid + rng.uniform(-1.0, 1.0, 3) * span)
        N[1] += (N[1] - N[0]) % 2
        N[2] += (N[2] - N[0]) % 2
        pars.append(op + gp @ (N + sp))
    pars = np.array(pars)
    ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, ar), "arena")
    surv = ffi.new("vn_survivors *")
    ll.check(lib.vn_survivors_alloc(ar[0], n_par, 0, surv), "surv")
    surv.t.n = n_par
    for d in range(3):
        np.frombuffer(ffi.buffer(surv.t.lam[d], n_par * 8), dtype=np.float64)[:] = pars[:, d]
    for i in range(n_par):
        surv.flags[i] = 0
    cs_c.bank.m_max = 1 << 20
    gci = np.linalg.inv(gc)
    K = gci @ gp_vor
    A = np.concatenate([NORM @ np.linalg.inv(K), NORM, np.array([np.cross(a, b) for a in EDGE @ K.T for b in EDGE])])
    A = A[np.linalg.norm(A, axis=1) > 1e-12]
    A /= np.linalg.norm(A, axis=1)[:, None]
    PV = VERT @ K.T
    hsum = np.abs(PV @ A.T).max(0) + np.abs(VERT @ A.T).max(0)
    R = np.abs(PV).max(0) + 1.0
    V = _voronoi(400, rng)
    n_old = n_new = 0
    max_new = 0
    for i in range(n_par):
        def _run(encl):
            cs_c.bank.enclosure = encl
            out, mx = ffi.new("vn_templates *"), ffi.new("int64_t *")
            ll.check(lib.vn_children_box(cs_c, cb, ps_c, surv, i, i + 1, box, tile, ar[0], out, ffi.NULL, mx), "ch")
            c = {tuple(int(out.c[d][k]) for d in range(3)) for k in range(out.n)}
            assert len(c) == int(mx[0])
            return c
        new, old = _run(ENCL_EXACT), _run(1)
        n_old, n_new = n_old + len(old), n_new + len(new)
        max_new = max(max_new, len(new))
        y = gci @ (pars[i] - oc) - sc
        g = np.stack(np.meshgrid(*[np.arange(np.ceil(y[d] - R[d]) - 1, np.floor(y[d] + R[d]) + 2) for d in range(3)],
                                 indexing="ij"), -1).reshape(-1, 3)
        g = g[(np.mod(g[:, 0] - g[:, 1], 2) == 0) & (np.mod(g[:, 0] - g[:, 2], 2) == 0)]
        d = np.abs((g - y) @ A.T)
        strict = {tuple(row) for row in g[(d <= hsum - 1e-6).all(1)].astype(np.int64)}
        loose = {tuple(row) for row in g[(d <= hsum + 1e-6).all(1)].astype(np.int64)}
        assert strict <= new <= loose
        assert new <= old
        # Lineage: theta = pars[i] + gp_vor @ v (v in V) has its child Voronoi template in new
        z = (pars[i] + V @ gp_vor.T - oc) @ gci.T - sc
        assert {tuple(row) for row in _bcc_nearest(z).astype(np.int64)} <= new
    assert n_new < 0.78 * n_old
    bt = tb.BankTile(q["stages"][1], q["box"], t, **tb.plan_bank_geom(q, 1))
    e, m_bnd = tb.exact_cell_counts(bt, q["stages"][0], tb.plan_bank_geom(q, 0))
    assert abs(n_new / n_par - e) < 0.08 * e
    assert m_bnd >= max_new
    lib.vn_arena_destroy(ar[0])
    lib.vn_plan_free(p_c)
