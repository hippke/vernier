# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-box shift mixture: the per-box Philox lattice shifts of the N2 plans make every source's offset to its nearest node uniform.

The N2 law v6 (offline certification tool n2_s0_exec_law) replaces three worst cases of law v5 by mixtures over the source's offset to
its nearest node / child: the stage-0 fdd node offset (active fdd lattice only), the StackSlide child cell and the
COH_SEGCOMB child cell (active child dimensions only). Soundness rests on the executor drawing every lattice with a
uniform per-box shift (bank.c vn_bank_realise: shift[d] = vn_rng_u01(stream, d) for every active dimension of a
non-anchored rectangular bank whose bank.shift is not "none"; stream (seed, k, VN_RNG_TILE_BOX, VN_RNG_BANK_SHIFT for
stage 0 / VN_RNG_CHILD_SHIFT for children, bank.rng_stream), exec.c) and on the tree reading the node's fdd through
vn_bank_eval_lam (combine_internal.h; incoh_tree.c and gpu_incoh_tree_impl.cuh: lam_base includes the shift). Then the offset of ANY fixed source is uniform on the
centred cell (GwReach.map_offset_unif, Lean), for low-f sources at fdd = 0 as well.

Checks on the C library with the stored figure-row plans (hm05 d2535_p00_t85_bl_1, hp00 s14-n2-e1400-clean2):
  * stage 0: the realised node fdd values are O + s (N + u) with u the stream's draw; the nodes kept by the padded region
    reach every source of the box within s / 2 (fdd = 0, the box edges, inside), for every seed and tile;
  * the source-node offset is uniform over seeds (KS) for sources at fdd = 0, 1e-3 FDDMAX, FDDMAX / 2, FDDMAX;
  * child stages 1 (StackSlide) and 2 (COH_SEGCOMB): the shift of every active dimension is the stream's draw and the
    offset of fixed sources is uniform over seeds (KS); an inactive dimension has no shift (child at the box centre)."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
ROWS = ("d2535_p00_t85_bl_1", "s14-n2-e1400-clean2")
RNG_BANK_SHIFT, RNG_CHILD_SHIFT, TILE_BOX = 1, 4, 0xFFFFFFFF
N_SEEDS = 600


def _plans():
    out = {}
    for line in (ROOT / "python/vernier/data/frontier.jsonl").open():
        r = json.loads(line)
        if r["id"] in ROWS:
            out[r["id"]] = r["plan"]
    return out


@pytest.fixture(scope="module")
def plans():
    p = _plans()
    if len(p) != len(ROWS):
        pytest.skip("figure rows not in frontier.jsonl")
    return p


def _ks_uniform(x):
    """two-sided KS distance of x (in [0, 1)) to U[0, 1) and the asymptotic 1e-4 critical value."""
    x = np.sort(np.asarray(x))
    n = x.size
    i = np.arange(1, n + 1)
    d = max(float(np.max(i / n - x)), float(np.max(x - (i - 1) / n)))
    return d, 1.95 / math.sqrt(n)        # c(1e-4) ~ 1.95


def _realise(ll, cp, k, seed, tile_i):
    ffi = ll.ffi
    st = ffi.new("vn_stage_spec *", cp.stage(k))
    box = ffi.new("vn_box *", cp.box())
    tg = ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp.ptr, ffi.NULL, tile_i, tg), "vn_plan_tile")
    purpose = RNG_BANK_SHIFT if k == 0 else RNG_CHILD_SHIFT
    rng = ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(seed, k, TILE_BOX, purpose, st.bank.rng_stream))
    cb = ffi.new("vn_bank_tile *")
    ll.check(ll.lib.vn_bank_realise(st, box, tg, rng, cb), "vn_bank_realise")
    return st, box, tg, rng, cb


def _node_fdd(ll, cb, box, tg):
    """fdd of the stage-0 node rows that have members on the tile (vn_bank_column at the middle fd row)."""
    ffi = ll.ffi
    c1 = (cb.lo[1] + cb.hi[1]) // 2
    out = []
    for c2 in range(cb.lo[2], cb.hi[2]):
        cr = ffi.new("int32_t[3]", [c1, c2, 0])
        lo, hi, sp = ffi.new("int32_t *"), ffi.new("int32_t *"), ffi.new("int32_t *")
        ll.check(ll.lib.vn_bank_column(cb, box, tg, cr, lo, hi, sp), "vn_bank_column")
        if lo[0] <= hi[0]:
            # combine_internal.h vn_bank_eval_lam (the tree's lam_base; relative to the tile centre) + the tile's fdd_c
            x = (lo[0] + cb.shift[0], c1 + cb.shift[1], c2 + cb.shift[2])
            lam2 = cb.origin[2] + cb.gen[2][0] * x[0] + cb.gen[2][1] * x[1] + cb.gen[2][2] * x[2]
            out.append(float(lam2) + float(tg.fdd_c))
    return np.array(out)


@pytest.mark.parametrize("rid", ROWS)
def test_stage0_fdd_nodes_shifted_and_offsets_uniform(vernier_lib, plans, rid):
    from vernier import lowlevel, plan as planmod, twins_bank as tb
    ll = vernier_lib
    plan = plans[rid]
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    lo, hi = tb.box_bounds(plan["box"])
    fdd_lo, fdd_hi = float(lo[2]), float(hi[2])
    s = float(tb.plan_bank_geom(plan, 0)["step"][2])
    assert s > 0 and plan["stages"][0]["bank"]["shift"] != "none"
    srcs = [fdd_lo, fdd_lo + 1e-3 * (fdd_hi - fdd_lo), 0.5 * (fdd_lo + fdd_hi), fdd_hi]
    nt = cp.n_tiles()
    tiles = sorted({0, nt // 2, nt - 1})
    for ti in tiles:
        offs = {x: [] for x in srcs}
        for seed in range(1, N_SEEDS + 1):
            st, box, tg, rng, cb = _realise(ll, cp, 0, seed, ti)
            u2 = ll.lib.vn_rng_u01(rng, 2)
            assert abs(cb.gen[2][2] - s) <= 1e-12 * s
            assert cb.shift[2] == u2                      # the fdd draw of the stream, unmodified
            nodes = _node_fdd(ll, cb, box, tg)
            assert nodes.size >= 2
            # node lattice O + s (N + u): equal spacing s and phase u (mod 1) relative to the box centre
            assert np.allclose(np.diff(nodes), s, rtol=1e-9, atol=0)
            ph = ((nodes - 0.5 * (fdd_lo + fdd_hi)) / s - u2) % 1.0
            assert np.all(np.minimum(ph, 1.0 - ph) < 1e-6)
            for x in srcs:
                o = x - nodes[np.argmin(np.abs(nodes - x))]
                assert abs(o) <= 0.5 * s * (1 + 1e-9), (rid, ti, seed, x, o / s)   # coverage for every seed
                offs[x].append(o / s + 0.5)
        for x, v in offs.items():
            d, crit = _ks_uniform(v)
            assert d < crit, (rid, ti, x, d, crit)


@pytest.mark.parametrize("rid", ROWS)
@pytest.mark.parametrize("k", [1, 2])
def test_child_shift_uniform(vernier_lib, plans, rid, k):
    from vernier import lowlevel, plan as planmod, twins_bank as tb
    ll = vernier_lib
    plan = plans[rid]
    assert plan["stages"][k]["bank"]["shift"] == "uniform_cell"
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    g = tb.plan_bank_geom(plan, k)
    stp = [float(x) for x in g["step"]]
    srcs = [(200.0, -1e-9, 0.0), (1499.9, -3e-8, 1e-17), (777.7, 0.0, 6.9e-17)]
    offs = {(i, d): [] for i in range(len(srcs)) for d in range(3)}
    for seed in range(1, N_SEEDS + 1):
        st, box, tg, rng, cb = _realise(ll, cp, k, seed, 0)
        for d in range(3):
            active = cb.gen[d][d] > 0 and (d == 0 or stp[d] > 0)
            if not active:
                assert cb.shift[d] == 0.0
                continue
            assert cb.shift[d] == ll.lib.vn_rng_u01(rng, d)
            # offset of a fixed source to the nearest point of the shifted child lattice (any common origin works:
            # the lattice is O + gen (N + shift) and O is seed independent)
            for i, x in enumerate(srcs):
                y = (x[d] - cb.origin[d]) / cb.gen[d][d] - cb.shift[d]
                offs[(i, d)].append((y + 0.5) % 1.0)
    for key, v in offs.items():
        if v:
            dd, crit = _ks_uniform(v)
            assert dd < crit, (rid, k, key, dd, crit)
