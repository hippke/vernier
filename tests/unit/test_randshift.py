# SPDX-License-Identifier: GPL-3.0-or-later
"""Bank shift "strip" (random strip offset of the INCOH_TREE stage).

The fd shift of an INCOH_TREE bank is drawn uniformly on [0, M_tree - 1) instead of [0, 1) (bank.c). A whole number of fd
steps only relabels c1, so the node set is that of the uniform_cell / per_segment draw with the fractional part of the
shift, and the strip residue c1 mod (M_tree - 1) of the tree (incoh_tree.c strip partition) becomes uniform and
independent of the sub-cell offset. Checks: C = twin (gen, shift, origin, integer box, counts); same physical nodes as
the fractional shift; f / fdd draws unchanged; the joint law of (residue, offset) for a fixed source; plan decoder
accepts "strip" only on INCOH_TREE stages."""
import ctypes as C
import importlib.util
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import twins_bank as tb

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
_spec = importlib.util.spec_from_file_location("_tbt", Path(__file__).with_name("test_bank_twin.py"))
T = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(T)
lib = T.lib  # fixture

SHIFT_STRIP = 4


def tree_stage(L_tree, shift, G_inc=1, N=None, Ms=1):
    N = N if N is not None else (1 << L_tree) * G_inc
    return dict(k=0, T=7200.0, L=7200.0 * N, N=N,
                combine=dict(kind="INCOH_TREE", variant="cs_fdmt", tree=dict(L=L_tree, G_inc=G_inc, Ms=Ms)),
                bank=dict(kind="fftgrid", shift=shift, rng_stream=0))


def c_tree_stage(st):
    s = T.c_stage(dict(st, bank=dict(st["bank"], shift="per_segment")))
    s.combine.kind = 1  # VN_COMB_INCOH_TREE
    s.combine.N = st["N"]
    s.combine.tree_L = st["combine"]["tree"]["L"]
    s.combine.tree_G_inc = st["combine"]["tree"]["G_inc"]
    s.combine.tree_Ms = st["combine"]["tree"]["Ms"]
    if st["bank"]["shift"] == "strip":
        s.bank.shift = SHIFT_STRIP
    return s


BOX = dict(T.PLAN["box"], f=[200.0, 200.002])
STEP = (1 / 14400.0, 2e-12, 4e-18)


def realise(lib, st, seed, tile):
    g = T.Geom()
    for d, v in enumerate(STEP):
        g.step[d] = v
    rng = lib.vn_rng_stream_make(seed, st["k"], 0xFFFFFFFF, 1, 0)
    out = T.BankTile()
    rc = lib.vn_bank_realise(C.byref(T.with_geom(c_tree_stage(st), g)), C.byref(T.c_box(BOX)), C.byref(T.c_tile(tile)),
                             C.byref(rng), C.byref(out))
    return rc, out


@pytest.mark.parametrize("L_tree", [4, 7, 9])
def test_strip_shift_c_equals_twin_and_relabels(lib, L_tree):
    tile = T.tiles(BOX, 1, 1)[0]
    Mm1 = (1 << L_tree) - 1
    for seed in (3, 7, 11):
        st_s = tree_stage(L_tree, "strip")
        st_p = tree_stage(L_tree, "per_segment")
        rc, cs = realise(lib, st_s, seed, tile)
        assert rc == 0
        rc, cp = realise(lib, st_p, seed, tile)
        assert rc == 0
        tw = tb.BankTile(st_s, BOX, tile, seed=seed, step=STEP)
        # C = twin
        assert list(cs.shift) == tw.shift
        assert list(cs.origin) == tw.origin and list(cs.lo) == tw.lo and list(cs.hi) == tw.hi
        n = C.c_int64()
        assert lib.vn_bank_count(C.byref(cs), C.byref(T.c_box(BOX)), C.byref(T.c_tile(tile)), C.byref(n)) == 0
        assert n.value == tw.count() > 0
        # same u draw: f and fdd shifts unchanged, fd shift scaled by M_tree - 1
        assert cs.shift[0] == cp.shift[0] and cs.shift[2] == cp.shift[2]
        assert 0.0 <= cs.shift[1] < Mm1
        assert cs.shift[1] == Mm1 * cp.shift[1]
        # same physical fd nodes as the fractional shift: c1 + shift[1] spans the same set modulo the relabelling
        frac = cs.shift[1] - math.floor(cs.shift[1])
        tf = tb.BankTile(dict(st_p), BOX, tile, seed=seed, step=STEP)
        tf.shift[1] = frac
        tf.region = tf._region(tile_faces=True)
        tf.lo, tf.hi = tf._cbox(tf.region)
        assert tf.count() == tw.count()
        ys = np.unique(tw.columns()[0] + tw.shift[1])
        yf = np.unique(tf.columns()[0] + tf.shift[1])
        assert ys.size == yf.size and np.abs(ys - yf).max() < 1e-9 * max(1.0, np.abs(ys).max())


def test_strip_residue_joint_law():
    """For a fixed source, (c1 mod (M-1), b) is uniform on {0..M-2} x [-1/2, 1/2) under shift ~ U[0, M-1); under
    U[0, 1) the residue takes only two adjacent values (why a fixed-residue certificate is not a bound)."""
    rng = np.random.default_rng(5)
    M1 = 127
    y = 1234.37  # source fd coordinate in lattice units
    for per, n_res in ((M1, M1), (1.0, 2)):
        u = rng.uniform(0.0, per, 200_000)
        z = y - u
        c1 = np.floor(z + 0.5)
        b = z - c1
        r = np.mod(c1, M1).astype(int)
        assert len(np.unique(r)) == n_res
        if n_res == M1:
            h = np.bincount(r, minlength=M1) / u.size
            assert np.abs(h - 1.0 / M1).max() < 4.0 * math.sqrt(1.0 / M1 / u.size) * 2
            # independence: the offset law is the same in the two halves of the residues
            lo, hi = b[r < M1 // 2], b[r >= M1 // 2]
            assert abs(lo.mean() - hi.mean()) < 0.01 and abs(lo.var() - hi.var()) < 0.01


def _load(ll, plan):
    from vernier import plan as P
    data = P.canonical_bytes(plan) if hasattr(P, "canonical_bytes") else json.dumps(plan).encode()
    pp = ll.ffi.new("vn_plan **")
    st = ll.lib.vn_plan_load_json(data, len(data), pp)
    msg = ll.ffi.string(ll.lib.vn_last_error()).decode() if st != 0 else ""
    if st == 0:
        ll.lib.vn_plan_free(pp[0])
    return st, msg


def test_plan_strip_only_on_tree():
    from vernier import lowlevel
    ll = lowlevel.load()
    src = json.loads((ROOT / "tests/data/plans/b1e16.plan.json").read_text())
    assert src["stages"][0]["combine"]["kind"] == "INCOH_TREE"
    p = json.loads(json.dumps(src))
    p["stages"][0]["bank"]["shift"] = "strip"
    assert _load(ll, p) == (0, "")
    bad = json.loads(json.dumps(src))
    bad["stages"][1]["bank"]["shift"] = "strip"
    st, msg = _load(ll, bad)
    assert st != 0 and "strip" in msg
