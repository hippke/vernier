# SPDX-License-Identifier: GPL-3.0-or-later
"""Integration tests: anchored rectangular banks, duplicate-check merge, and tile-grid conventions.
(coherent-stage child steps, [lo, hi] windows; T1 plans) against the integrated C code."""
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, run as runmod, twins_bank as tb

from test_exec_run import mock_plan
from test_integ_abi3 import _decodes

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def _tile(ll, t):
    g = ll.ffi.new("vn_tile_geom *")
    for k in ("f", "fd", "fdd"):
        setattr(g, k, t[k])
    for k in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
        setattr(g, k, t[k])
    return g


def _bank(ll, cp, p, k, t):
    st = ll.ffi.new("vn_stage_spec *", cp.stage(k))
    rng = ll.ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(p["rng"]["seed"], k, 0xFFFFFFFF, 4 if k else 1,
                                                                   st.bank.rng_stream))
    b = ll.ffi.new("vn_bank_tile *")
    assert ll.lib.vn_bank_realise(st, ll.ffi.new("vn_box *", cp.box()), _tile(ll, t), rng, b) == 0
    return st, b


def _max_children(ll, cp, p, k, t):
    """Children of one parent at the previous bank's centre point (vn_children_box), max per parent (pre-clip)."""
    ffi, lib = ll.ffi, ll.lib
    _, pb = _bank(ll, cp, p, k - 1, t)
    st, b = _bank(ll, cp, p, k, t)
    pst = ffi.new("vn_stage_spec *", cp.stage(k - 1))
    a = ffi.new("vn_arena **")
    lib.vn_arena_create(0, a)
    sv = ffi.new("vn_survivors *")
    lib.vn_survivors_alloc(a[0], 1, k - 1, sv)
    for d in range(3):
        sv.t.lam[d][0] = pb.origin[d] + sum(pb.gen[d][j] * pb.shift[j] for j in range(3))
    for d in range(4):
        sv.t.c[d][0] = 0
    sv.t.n, sv.flags[0] = 1, 0
    tpl, mx = ffi.new("vn_templates *"), ffi.new("int64_t *")
    r = lib.vn_children_box(st, b, pst, sv, 0, 1, ffi.new("vn_box *", cp.box()), _tile(ll, t), a[0], tpl, ffi.NULL, mx)
    lib.vn_arena_destroy(a[0])
    return r, mx[0], st.bank.m_max


@pytest.mark.parametrize("path,stages", [("i10/lf128.plan.json", (1, 2)), ("i10/lf128_cert.plan.json", (1, 2)),
                                         ("i40k/p6.plan.json", (1,)), ("i40k/p6_cert.plan.json", (1,))])
def test_t1_windows_give_m_max_children(ll, path, stages):
    """I7b: I10's 16 x 15 and 5 x 3 x 2 windows ([lo, hi] offsets) and I40K's 1 x 3 window: children per parent equal
    the plans' m_max (240, 30, 3) in the bank code."""
    p = json.loads((ROOT / "tests/t1" / path).read_text())
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    t = cp.tile(cp.n_tiles() // 2)
    for k in stages:
        r, mx, m_max = _max_children(ll, cp, p, k, t)
        assert r == 0 and mx == m_max, (path, k, r, mx, m_max)


def test_coherent_child_steps_rule(ll):
    """I7a: children of a COH_SEGCOMB stage on an fftgrid lattice: f step 1/(P T_k), fd step 2 sqrt(m / g_fdfd)."""
    p = json.loads((ROOT / "tests/t1/i10/lf128.plan.json").read_text())
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    for k in (1, 2):
        st, b = cp.stage(k), tb.plan_bank_geom(p, k)
        sp = {s["id"]: s for s in p["spectra"]}[p["stages"][k]["spectra"]]
        T, P = p["stages"][k]["T"], sp["P"]
        assert st.bank.step[0] == 1.0 / (P * T) == b["step"][0]
        assert tuple(st.bank.step) == b["step"] and st.bank.anchored == 0 and not b["anchored"]
        g = np.pi ** 2 * T ** 4 / 180.0
        assert abs(st.bank.step[1] - 2 * np.sqrt(np.pi ** 2 / (12 * P * P) / g)) <= 1e-12 * st.bank.step[1]
    q = json.loads(json.dumps(p))
    q["stages"][1]["bank"]["step"] = [1e-5, 2e-9]                   # explicit override
    assert tuple(lowlevel.Plan(ll, planmod.canonical_bytes(q)).stage(1).bank.step) == (1e-5, 2e-9, 0.0)
    q["stages"][1]["bank"]["win"] = [[3, 1], 0]                     # lo > hi
    assert _decodes(ll, q) == (False, False)


def test_anchored_bank_on_provider_grid(ll):
    """An INCOH_DIRECT fftgrid bank (I40K P6 stage 0) has nodes on the bins f_c + m / (P T_seg) and on the provider's
    column centres, no fd padding, every tile's f_c on one bin grid; twin = C."""
    p = json.loads((ROOT / "tests/t1/i40k/p6.plan.json").read_text())
    p["prep"]["tile"]["df_hz"] = 0.1                                 # several f tiles
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    st0 = cp.stage(0)
    assert st0.bank.anchored == 1
    fb = st0.bank.f_bin_hz
    lo, _ = tb.box_bounds(p["box"])
    tiles = tb.plan_tiles(p)
    assert len(tiles) == cp.n_tiles() > 1
    for t in tiles:
        c = cp.tile(t["id"])
        assert c["f_c"] == t["f_c"]
        u = (c["f_c"] - lo[0]) / fb
        assert abs(u - round(u)) < 1e-6
        _, b = _bank(ll, cp, p, 0, c)
        f0 = b.origin[0] + b.gen[0][0] * b.shift[0]                  # node c = 0, relative to f_c
        assert abs(f0 / fb - round(f0 / fb)) < 1e-6
        step = b.gen[1][1]
        fd0 = c["fd_c"] + b.origin[1] + step * b.shift[1]
        v = (fd0 - lo[1]) / step - 0.5
        assert abs(v - round(v)) < 1e-6                             # column centre
        tw = tb.BankTile(p["stages"][0], p["box"], c, seed=p["rng"]["seed"], **tb.plan_bank_geom(p, 0))
        assert list(b.shift) == tw.shift and list(b.origin) == tw.origin
        n = ll.ffi.new("int64_t *")
        ll.lib.vn_bank_count(b, ll.ffi.new("vn_box *", cp.box()), _tile(ll, c), n)
        assert n[0] == tw.count()


def test_merge_duplicate_check():
    """I5: run.py's merge refuses templates reported by two tiles."""
    cand = {"f": np.array([100.0, 100.0, 100.1]), "fd": np.zeros(3), "fdd": np.zeros(3), "tile": np.array([0, 1, 1])}
    assert runmod.duplicate_candidates(cand) == [(0, 1)]
    cand["tile"] = np.array([0, 0, 1])
    assert runmod.duplicate_candidates(cand) == []


def test_maxplus_needs_anchored_bank(ll):
    p = mock_plan()
    p["stages"][0]["combine"] = {"kind": "MAXPLUS_TRACK"}
    p["stages"][0]["bank"] = {"kind": "a3star", "metric": "semi", "mu": 0.3, "K_max": 1000}
    ok_c, _ = _decodes(ll, p)
    assert ok_c is False
