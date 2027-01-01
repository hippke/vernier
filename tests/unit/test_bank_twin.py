# SPDX-License-Identifier: GPL-3.0-or-later
"""Bank twin = C kernel exactly (gen, shift, origin, integer box, per-column intervals, template counts) and the
children / selector twins. The C entry points (vernier.h, ABI 3, and src/bank/vn_bank_x.h) are reached through ctypes."""
import ctypes as C
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import api
from vernier.twins import REGISTRY
from vernier import twins_bank as tb
from vernier import twins_select as ts

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]

KIND = {"fftgrid": 0, "a3star": 1, "a2star": 2, "rect_fmean": 3, "children": 4}
METRIC = {"none": 0, "coh": 1, "semi": 2}
SHIFT = {"none": 0, "uniform_cell": 1, "nested": 2, "per_segment": 3}
ENCL = {None: 0, "minkowski_ellipsoid": 1, "rect_window": 2, "path_tube": 3, "exact_cell": 4, "pattern": 5}


class SegSel(C.Structure):
    _fields_ = [("kind", C.c_int), ("count", C.c_int32), ("list", C.c_void_p)]


class CombineSpec(C.Structure):
    _fields_ = [(n, C.c_int) for n in ("kind", "variant", "backend", "N", "G", "tree_L", "tree_G_inc", "tree_Ms",
                                       "tree_TF", "delta_minus", "delta_plus", "J", "J_cells", "impl")] + [
        # ABI 5 additive (shared block table)
        ("bt_P", C.c_int), ("bt_shift", C.c_int), ("bt_hr_fd", C.c_double), ("bt_hr_fdd", C.c_double),
        ("bt_seed", C.c_uint64),
        # ABI 5 additive (block statistic: 2f / lmax2)
        ("stat", C.c_int)]


class BankSpec(C.Structure):
    _fields_ = [("kind", C.c_int), ("lattice", C.c_int), ("metric", C.c_int), ("mu", C.c_double), ("shift", C.c_int),
                ("enclosure", C.c_int), ("win", C.c_int32 * 4), ("f_stride_q0", C.c_int32),
                ("contraction", C.c_double), ("m_max", C.c_int64), ("K_max", C.c_int64), ("rng_stream", C.c_uint32),
                # ABI 3 (R1): geometry filled by the plan decoder
                ("f_bin_hz", C.c_double), ("step", C.c_double * 3), ("t_centre", C.c_double),
                ("nest_cell", C.c_double * 3),
                # ABI 3 (I7b, I4)
                ("win_lo", C.c_int32 * 4), ("win_hi", C.c_int32 * 4), ("anchored", C.c_int32),
                # ABI 5 additive: A3* orientation
                ("orient", C.c_int32),
                # additive: pattern children
                ("pattern_k", C.c_int32), ("pattern_M", C.c_int32), ("pattern", C.c_void_p),
                ("pattern_tmax", C.c_double)]


class SelectSpec(C.Structure):
    _fields_ = [("kind", C.c_int), ("x", C.c_float), ("q", C.c_double), ("dof", C.c_int32), ("alpha", C.c_double),
                ("cap_per_tile", C.c_int64), ("cap_per_cluster", C.c_int64), ("overflow", C.c_int),
                ("cluster_radius", C.c_int32 * 4)]


class StageSpec(C.Structure):
    _fields_ = [("k", C.c_int32), ("T", C.c_double), ("L", C.c_double), ("N", C.c_int32), ("spectra", C.c_int32),
                ("segments", SegSel), ("combine", CombineSpec), ("bank", BankSpec), ("select", SelectSpec)]


class Box(C.Structure):
    _fields_ = [("sky", C.c_double * 2), ("ref_time_gps", C.c_double), ("f", C.c_double * 2), ("fd_rule", C.c_int),
                ("fd", C.c_double * 2), ("tau_s", C.c_double), ("fdd_rule", C.c_int), ("fdd", C.c_double * 2),
                ("fdd_k_hi", C.c_double), ("fdd_n", C.c_double * 2), ("rect_at_fmax", C.c_int32),
                ("pad_r2", C.c_int32), ("tau_fdd_s", C.c_double),
                # full vn_box (ABI 5 source / orbit, curved region, age-consistent cap): zero-initialised, so C never reads past the struct
                ("source", C.c_int), ("orb_a", C.c_double * 2), ("orb_tasc", C.c_double * 2),
                ("orb_porb", C.c_double * 2), ("fdd_curved", C.c_int32), ("fdd_age_tau_s", C.c_double)]


class TileGeom(C.Structure):
    _fields_ = [("id", C.c_int64), ("f", C.c_double * 2), ("fd", C.c_double * 2), ("fdd", C.c_double * 2),
                ("f_c", C.c_double), ("fd_c", C.c_double), ("fdd_c", C.c_double), ("band_hz", C.c_double),
                ("read_lo_hz", C.c_double), ("read_hi_hz", C.c_double), ("sky_patch", C.c_int32)]


class BankTile(C.Structure):
    _fields_ = [("kind", C.c_int), ("ndim", C.c_int32), ("gen", (C.c_double * 3) * 3), ("origin", C.c_double * 3),
                ("shift", C.c_double * 3), ("lo", C.c_int32 * 4), ("hi", C.c_int32 * 4), ("shift_id", C.c_uint32),
                ("anchored", C.c_int32), ("orient", C.c_int32),
                ("is_pattern", C.c_int32), ("pat_cover_Q", (C.c_double * 3) * 3)]


class Rng(C.Structure):
    _fields_ = [("key", C.c_uint32 * 2), ("ctr2", C.c_uint32), ("ctr3", C.c_uint32)]


class Geom(C.Structure):
    _fields_ = [("f_bin_hz", C.c_double), ("step", C.c_double * 3), ("t_centre", C.c_double),
                ("nest_cell", C.c_double * 3)]


def with_geom(cst, g):
    """Copy of the stage with the R1 geometry fields of its bank set from g (ABI 3), or cleared for g = None."""
    s = StageSpec.from_buffer_copy(cst)
    s.bank.f_bin_hz = g.f_bin_hz if g else 0.0
    s.bank.t_centre = g.t_centre if g else 0.0
    for d in range(3):
        s.bank.step[d] = g.step[d] if g else 0.0
        s.bank.nest_cell[d] = g.nest_cell[d] if g else 0.0
    return s


@pytest.fixture(scope="module")
def lib():
    L = api.load_library()
    L.vn_bank_realise.argtypes = [C.POINTER(StageSpec), C.POINTER(Box), C.POINTER(TileGeom), C.POINTER(Rng),
                                  C.POINTER(BankTile)]
    L.vn_bank_count.argtypes = [C.POINTER(BankTile), C.POINTER(Box), C.POINTER(TileGeom), C.POINTER(C.c_int64)]
    L.vn_bank_column.argtypes = [C.POINTER(BankTile), C.POINTER(Box), C.POINTER(TileGeom), C.POINTER(C.c_int32),
                                 C.POINTER(C.c_int32), C.POINTER(C.c_int32), C.POINTER(C.c_int32)]
    L.vn_children_enclosure.argtypes = [C.POINTER(StageSpec), C.POINTER(BankTile), C.POINTER(StageSpec),
                                        C.POINTER((C.c_double * 3) * 3)]
    L.vn_rng_stream_make.restype = Rng
    L.vn_rng_stream_make.argtypes = [C.c_uint64, C.c_uint32, C.c_uint32, C.c_int, C.c_uint32]
    return L


def c_box(box):
    b = Box()
    b.f[0], b.f[1] = box["f"]
    b.ref_time_gps = box["ref_time_gps"]
    fd, fdd = box["fd"], box["fdd"]
    if fd["rule"] == "range":
        b.fd_rule, b.fd[0], b.fd[1] = 0, fd["lo"], fd["hi"]
    else:
        b.fd_rule = 1
    b.tau_s = tb.box_tau(box)
    if fdd["rule"] == "range":
        b.fdd_rule, b.fdd[0], b.fdd[1] = 0, fdd["lo"], fdd["hi"]
    elif fdd["rule"] == "age":
        b.fdd_rule, b.fdd_k_hi, b.tau_fdd_s = 1, fdd["k_hi"], fdd["tau_s"]
    else:
        b.fdd_rule, b.fdd_n[0], b.fdd_n[1] = 2, fdd["n_lo"], fdd["n_hi"]
    b.rect_at_fmax = int(bool(box.get("rect_at_fmax", False)))
    b.pad_r2 = int(box.get("pad", "R2") == "R2")
    return b


def c_stage(st):
    s = StageSpec()
    s.k, s.T, s.L, s.N = st["k"], st["T"], st["L"], st["N"]
    b = st["bank"]
    s.bank.kind = KIND[b["kind"]]
    s.bank.lattice = KIND[b.get("lattice", b["kind"] if b["kind"] != "children" else "a3star")]
    s.bank.metric = METRIC[b.get("metric", "none")]
    s.bank.mu = b.get("mu", 0.0)
    s.bank.shift = SHIFT[b.get("shift", "none")]
    s.bank.enclosure = ENCL[b.get("enclosure")]
    for i, w in enumerate(b.get("win", [])):
        s.bank.win[i] = w
    s.bank.f_stride_q0 = b.get("f_stride_q0", 0)
    s.bank.contraction = b.get("contraction", 0.0)
    s.bank.m_max = b.get("m_max", 0)
    s.bank.rng_stream = b.get("rng_stream", 0)
    s.bank.orient = 1 if str(b.get("orient", "100")) == "111" else 0
    return s


def c_tile(t):
    g = TileGeom()
    g.f[0], g.f[1] = t["f"]
    g.fd[0], g.fd[1] = t["fd"]
    g.fdd[0], g.fdd[1] = t["fdd"]
    g.f_c, g.fd_c, g.fdd_c = t["f_c"], t["fd_c"], t["fdd_c"]
    return g


def tiles(box, nf, nd):
    lo, hi = tb.box_bounds(box)
    out = []
    df, dd = (hi[0] - lo[0]) / nf, (hi[1] - lo[1]) / nd
    for i in range(nf):
        for j in range(nd):
            f = (lo[0] if i == 0 else lo[0] + df * i, hi[0] if i == nf - 1 else lo[0] + df * (i + 1))
            fd = (lo[1] if j == 0 else lo[1] + dd * j, hi[1] if j == nd - 1 else lo[1] + dd * (j + 1))
            out.append(dict(f=f, fd=fd, fdd=(lo[2], hi[2]), f_c=0.5 * (f[0] + f[1]), fd_c=0.5 * (fd[0] + fd[1]),
                            fdd_c=0.5 * (lo[2] + hi[2])))
    return out


PLAN = json.loads((ROOT / "examples/plans/i100_s24a.plan.json").read_text())


def configs():
    box = dict(PLAN["box"])
    narrow = dict(box, f=[200.0, 200.002])
    slanted = dict(narrow, rect_at_fmax=False, fd={"rule": "age", "tau_s": 1.0e9},
                   fdd={"rule": "range", "lo": 0.0, "hi": 2e-18})
    unpadded = dict(narrow, pad="none")
    brk = dict(narrow, fd={"rule": "range", "lo": -2e-9, "hi": -1e-9}, fdd={"rule": "braking", "n_lo": 2.0, "n_hi": 7.0})
    s0, s1, s2 = PLAN["stages"]
    fb = 1.0 / (2 * 129600.0)
    s0q = json.loads(json.dumps(s0))
    s0q["bank"]["f_stride_q0"] = 1
    a2 = dict(k=0, T=864000.0, L=864000.0, N=1, bank=dict(kind="a2star", metric="coh", mu=0.3, shift="uniform_cell"))
    fg = dict(k=0, T=7200.0, L=172800.0, N=24, bank=dict(kind="fftgrid", shift="uniform_cell"))
    rf = dict(fg, bank=dict(kind="rect_fmean", shift="uniform_cell"))
    yield "a3star semi contraction", s0, box, 0.0, {}, (1, 1)
    yield "a3star semi f_bin stride", s0, narrow, fb, {}, (3, 2)
    yield "a3star semi q0=1", s0q, narrow, fb, {}, (2, 1)
    yield "a3star semi slanted", s0, slanted, fb, {}, (2, 2)
    two_tau = dict(narrow, rect_at_fmax=False, fd={"rule": "range", "lo": -2e-9, "hi": 0.0},
                   fdd={"rule": "age", "k_hi": 5.0, "tau_s": 3.0e9})
    two_tau = dict(two_tau, fd={"rule": "age", "tau_s": 2.0e11})
    yield "a3star separate fdd age (B3)", s0, two_tau, fb, {}, (2, 2)
    yield "a3star semi unpadded", s0, unpadded, fb, {}, (2, 1)
    yield "a3star braking", s0, brk, fb, {}, (1, 1)
    yield "a3star semi t_centre", s0, narrow, fb, {"t_centre": 4.0e5}, (2, 1)
    # [111]-oriented stage-0 A3* (orient '111'): same contraction / stride / slanted / t_centre cases
    o0 = json.loads(json.dumps(s0))
    o0["bank"]["orient"] = "111"
    o0q = json.loads(json.dumps(s0q))
    o0q["bank"]["orient"] = "111"
    fo1, fo2 = fb / 1.6, fb / 2.6          # [111] step / f_bin = 1.5 (q = 1) and 2.4 (q = 2); fb itself is < 1 bin
    yield "a3star orient111 contraction", o0, box, 0.0, {}, (1, 1)
    yield "a3star orient111 f_bin stride", o0, narrow, fo1, {}, (3, 2)
    yield "a3star orient111 f_bin stride q2", o0, narrow, fo2, {}, (2, 1)
    yield "a3star orient111 q0=1", o0q, narrow, fo1, {}, (2, 1)
    yield "a3star orient111 slanted", o0, slanted, fo1, {}, (2, 2)
    yield "a3star orient111 braking", o0, brk, fo1, {}, (1, 1)
    yield "a3star orient111 t_centre", o0, narrow, fo1, {"t_centre": 4.0e5}, (2, 1)
    yield "a3star coh children", s2, narrow, 0.0, {}, (1, 1)
    yield "a2star coh", a2, narrow, 0.0, {}, (2, 2)
    yield "fftgrid", fg, narrow, 0.0, {"step": (1 / 14400.0, 2e-12, 0.0)}, (2, 2)
    yield "rect_fmean", rf, narrow, 0.0, {"step": (1 / 14400.0, 2e-12, 4e-18)}, (2, 1)


@pytest.mark.parametrize("cfg", list(configs()), ids=[c[0] for c in configs()])
def test_bank_twin_exact(lib, cfg):
    name, st, box, fbin, extra, (nf, nd) = cfg
    cbox, cst = c_box(box), c_stage(st)
    for k, t in enumerate(tiles(box, nf, nd)):
        g = Geom()
        g.f_bin_hz = fbin
        for d, v in enumerate(extra.get("step", (0.0, 0.0, 0.0))):
            g.step[d] = v
        g.t_centre = extra.get("t_centre", 0.0)
        purpose = 4 if st["bank"]["kind"] == "children" else 1
        rng = lib.vn_rng_stream_make(7, st["k"], 0xFFFFFFFF, purpose, st["bank"].get("rng_stream", 0))
        out = BankTile()
        ct = c_tile(t)
        assert lib.vn_bank_realise(C.byref(with_geom(cst, g)), C.byref(cbox), C.byref(ct), C.byref(rng),
                                   C.byref(out)) == 0, name
        tw = tb.BankTile(st, box, t, seed=7, f_bin_hz=fbin, step=extra.get("step", (0.0, 0.0, 0.0)),
                         t_centre=extra.get("t_centre", 0.0))
        assert [[out.gen[i][j] for j in range(3)] for i in range(3)] == tw.gen
        assert out.orient == getattr(tw, "orient", 0)
        assert list(out.shift) == tw.shift
        assert list(out.origin) == tw.origin
        assert list(out.lo) == tw.lo and list(out.hi) == tw.hi
        if st["bank"]["kind"] == "children":
            continue
        n = C.c_int64()
        assert lib.vn_bank_count(C.byref(out), C.byref(cbox), C.byref(ct), C.byref(n)) == 0
        assert n.value == tw.count() and n.value > 0, name
        if k == 0 and n.value < 3_000_000:
            # column by column
            N1, N2 = tw.columns()
            ok, L, H = tw.column_ranges(N1, N2)
            nt = tw.region["nt"]
            step = 2 if tw.parity else 1
            sel = np.linspace(0, len(N1) - 1, min(len(N1), 400)).astype(int)
            for i in sel:
                cr = (C.c_int32 * 3)(int(N1[i] - nt[1]), int(N2[i] - nt[2]), 0)
                lo, hi, sp = C.c_int32(), C.c_int32(), C.c_int32()
                assert lib.vn_bank_column(C.byref(out), C.byref(cbox), C.byref(ct), cr, C.byref(lo), C.byref(hi),
                                          C.byref(sp)) == 0
                if ok[i]:
                    assert (lo.value, hi.value, sp.value) == (L[i] - nt[0], H[i] - nt[0], step)
                else:
                    assert lo.value > hi.value


def test_bank_twin_registry():
    for k in ("a3star", "a2star", "fftgrid", "rect_fmean", "children"):
        assert k in REGISTRY
    st = PLAN["stages"][0]
    box = dict(PLAN["box"], f=[200.0, 200.002])
    t = tiles(box, 2, 1)
    tw = REGISTRY["a3star"](st["bank"], {"stage": st, "box": box, "tiles": t, "seed": 7,
                                         "geom": {"f_bin_hz": 1 / 259200.0}})
    c = tw.counts()
    assert c["templates"] == sum(c["templates_per_tile"]) > 0
    lb = tw.miss_law(0, 0)
    assert abs(float(lb(0.6)) - 4 * math.pi / 3 * 0.6 ** 1.5 / tb.VCELL1) < 1e-12


def test_children_twin(lib):
    box = dict(PLAN["box"], f=[200.0, 200.002])
    t = tiles(box, 1, 1)[0]
    s0, s1, s2 = PLAN["stages"]
    for child, parent, mean_c in ((s1, s0, 529.03), (s2, s1, None)):
        bt = tb.BankTile(child, box, t, seed=11)
        cst, pst = c_stage(child), c_stage(parent)
        rng = lib.vn_rng_stream_make(11, child["k"], 0xFFFFFFFF, 4, child["bank"]["rng_stream"])
        cb = BankTile()
        assert lib.vn_bank_realise(C.byref(with_geom(cst, None)), C.byref(c_box(box)), C.byref(c_tile(t)),
                                   C.byref(rng), C.byref(cb)) == 0
        E = ((C.c_double * 3) * 3)()
        assert lib.vn_children_enclosure(C.byref(cst), C.byref(cb), C.byref(pst), E) == 0
        Ec, nd, _ = tb.enclosure_c(bt, parent)
        g = bt.gen
        Ep = np.array(g) @ np.array(Ec) @ np.array(g).T
        assert np.allclose(np.array([[E[i][j] for j in range(3)] for i in range(3)]), Ep, rtol=1e-12, atol=0)
        e = tb.children_expected(bt, parent)
        m = tb.children_bound(bt, parent)
        assert e < m <= child["bank"]["m_max"]
        if mean_c:
            assert abs(e - mean_c) / mean_c < 0.01   # C test_bank: measured mean 529.03 over 2000 parents
    tw = REGISTRY["children"](s1["bank"], {"stage": s1, "box": box, "tiles": [t], "parent_stage": s0,
                                           "n_parents": 100})
    c = tw.counts()
    assert c["m_max"] >= 541 and abs(c["units"]["child"] - 100 * c["children_expected"]) < 1e-9


def test_philox_twin(lib):
    lib.vn_rng_u01.restype = C.c_double
    lib.vn_rng_u01.argtypes = [C.POINTER(Rng), C.c_uint64]
    r = lib.vn_rng_stream_make(123456789012345, 3, 17, 4, 9)
    s = tb.rng_stream(123456789012345, 3, 17, "child_shift", 9)
    assert (r.key[0], r.key[1], r.ctr2, r.ctr3) == s
    for i in (0, 1, 2, 2 ** 33 + 5):
        assert lib.vn_rng_u01(C.byref(r), i) == tb.rng_u01(s, i)


def test_select_twin():
    for k in ("chi2_tail", "fixed", "union_final", "empirical"):
        assert k in REGISTRY
    s0 = PLAN["stages"][0]["select"]
    tw = REGISTRY["chi2_tail"](s0, {"templates": 4.29e8, "n_tiles": 1})
    q = tw.null_tail()
    # plan: x0 = 176.77757 is the chi2_96 threshold of q = 1e-6; the guard lowers x by 1e-6 relative
    assert 1e-6 <= q < 1.0001e-6
    assert abs(tw.null_tail(exact=True) - q) / q < 1e-8
    terms = tw.cap_terms()
    assert terms and terms[0]["cap"] == "per_tile" and abs(terms[0]["value"] - 4.29e8 * q / 200000) < 1e-12
    assert ts.guarded(176.77757) < 176.77757
    with pytest.raises(NotImplementedError):
        REGISTRY["empirical"]({"kind": "empirical", "x": 1.0}, {}).null_tail()


def test_orient111_expansion_refused(lib):
    """An f_bin wider than the [111] f step cannot be realised (an expansion breaks the covering):
    the C kernel returns VN_EINVAL and the twin raises."""
    s0 = json.loads(json.dumps(PLAN["stages"][0]))
    s0["bank"]["orient"] = "111"
    box = dict(PLAN["box"], f=[200.0, 200.002])
    fb = 1.0 / (2 * 129600.0)
    t = tiles(box, 1, 1)[0]
    g = Geom()
    g.f_bin_hz = fb
    rng = lib.vn_rng_stream_make(7, 0, 0xFFFFFFFF, 1, 0)
    out = BankTile()
    assert lib.vn_bank_realise(C.byref(with_geom(c_stage(s0), g)), C.byref(c_box(box)), C.byref(c_tile(t)),
                               C.byref(rng), C.byref(out)) != 0
    with pytest.raises(ValueError):
        tb.BankTile(s0, box, t, seed=7, f_bin_hz=fb)
