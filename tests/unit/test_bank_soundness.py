# SPDX-License-Identifier: GPL-3.0-or-later
"""Soundness regression tests (children.c u2 radix-5 bit-spill; B2 bank realisability in Python & C).

All tests are fast (< 1 s, @pytest.mark.smoke), parallel-safe, and fail on main (6a61837).
"""
import copy
import math

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, planner_shapes as ps, twins_bank as tb

pytestmark = pytest.mark.smoke


def _make_rect_stage_plan():
    """Minimal 2-stage fftgrid rect_window plan whose stage 1 has c2_span > 200,000 (> 65536)."""
    T0 = 7883449.427027027
    T1 = 31535923.200000003
    T_fine = 2125.491891891892
    return {
        "schema": "vernier-plan/1",
        "box": {
            "sky": {"ra": 6.1237, "dec": 1.0267},
            "ref_time_gps": 1384743618.0,
            "f": [20.0, 1500.0],
            "fd": {"rule": "age", "tau_s": 10414008000.0},
            "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": 10414008000.0},
            "rect_at_fmax": True,
            "pad": "R2",
        },
        "data": {
            "detectors": ["H1", "L1"],
            "window_gps": [1368975618.0, 1400511618.0],
            "T_read": 31536000.0,
            "T_sft": 1800.0,
            "layout_sha256": None,
            "noise": "known",
            "line_mask_sha256": None,
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": False,
            "tile": {"df_hz": 0.002, "halo_hz": "auto", "dfd": 2.883081300764723e-10},
        },
        "spectra": [
            {
                "id": "fine",
                "kind": "fstat_seg",
                "emit": "complex",
                "T_seg": T_fine,
                "segments": {"select": "all", "count": 14837},
                "P": 16,
                "cols": {"fd": 1, "fdd": 1},
                "pad_bins": 4,
                "subbin_shift": "none",
                "storage": "f32",
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": T0,
                "L": 4.0 * T0,
                "N": 4,
                "spectra": "fine",
                "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 3709},
                "bank": {
                    "kind": "fftgrid",
                    "shift": "uniform_cell",
                    "step": [7.928001641734351e-09, 8.935446822149351e-16, 1.5318732685722954e-22],
                    "rng_stream": 0,
                },
                "select": {"kind": "chi2_tail", "dof": 16, "q": 1e-9, "x": 74.0},
            },
            {
                "k": 1,
                "T": T1,
                "L": T1,
                "N": 1,
                "spectra": "fine",
                "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 14837},
                "bank": {
                    "kind": "children",
                    "lattice": "fftgrid",
                    "shift": "uniform_cell",
                    "enclosure": "rect_window",
                    "win": [3, 2, 2],
                    "m_max": 175,
                    "rng_stream": 1,
                },
                "select": {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 100.0},
            },
        ],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
        "cost": {"price_set": "paper-V2", "objective": "b_incl", "max_ram_bytes": 8000000000},
    }


def _make_minkowski_a3star_plan():
    """Minimal 2-stage A3* minkowski_ellipsoid plan at 1500 Hz whose stage 1 has c2_span > 90,000 (> 65536)."""
    T_seg = 156934.0
    T0 = 40 * T_seg
    T1 = 200 * T_seg
    return {
        "schema": "vernier-plan/1",
        "box": {
            "sky": {"ra": 6.1237, "dec": 1.0267},
            "ref_time_gps": 1384743618.0,
            "f": [1499.99, 1500.0],
            "fd": {"rule": "age", "tau_s": 10414008000.0},
            "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": 10414008000.0},
            "rect_at_fmax": True,
            "pad": "R2",
        },
        "data": {
            "detectors": ["H1", "L1"],
            "window_gps": [1368975618.0, 1400511618.0],
            "T_read": 31536000.0,
            "T_sft": 1800.0,
            "layout_sha256": None,
            "noise": "known",
            "line_mask_sha256": None,
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": False,
            "tile": {"df_hz": 0.0101, "halo_hz": "auto"},
        },
        "spectra": [
            {
                "id": "fine",
                "kind": "fstat_seg",
                "emit": "complex",
                "T_seg": T_seg,
                "segments": {"select": "all", "count": 200},
                "P": 4,
                "cols": {"fd": 1, "fdd": 1},
                "pad_bins": 4,
                "subbin_shift": "none",
                "storage": "f32",
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": T0,
                "L": T1,
                "N": 5,
                "spectra": "fine",
                "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 40},
                "bank": {"kind": "a3star", "metric": "semi", "mu": 0.15, "shift": "uniform_cell", "rng_stream": 0},
                "select": {"kind": "chi2_tail", "dof": 20, "q": 1e-8, "x": 70.0},
            },
            {
                "k": 1,
                "T": T1,
                "L": T1,
                "N": 1,
                "spectra": "fine",
                "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 200},
                "bank": {
                    "kind": "children",
                    "lattice": "a3star",
                    "metric": "coh",
                    "mu": 0.05,
                    "shift": "uniform_cell",
                    "enclosure": "minkowski_ellipsoid",
                    "m_max": 20000,
                    "rng_stream": 1,
                },
                "select": {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 120.0},
            },
        ],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
        "cost": {"price_set": "paper-V2", "objective": "b_incl", "max_ram_bytes": 8000000000},
    }


def _make_k1_coh_plan(P=2, mu=0.05269, contraction=None, f_stride_q0=None, lattice="a3star", variant="span_fft"):
    bank = {"kind": lattice, "metric": "coh", "mu": float(mu), "shift": "uniform_cell", "rng_stream": 0}
    if contraction is not None:
        bank["contraction"] = float(contraction)
    if f_stride_q0 is not None:
        bank["f_stride_q0"] = int(f_stride_q0)
    return {
        "schema": "vernier-plan/1",
        "box": {
            "sky": {"ra": 6.1237, "dec": 1.0267},
            "ref_time_gps": 1384743618.0,
            "f": [20.0, 20.01],
            "fd": {"rule": "age", "tau_s": 10414008000.0},
            "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": 10414008000.0},
            "rect_at_fmax": True,
            "pad": "R2",
        },
        "data": {
            "detectors": ["H1", "L1"],
            "window_gps": [1368975618.0, 1400511618.0],
            "T_read": 31536000.0,
            "T_sft": 1800.0,
            "layout_sha256": None,
            "noise": "known",
            "line_mask_sha256": None,
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": False,
            "tile": {"df_hz": 0.0101, "halo_hz": "auto"},
        },
        "spectra": [
            {
                "id": "coarse",
                "kind": "coh_span",
                "emit": "complex",
                "T_seg": 31536000.0,
                "segments": {"select": "central", "count": 1},
                "P": int(P),
                "subbin_shift": "none",
                "storage": "f32",
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": 31536000.0,
                "L": 31536000.0,
                "N": 1,
                "spectra": "coarse",
                "combine": {"kind": "COH_DIRECT", "variant": variant},
                "bank": bank,
                "select": {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 130.0},
            }
        ],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
        "cost": {"price_set": "paper-V2", "objective": "b_incl", "max_ram_bytes": 8000000000},
    }


def _c_bank_realise_status(ll, plan_doc, stage_k=0):
    ffi = ll.ffi
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan_doc))
    st = ffi.new("vn_stage_spec *", cp.stage(stage_k))
    box = ffi.new("vn_box *", cp.box())
    tg = ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp.ptr, ffi.NULL, 0, tg), "vn_plan_tile")
    rng = ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(4711, stage_k, 0, 1, stage_k))
    cb = ffi.new("vn_bank_tile *")
    return int(ll.lib.vn_bank_realise(st, box, tg, rng, cb))


# --------------------------------------------------------------------------------------------------- B1 tests
def test_b1_rect_window_wide_c2_no_corruption_or_econform(vernier_lib):
    """B1: children_rect_fast hash+radix pass sh=16 must mask u2 to 5 bits (not spill into u1).

    On main (6a61837), span2 >= 65536 with u_cnt > 96 and area_b > 65536 corrupts keys, emits duplicates,
    drops real children, and drives per-parent child counts above m_max=175 (VN_ECONFORM).
    """
    ll = vernier_lib
    ffi = ll.ffi
    plan = _make_rect_stage_plan()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    st0 = ffi.new("vn_stage_spec *", cp.stage(0))
    st1 = ffi.new("vn_stage_spec *", cp.stage(1))
    box = ffi.new("vn_box *", cp.box())
    tg = ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp.ptr, ffi.NULL, 0, tg), "vn_plan_tile")
    rng = ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(4711, 1, 0, 1, 1))
    cb = ffi.new("vn_bank_tile *")
    ll.check(ll.lib.vn_bank_realise(st1, box, tg, rng, cb), "vn_bank_realise")
    assert cb.hi[2] - cb.lo[2] > 65536

    n_par = 40
    ar = ffi.new("vn_arena **")
    ll.check(ll.lib.vn_arena_create(0, ar), "arena")
    try:
        P = ffi.new("vn_survivors *")
        ll.check(ll.lib.vn_survivors_alloc(ar[0], n_par, 0, P), "surv")
        P.t.n = n_par
        for i in range(n_par):
            c0 = 0
            c1 = (i % 10) * 100 + (i % 7) + 1  # nonzero low 3 bits of u1
            c2 = (i // 10) * 30000 - 40000      # span2 = 90000 >= 65536
            P.t.lam[0][i] = cb.origin[0] + cb.gen[0][0] * (c0 + cb.shift[0])
            P.t.lam[1][i] = cb.origin[1] + cb.gen[1][1] * (c1 + cb.shift[1])
            P.t.lam[2][i] = cb.origin[2] + cb.gen[2][2] * (c2 + cb.shift[2])
            P.flags[i] = 0

        out = ffi.new("vn_templates *")
        cnt = ffi.new("vn_counters *")
        mx = ffi.new("int64_t *")
        rc = ll.lib.vn_children_box(st1, cb, st0, P, 0, n_par, box, tg, ar[0], out, cnt, mx)
        assert rc == 0
        assert mx[0] == 175
        assert out.n == n_par * 175

        c0 = np.frombuffer(ffi.buffer(out.c[0], out.n * 4), dtype=np.int32)
        c1 = np.frombuffer(ffi.buffer(out.c[1], out.n * 4), dtype=np.int32)
        c2 = np.frombuffer(ffi.buffer(out.c[2], out.n * 4), dtype=np.int32)
        par = np.frombuffer(ffi.buffer(out.parent, out.n * 8), dtype=np.int64)
        pts = list(zip(c0.tolist(), c1.tolist(), c2.tolist()))
        assert len(set(pts)) == out.n
        assert all(pts[j] < pts[j + 1] for j in range(len(pts) - 1))
        counts = np.bincount(par, minlength=n_par)
        assert int(counts.max()) == 175
        assert int(counts.min()) == 175
    finally:
        ll.lib.vn_arena_destroy(ar[0])


def test_b1_rect_window_wide_c2_overlapping_first_parent_wins(vernier_lib):
    """B1: overlapping parents with wide c2 span preserve exact dedup & first-parent-wins ordering."""
    ll = vernier_lib
    ffi = ll.ffi
    plan = _make_rect_stage_plan()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    st0 = ffi.new("vn_stage_spec *", cp.stage(0))
    st1 = ffi.new("vn_stage_spec *", cp.stage(1))
    box = ffi.new("vn_box *", cp.box())
    tg = ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp.ptr, ffi.NULL, 0, tg), "vn_plan_tile")
    rng = ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(4711, 1, 0, 1, 1))
    cb = ffi.new("vn_bank_tile *")
    ll.check(ll.lib.vn_bank_realise(st1, box, tg, rng, cb), "vn_bank_realise")

    # Mix overlapping clusters at both c2 extremes so dedup + radix5 sh=16 both fire.
    centers = []
    for k in range(25):
        centers.append((0, 100 + (k % 5) * 2, -40000 + (k // 5)))
    for k in range(25):
        centers.append((0, 900 + (k % 5) * 2 + 1, 50000 + (k // 5)))
    n_par = len(centers)

    expected = {}
    for pi, (r0, r1, r2) in enumerate(centers):
        for dc0 in range(-3, 4):
            for dc1 in range(-2, 3):
                for dc2 in range(-2, 3):
                    key = (r0 + dc0, r1 + dc1, r2 + dc2)
                    if key not in expected:
                        expected[key] = pi

    ar = ffi.new("vn_arena **")
    ll.check(ll.lib.vn_arena_create(0, ar), "arena")
    try:
        P = ffi.new("vn_survivors *")
        ll.check(ll.lib.vn_survivors_alloc(ar[0], n_par, 0, P), "surv")
        P.t.n = n_par
        for i, (r0, r1, r2) in enumerate(centers):
            P.t.lam[0][i] = cb.origin[0] + cb.gen[0][0] * (r0 + cb.shift[0])
            P.t.lam[1][i] = cb.origin[1] + cb.gen[1][1] * (r1 + cb.shift[1])
            P.t.lam[2][i] = cb.origin[2] + cb.gen[2][2] * (r2 + cb.shift[2])
            P.flags[i] = 0

        out = ffi.new("vn_templates *")
        cnt = ffi.new("vn_counters *")
        mx = ffi.new("int64_t *")
        rc = ll.lib.vn_children_box(st1, cb, st0, P, 0, n_par, box, tg, ar[0], out, cnt, mx)
        assert rc == 0
        assert out.n == len(expected)
        c0 = np.frombuffer(ffi.buffer(out.c[0], out.n * 4), dtype=np.int32)
        c1 = np.frombuffer(ffi.buffer(out.c[1], out.n * 4), dtype=np.int32)
        c2 = np.frombuffer(ffi.buffer(out.c[2], out.n * 4), dtype=np.int32)
        par = np.frombuffer(ffi.buffer(out.parent, out.n * 8), dtype=np.int64)
        got = [(int(c0[j]), int(c1[j]), int(c2[j]), int(par[j])) for j in range(out.n)]
        ref = [(k[0], k[1], k[2], v) for k, v in sorted(expected.items())]
        assert got == ref
    finally:
        ll.lib.vn_arena_destroy(ar[0])


def test_b1_minkowski_a3star_wide_c2_no_corruption(vernier_lib):
    """B1: sort_dedup_packed_u64 (minkowski_ellipsoid A3*) sh=16 must mask u2 to 5 bits.

    On main (6a61837), wide c2 span (>= 65536) in a single c0 bucket drops ~18% of A3* children and emits duplicates.
    """
    ll = vernier_lib
    ffi = ll.ffi
    plan = _make_minkowski_a3star_plan()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    st0 = ffi.new("vn_stage_spec *", cp.stage(0))
    st1 = ffi.new("vn_stage_spec *", cp.stage(1))
    box = ffi.new("vn_box *", cp.box())
    tg = ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp.ptr, ffi.NULL, 0, tg), "vn_plan_tile")
    rng = ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(4711, 1, 0, 1, 1))
    cb = ffi.new("vn_bank_tile *")
    ll.check(ll.lib.vn_bank_realise(st1, box, tg, rng, cb), "vn_bank_realise")
    assert cb.hi[2] - cb.lo[2] > 65536

    n_par = 10
    ar = ffi.new("vn_arena **")
    ll.check(ll.lib.vn_arena_create(0, ar), "arena")
    try:
        P = ffi.new("vn_survivors *")
        ll.check(ll.lib.vn_survivors_alloc(ar[0], n_par, 0, P), "surv")
        P.t.n = n_par
        for i in range(n_par):
            c0 = 0
            c1 = max(cb.lo[1] + 500, min(cb.hi[1] - 500, (i * 100 + 2 * (i % 4)) * 2)) & ~1
            c2 = ((cb.lo[2] + 500) if i < n_par // 2 else (cb.hi[2] - 500)) & ~1
            x0, x1, x2 = c0 + cb.shift[0], c1 + cb.shift[1], c2 + cb.shift[2]
            P.t.lam[0][i] = cb.origin[0] + cb.gen[0][0] * x0 + cb.gen[0][1] * x1 + cb.gen[0][2] * x2
            P.t.lam[1][i] = cb.origin[1] + cb.gen[1][1] * x1 + cb.gen[1][2] * x2
            P.t.lam[2][i] = cb.origin[2] + cb.gen[2][2] * x2
            P.flags[i] = 0

        out = ffi.new("vn_templates *")
        cnt = ffi.new("vn_counters *")
        mx = ffi.new("int64_t *")
        rc = ll.lib.vn_children_box(st1, cb, st0, P, 0, n_par, box, tg, ar[0], out, cnt, mx)
        assert rc == 0
        assert out.n > 0
        c0 = np.frombuffer(ffi.buffer(out.c[0], out.n * 4), dtype=np.int32)
        c1 = np.frombuffer(ffi.buffer(out.c[1], out.n * 4), dtype=np.int32)
        c2 = np.frombuffer(ffi.buffer(out.c[2], out.n * 4), dtype=np.int32)
        par = np.frombuffer(ffi.buffer(out.parent, out.n * 8), dtype=np.int64)
        pts = list(zip(c0.tolist(), c1.tolist(), c2.tolist()))
        assert len(set(pts)) == out.n
        assert all(pts[j] < pts[j + 1] for j in range(len(pts) - 1))
        counts = np.bincount(par, minlength=n_par)
        assert int(counts.max()) <= mx[0]
    finally:
        ll.lib.vn_arena_destroy(ar[0])


# --------------------------------------------------------------------------------------------------- B2 tests
def test_b2_unify0543_no_contraction_fails_closed_python_and_c(vernier_lib):
    """B2: COH_DIRECT/span_fft A3* with P=2, mu=0.05269 and omitted contraction must fail closed in Python and C."""
    plan = _make_k1_coh_plan(P=2, mu=0.05269, contraction=None, f_stride_q0=None, lattice="a3star", variant="span_fft")
    t0 = tb.plan_tiles(plan, [0])[0]
    g0 = tb.plan_bank_geom(plan, 0)
    with pytest.raises(ValueError, match="integer stride larger than the lattice step"):
        tb.BankTile(plan["stages"][0], plan["box"], t0, **g0)

    # final_size_bound must fail closed (inf), matching ss-k1coh-e2650..e2700
    fsb = ps.final_size_bound(plan, plan["stages"][0]["select"]["x"])
    assert math.isinf(fsb[0])

    # C bank builder must agree and reject with VN_EINVAL (2)
    assert _c_bank_realise_status(vernier_lib, plan, 0) != 0


def test_b2_other_unrealisable_bank_kinds_fail_closed_python_and_c(vernier_lib):
    """B2: enforce f_bin <= step for COH_DIRECT/span_fft (a2star, fftgrid explicit step) and INCOH_DIRECT/bcc."""
    # 1. COH_DIRECT / span_fft with a2star (P=2, mu=0.05, no contraction)
    p_a2 = _make_k1_coh_plan(P=2, mu=0.05, contraction=None, lattice="a2star", variant="span_fft")
    t0 = tb.plan_tiles(p_a2, [0])[0]
    with pytest.raises(ValueError, match="integer stride larger than the lattice step"):
        tb.BankTile(p_a2["stages"][0], p_a2["box"], t0, **tb.plan_bank_geom(p_a2, 0))
    assert _c_bank_realise_status(vernier_lib, p_a2, 0) != 0

    # 2. COH_DIRECT / span_fft with fftgrid and explicit step[0] < f_bin_hz
    p_fg = _make_k1_coh_plan(P=2, mu=0.3, lattice="a3star", variant="span_fft")
    f_bin = 1.0 / (2.0 * 31536000.0)
    p_fg["stages"][0]["bank"] = {
        "kind": "fftgrid",
        "shift": "uniform_cell",
        "step": [0.5 * f_bin, 1e-14, 1e-21],
        "rng_stream": 0,
    }
    t0 = tb.plan_tiles(p_fg, [0])[0]
    with pytest.raises(ValueError, match="FFT bin spacing larger than the lattice step"):
        tb.BankTile(p_fg["stages"][0], p_fg["box"], t0, **tb.plan_bank_geom(p_fg, 0))
    assert _c_bank_realise_status(vernier_lib, p_fg, 0) != 0

    # 3. INCOH_DIRECT / bcc with a3star (P=2, mu=0.05, no contraction)
    p_bcc = copy.deepcopy(p_a2)
    p_bcc["spectra"][0].update({"kind": "fstat_seg", "emit": "power", "T_seg": 138366.4, "segments": {"select": "central", "count": 68}})
    p_bcc["stages"][0].update({
        "T": 138366.4,
        "L": 68 * 138366.4,
        "N": 68,
        "combine": {"kind": "INCOH_DIRECT", "variant": "bcc"},
        "bank": {"kind": "a3star", "metric": "semi", "mu": 0.05, "shift": "uniform_cell", "rng_stream": 0},
        "select": {"kind": "union_final", "dof": 272, "alpha": 0.01, "x": 400.0},
    })
    t0 = tb.plan_tiles(p_bcc, [0])[0]
    with pytest.raises(ValueError, match="integer stride larger than the lattice step"):
        tb.BankTile(p_bcc["stages"][0], p_bcc["box"], t0, **tb.plan_bank_geom(p_bcc, 0))
    assert _c_bank_realise_status(vernier_lib, p_bcc, 0) != 0


def test_b2_realisable_and_coherent_multistage_banks_pass(vernier_lib):
    """B2: realisable COH_DIRECT/span_fft (P=4 mu=0.0645, P=2 mu=0.30) and COH_DIRECT/dft, COH_SEGCOMB still pass."""
    # P=4, mu=0.0645 (realisable k1coh endpoint, no contraction)
    p_ok4 = _make_k1_coh_plan(P=4, mu=0.0645, contraction=None, lattice="a3star", variant="span_fft")
    t0 = tb.plan_tiles(p_ok4, [0])[0]
    tb.BankTile(p_ok4["stages"][0], p_ok4["box"], t0, **tb.plan_bank_geom(p_ok4, 0))
    assert _c_bank_realise_status(vernier_lib, p_ok4, 0) == 0

    # P=2, mu=0.30 (unify-0525 style: no contraction, stp/f_bin = 1.0804 >= 1)
    p_ok2 = _make_k1_coh_plan(P=2, mu=0.30, contraction=None, lattice="a3star", variant="span_fft")
    t0 = tb.plan_tiles(p_ok2, [0])[0]
    tb.BankTile(p_ok2["stages"][0], p_ok2["box"], t0, **tb.plan_bank_geom(p_ok2, 0))
    assert _c_bank_realise_status(vernier_lib, p_ok2, 0) == 0

    # COH_DIRECT / dft with P=2, mu=0.05269 (continuous DFT does not snap to FFT bins)
    p_dft = _make_k1_coh_plan(P=2, mu=0.05269, contraction=None, lattice="a3star", variant="dft")
    t0 = tb.plan_tiles(p_dft, [0])[0]
    tb.BankTile(p_dft["stages"][0], p_dft["box"], t0, **tb.plan_bank_geom(p_dft, 0))
    assert _c_bank_realise_status(vernier_lib, p_dft, 0) == 0

    # COH_SEGCOMB / rec with G > 1 (sub-bin resolution via inter-segment phase sum)
    p_seg = _make_minkowski_a3star_plan()
    t0 = tb.plan_tiles(p_seg, [0])[0]
    tb.BankTile(p_seg["stages"][1], p_seg["box"], t0, **tb.plan_bank_geom(p_seg, 1))
    assert _c_bank_realise_status(vernier_lib, p_seg, 1) == 0
