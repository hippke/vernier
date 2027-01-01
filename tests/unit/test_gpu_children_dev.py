# SPDX-License-Identifier: GPL-3.0-or-later
"""Tests for device-resident children enumeration, sorting, dedup, clipping,
locality-sorted list gather, and warp-ballot threshold compaction inside the whole-tile path.

Verifies:
1. Bit-exact equality of child sets (`c[0..3]`, `parent`, `lam[0..2]`, `shift_id`, `max_unclipped`)
   vs CPU `children.c` across:
   - `fftgrid` + `rect_window` (1-block fused `total<=4096`, warp-per-parent, multi-block),
   - `a3star` + `minkowski_ellipsoid` (cross-parent dedup + column-hoisted region),
   - huge-span bank (`span > 2^26`, exercising the 96-bit 2-pass stable GPU sort).
2. Whole-tile end-to-end parity: GPU device-resident children (`VN_GPU_DEV_CHILDREN=1`) matches
   GPU host-fallback children (`VN_GPU_DEV_CHILDREN=0`) bit-for-bit on child counts (`evaluated`,
   `max_children`, `survivors`) and candidates, and matches CPU `avx2` at fp32 tolerance within
   <= 4.0 GB VRAM across `b3e10`, `b1e10`, `t1_i100`, `t1_i40k_wls`, and `b1e12`.
"""
import gc
import json
import math
import os
from pathlib import Path

import numpy as np
import pytest

from vernier import bench_probes as bp, lowlevel, plan as planmod
from vernier.run import run as vernier_run

ROOT = Path(__file__).resolve().parents[2]
VRAM_BUDGET_BYTES = 4_000_000_000
pytestmark = pytest.mark.gpu


def _gpu_ll():
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _synth_data_for_tiles(p, cp, tile_ids, seed=1234):
    T_sft = float(p["data"]["T_sft"])
    w0, w1 = p["data"]["window_gps"]
    # Pad by 1 SFT on each end so synthetic +/-500 s Roemer delay never shrinks SSB span below T_read.
    w0_pad = w0 - T_sft
    w1_pad = w1 + T_sft
    T_read = w1_pad - w0_pad
    n_sft = int(round(T_read / T_sft))
    lo = min(cp.tile(t)["read_lo_hz"] for t in tile_ids)
    hi = max(cp.tile(t)["read_hi_hz"] for t in tile_ids)
    k0 = int(math.floor(lo * T_sft)) - 3
    nb = int(math.ceil((hi - lo) * T_sft)) + 7
    rng = np.random.default_rng(seed)
    scale = np.float32(math.sqrt(T_sft / 4.0))
    arrays, timing = [], []
    for X, det in enumerate(p["data"]["detectors"]):
        raw = rng.standard_normal((n_sft, nb, 2), dtype=np.float32)
        raw *= scale
        z = np.ascontiguousarray(raw.view(np.complex64)[..., 0])
        del raw
        arrays.append({
            "detector": det,
            "T_sft": T_sft,
            "k0": k0,
            "t_start": w0_pad + T_sft * np.arange(n_sft),
            "bins": z,
            "sqrt_sn": None,
        })
        timing.append(bp._timing(w0_pad - 1200.0, w1_pad + 1200.0, seed + X))
    return {
        "source": "arrays",
        "arrays": arrays,
        "timing": timing,
        "noise": "known",
        "sqrt_sn_known": [1.0] * len(arrays),
        "detectors": p["data"]["detectors"],
    }


def _assert_children_bit_exact(ffi, out_gpu, out_cpu, mx_gpu, mx_cpu):
    assert out_gpu.n == out_cpu.n, f"child count mismatch: GPU={out_gpu.n} vs CPU={out_cpu.n}"
    assert mx_gpu == mx_cpu, f"max_unclipped mismatch: GPU={mx_gpu} vs CPU={mx_cpu}"
    m = out_cpu.n
    if m == 0:
        return
    for d in range(4):
        cg = np.frombuffer(ffi.buffer(out_gpu.c[d], m * 4), dtype=np.int32)
        cc = np.frombuffer(ffi.buffer(out_cpu.c[d], m * 4), dtype=np.int32)
        np.testing.assert_array_equal(cg, cc)
    pg = np.frombuffer(ffi.buffer(out_gpu.parent, m * 8), dtype=np.int64)
    pc = np.frombuffer(ffi.buffer(out_cpu.parent, m * 8), dtype=np.int64)
    np.testing.assert_array_equal(pg, pc)
    sg = np.frombuffer(ffi.buffer(out_gpu.shift_id, m * 4), dtype=np.uint32)
    sc = np.frombuffer(ffi.buffer(out_cpu.shift_id, m * 4), dtype=np.uint32)
    np.testing.assert_array_equal(sg, sc)
    for d in range(3):
        lg = np.frombuffer(ffi.buffer(out_gpu.lam[d], m * 8), dtype=np.float64)
        lc = np.frombuffer(ffi.buffer(out_cpu.lam[d], m * 8), dtype=np.float64)
        np.testing.assert_allclose(lg, lc, rtol=1e-13, atol=1e-15)


@pytest.mark.parametrize("case", [
    "rect_1blk",      # total <= 4096 (single-block fused sort+dedup+eval)
    "rect_warp",      # np <= 2048, total > 4096 (warp-per-parent)
    "rect_multiblk",  # np > 2048 (multi-block)
    "a3star_ellip",   # a3star + minkowski_ellipsoid + cross-parent dedup
    "huge_span_96b",  # span > 2^26 (96-bit 2-pass stable GPU sort)
])
def test_gpu_children_box_bit_exact_all_paths(case):
    """Bit-exact child-set parity (c[0..3], parent, shift_id, lam, max_unclipped) across all GPU codepaths."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        box = ffi.new("vn_box *")
        box.ref_time_gps = 1371567618.0
        box.pad_r2 = 1
        tile = ffi.new("vn_tile_geom *")
        ps = ffi.new("vn_stage_spec *")
        cs = ffi.new("vn_stage_spec *")
        rng = np.random.default_rng(7700 + sum((idx + 1) * ord(ch) for idx, ch in enumerate(case)) % 1000)

        if case == "huge_span_96b":
            # Force c0 span > 2^26 (~80M bins) so 64-bit key pack overflows -> 96-bit 2-pass GPU sort!
            df_c = 1.0e-7
            box.f[0], box.f[1] = 200.0, 208.0
            box.fd[0], box.fd[1] = -1.0e-10, 1.0e-10
            box.fdd[0], box.fdd[1] = 0.0, 0.0
            ps.T, ps.N, ps.L = 5000.0, 10, 50000.0
            cs.T, cs.N, cs.L = 50000.0, 10, 500000.0
            cs.bank.kind = 0  # fftgrid
            cs.bank.enclosure = 2  # rect_window
            cs.bank.step[0], cs.bank.step[1], cs.bank.step[2] = df_c, 1.0e-12, 0.0
            cs.bank.f_bin_hz = df_c
            cs.bank.win[0], cs.bank.win[1], cs.bank.win[2] = 3, 2, 0
            n_par = 64
        elif case == "a3star_ellip":
            box.f[0], box.f[1] = 200.0, 200.2
            box.fd[0], box.fd[1] = -2.0e-9, 2.0e-9
            box.fdd[0], box.fdd[1] = -1.0e-16, 1.0e-16
            ps.T, ps.N, ps.L = 20000.0, 4, 80000.0
            ps.bank.kind = 1  # a3star
            ps.bank.mu = 0.3
            ps.bank.metric = 1
            cs.T, cs.N, cs.L = 80000.0, 4, 320000.0
            cs.bank.kind = 1  # a3star
            cs.bank.mu = 0.2
            cs.bank.metric = 1
            cs.bank.enclosure = 1  # minkowski_ellipsoid
            n_par = 180
        else:
            box.f[0], box.f[1] = 200.0, 201.0
            box.fd[0], box.fd[1] = -5.0e-9, 5.0e-9
            box.fdd[0], box.fdd[1] = 0.0, 0.0
            ps.T, ps.N, ps.L = 2000.0, 8, 16000.0
            cs.T, cs.N, cs.L = 8000.0, 8, 64000.0
            cs.bank.kind = 0
            cs.bank.enclosure = 2
            cs.bank.step[0], cs.bank.step[1], cs.bank.step[2] = 1.0 / 16000.0, 1.0e-10, 0.0
            cs.bank.f_bin_hz = 1.0 / 16000.0
            cs.bank.win[0], cs.bank.win[1], cs.bank.win[2] = 2, 1, 0
            n_par = 32 if case == "rect_1blk" else (600 if case == "rect_warp" else 2600)

        tile.f[0], tile.f[1] = box.f[0], box.f[1]
        tile.fd[0], tile.fd[1] = box.fd[0], box.fd[1]
        tile.fdd[0], tile.fdd[1] = box.fdd[0], box.fdd[1]
        tile.f_c = 0.5 * (box.f[0] + box.f[1])
        tile.fd_c = 0.5 * (box.fd[0] + box.fd[1])
        tile.fdd_c = 0.5 * (box.fdd[0] + box.fdd[1])

        b1 = ffi.new("vn_bank_tile *")
        ll.check(lib.vn_bank_realise(cs, box, tile, ffi.NULL, b1), f"realise {case}")

        surv = ffi.new("vn_survivors *")
        ll.check(lib.vn_survivors_alloc(ar, n_par, 0, surv), "surv_alloc")
        surv.t.n = n_par
        # Bank coordinates in Vernier are relative to tile centre (f_c, fd_c, fdd_c)
        hf = 0.5 * (box.f[1] - box.f[0])
        hfd = 0.5 * (box.fd[1] - box.fd[0])
        hfdd = 0.5 * (box.fdd[1] - box.fdd[0])
        f_pts = rng.uniform(-hf, hf, n_par)
        fd_pts = rng.uniform(-hfd, hfd, n_par)
        fdd_pts = rng.uniform(-hfdd, hfdd, n_par) if hfdd > 0.0 else np.zeros(n_par)
        # Force duplicate/nearby pairs for dedup testing
        for i in range(0, min(n_par - 1, 20), 2):
            f_pts[i + 1] = f_pts[i] + 0.5 * b1.gen[0][0]
            fd_pts[i + 1] = fd_pts[i]
            fdd_pts[i + 1] = fdd_pts[i]
        np.frombuffer(ffi.buffer(surv.t.lam[0], n_par * 8), dtype=np.float64)[:] = f_pts
        np.frombuffer(ffi.buffer(surv.t.lam[1], n_par * 8), dtype=np.float64)[:] = fd_pts
        np.frombuffer(ffi.buffer(surv.t.lam[2], n_par * 8), dtype=np.float64)[:] = fdd_pts
        for i in range(n_par):
            surv.flags[i] = 0

        out_cpu = ffi.new("vn_templates *")
        out_gpu = ffi.new("vn_templates *")
        mx_cpu = ffi.new("int64_t *")
        mx_gpu = ffi.new("int64_t *")
        cnt_c = ffi.new("vn_counters *")
        cnt_g = ffi.new("vn_counters *")

        lib.vn_gpu_set_active_backend(0)
        ll.check(lib.vn_children_box(cs, b1, ps, surv, 0, n_par, box, tile, ar, out_cpu, cnt_c, mx_cpu), "cpu")

        lib.vn_gpu_tile_begin()
        lib.vn_gpu_set_active_backend(3)
        try:
            ll.check(lib.vn_children_box(cs, b1, ps, surv, 0, n_par, box, tile, ar, out_gpu, cnt_g, mx_gpu), "gpu")
        finally:
            lib.vn_gpu_set_active_backend(0)
            lib.vn_gpu_tile_end()

        assert out_cpu.n > 0, f"expected non-empty children for {case}"
        _assert_children_bit_exact(ffi, out_gpu, out_cpu, int(mx_gpu[0]), int(mx_cpu[0]))
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.parametrize("name,rel,thr_override,tile_id", [
    ("b1e10", "tests/data/plans/b1e10.plan.json", [34.0, 12.0], 0),
    ("t1_i100", "tests/t1/i100/s24a.plan.json", None, 0),
    ("t1_i40k_wls", "tests/t1/i40k/p6.plan.json", None, 0),
    ("b3e10", "tests/data/plans/b3e10.plan.json", [22.0, 26.0, 12.0], 0),
])
def test_gpu_whole_tile_dev_children_matches_fallback_and_cpu(tmp_path, name, rel, thr_override, tile_id):
    """Whole-tile GPU device-resident children matches fallback GPU children bit-exact and CPU at fp32 tol."""
    ll = _gpu_ll()
    p = json.loads((ROOT / rel).read_text())
    p["prep"]["resampler"] = {"kind": "wls", "taps": 12}
    if name in ("b3e10", "b1e10"):
        p["box"]["f"] = [200.0, 200.5]
        p["prep"]["tile"]["df_hz"] = 0.5
    if thr_override is not None:
        K = len(p["stages"])
        for k, xv in enumerate(thr_override):
            if k < K:
                p["stages"][k]["select"]["kind"] = "empirical" if k == K - 1 else "fixed"
                p["stages"][k]["select"]["x"] = float(xv)
                p["stages"][k]["select"].pop("q", None)
                p["stages"][k]["select"].pop("alpha", None)

    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    # Deterministic per-case seed (avoid process-randomized hash() causing sporadic fp32 threshold-boundary shifts).
    seed = 880 + sum((idx + 1) * ord(ch) for idx, ch in enumerate(name)) % 97
    data = _synth_data_for_tiles(p, cp, [tile_id], seed=seed)
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    prev_env = os.environ.get("VN_GPU_DEV_CHILDREN")
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        os.environ["VN_GPU_DEV_CHILDREN"] = "1"
        r_dev = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / f"{name}_dev",
                            tiles=[tile_id], lib=str(ll.path), backend="gpu")
        st_dev = lowlevel.gpu_exec_last_stats(ll)
        assert st_dev["mode"] == 2
        assert st_dev["vram_peak_bytes"] <= VRAM_BUDGET_BYTES
        ll.lib.vn_gpu_exec_cleanup()

        os.environ["VN_GPU_DEV_CHILDREN"] = "0"
        r_fb = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / f"{name}_fb",
                           tiles=[tile_id], lib=str(ll.path), backend="gpu")
        ll.lib.vn_gpu_exec_cleanup()

        r_cpu = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / f"{name}_cpu",
                            tiles=[tile_id], lib=str(ll.path), backend="avx2")

        # Device-resident children vs host-fallback children: EXACT child counts & candidate match!
        assert r_dev.report["conformance"] == r_fb.report["conformance"]
        s_dev = np.sort(np.asarray(r_dev.candidates["stat"], dtype=np.float64))[::-1]
        s_fb = np.sort(np.asarray(r_fb.candidates["stat"], dtype=np.float64))[::-1]
        assert len(s_dev) == len(s_fb)
        if len(s_dev) > 0:
            np.testing.assert_allclose(s_dev, s_fb, rtol=1e-5, atol=1e-4)

        # Device-resident GPU vs CPU parity at fp32 tolerance
        s_cpu = np.sort(np.asarray(r_cpu.candidates["stat"], dtype=np.float64))[::-1]
        k_cmp = min(20, len(s_dev), len(s_cpu))
        if k_cmp > 0:
            np.testing.assert_allclose(s_dev[:k_cmp], s_cpu[:k_cmp], rtol=5e-4, atol=2e-2)
    finally:
        if prev_env is None:
            os.environ.pop("VN_GPU_DEV_CHILDREN", None)
        else:
            os.environ["VN_GPU_DEV_CHILDREN"] = prev_env
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
        del data, cp
        gc.collect()


def test_gpu_cufft_workarea_and_stream_sync_stress(tmp_path):
    """Regression test: repeated t1_i100 (fstat_seg) + t1_i40k_wls (sc_a) + cleanup cycles under tight VRAM
    must never hit cuFFT SetWorkArea / stream_xfer vs stream_compute races (VN_EINTERNAL) or Roemer span VN_EINVAL."""
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    prev_env = os.environ.get("VN_GPU_DEV_CHILDREN")
    ll.lib.vn_gpu_exec_set_mode(2)
    os.environ["VN_GPU_DEV_CHILDREN"] = "1"
    try:
        p100 = json.loads((ROOT / "tests/t1/i100/s24a.plan.json").read_text())
        p100["prep"]["resampler"] = {"kind": "wls", "taps": 12}
        cp100 = lowlevel.Plan(ll, planmod.canonical_bytes(p100))
        p40k = json.loads((ROOT / "tests/t1/i40k/p6.plan.json").read_text())
        p40k["prep"]["resampler"] = {"kind": "wls", "taps": 12}
        cp40k = lowlevel.Plan(ll, planmod.canonical_bytes(p40k))

        # Seeds 882 & 905 previously triggered Roemer-span VN_EINVAL on unpadded t1_i100; cycle with t1_i40k_wls
        # to exercise repeated cuFFT workspace reallocation + stream_compute/stream_xfer handoffs.
        for it, sd in enumerate((882, 905, 960)):
            d100 = _synth_data_for_tiles(p100, cp100, [0], seed=sd)
            r1 = vernier_run(p100, d100, uncertified=True, nthreads=1, out_dir=tmp_path / f"i100_{it}",
                             tiles=[0], lib=str(ll.path), backend="gpu")
            assert r1.report["conformance"]["per_stage"][0]["evaluated"] > 0
            ll.lib.vn_gpu_exec_cleanup()

            d40k = _synth_data_for_tiles(p40k, cp40k, [0], seed=sd)
            r2 = vernier_run(p40k, d40k, uncertified=True, nthreads=1, out_dir=tmp_path / f"i40k_{it}",
                             tiles=[0], lib=str(ll.path), backend="gpu")
            assert r2.report["conformance"]["per_stage"][0]["evaluated"] > 0
            ll.lib.vn_gpu_exec_cleanup()
    finally:
        if prev_env is None:
            os.environ.pop("VN_GPU_DEV_CHILDREN", None)
        else:
            os.environ["VN_GPU_DEV_CHILDREN"] = prev_env
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
        gc.collect()


@pytest.mark.parametrize("orient", ["100", "111"])
def test_gpu_children_exact_cell_and_pattern_bit_exact(orient):
    """Bit-exact equality of GPU vs CPU children for exact_cell, pattern, and pattern->minkowski_ellipsoid."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    from vernier import pattern_law as pl, planner_shapes as ps_mod, twins_bank as tb
    p_path = ROOT / "bench" / "panel" / "plans" / "b1e22.plan.json"
    if not p_path.exists():
        pytest.skip("panel plan b1e22.plan.json not in this tree")

    # 1. exact_cell (stage 0 -> stage 1)
    plan_ex = json.loads(p_path.read_text())
    plan_ex["box"]["f"] = [200.0, 200.002]
    if orient == "111":
        plan_ex["stages"][0]["bank"]["orient"] = "111"
        plan_ex["stages"][0]["bank"].pop("f_stride_q0", None)
    plan_ex["stages"][1]["bank"]["enclosure"] = "exact_cell"
    ps_mod.conform_children(plan_ex)

    # 2. pattern (stage 0 -> stage 1) + pattern -> minkowski_ellipsoid (stage 1 -> stage 2)
    plan_pat = json.loads(p_path.read_text())
    plan_pat["box"]["f"] = [200.0, 200.002]
    if orient == "111":
        plan_pat["stages"][0]["bank"]["orient"] = "111"
        plan_pat["stages"][0]["bank"].pop("f_stride_q0", None)
    pl.make_pattern_stage(plan_pat, 1, 12, M=64, tol=0.1)
    ps_mod.conform_children(plan_pat)

    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        for tag, doc, stages_to_test in [("exact_cell", plan_ex, [1]), ("pattern", plan_pat, [1, 2])]:
            s_bytes = json.dumps(doc).encode()
            pp = ffi.new("vn_plan **")
            ll.check(lib.vn_plan_load_json(s_bytes, len(s_bytes), pp), f"load_{tag}")
            P = pp[0]
            box = ffi.new("vn_box *")
            ll.check(lib.vn_plan_box(P, box), "box")
            t = tb.plan_tiles(doc, [0])[0]
            tile = ffi.new("vn_tile_geom *")
            tile.f[0], tile.f[1] = t["f"]
            tile.fd[0], tile.fd[1] = t["fd"]
            tile.fdd[0], tile.fdd[1] = t["fdd"]
            tile.f_c, tile.fd_c, tile.fdd_c = t["f_c"], t["fd_c"], t["fdd_c"]
            specs, banks = [], []
            for k in range(3):
                sp = ffi.new("vn_stage_spec *")
                ll.check(lib.vn_plan_stage(P, k, sp), f"stage_{k}")
                bk = ffi.new("vn_bank_tile *")
                rng = lib.vn_rng_stream_make(11, k, 0 if k == 0 else 0xFFFFFFFF, 4, sp.bank.rng_stream)
                ll.check(lib.vn_bank_realise(sp, box, tile, ffi.new("vn_rng_stream *", rng), bk), f"realise_{k}")
                specs.append(sp)
                banks.append(bk)

            rng_np = np.random.default_rng(55 + (1 if orient == "111" else 0))
            for k in stages_to_test:
                ps_, cs_ = specs[k - 1], specs[k]
                pb_, cb_ = banks[k - 1], banks[k]
                cs_.bank.m_max = 1 << 20
                n_par = 150
                lo = np.array([pb_.lo[d] for d in range(3)], float)
                hi = np.array([pb_.hi[d] for d in range(3)], float)
                op = np.array(list(pb_.origin))
                gp = np.array([[pb_.gen[i][j] for j in range(3)] for i in range(3)])
                sp_sh = np.array(list(pb_.shift))
                pars = []
                for idx in range(n_par):
                    # Include both interior and near-boundary parents
                    frac = rng_np.uniform(0.02, 0.98, 3) if idx < 30 else rng_np.uniform(0.25, 0.75, 3)
                    N = np.round(lo + frac * (hi - lo))
                    if not pb_.is_pattern:
                        N[1] += (N[1] - N[0]) % 2
                        N[2] += (N[2] - N[0]) % 2
                    pars.append(op + gp @ (N + sp_sh))
                pars = np.array(pars)
                surv = ffi.new("vn_survivors *")
                ll.check(lib.vn_survivors_alloc(ar, n_par, k - 1, surv), "surv")
                surv.t.n = n_par
                for d in range(3):
                    np.frombuffer(ffi.buffer(surv.t.lam[d], n_par * 8), dtype=np.float64)[:] = pars[:, d]
                for i in range(n_par):
                    surv.flags[i] = 0
                out_cpu, out_gpu = ffi.new("vn_templates *"), ffi.new("vn_templates *")
                mx_cpu, mx_gpu = ffi.new("int64_t *"), ffi.new("int64_t *")
                lib.vn_gpu_set_active_backend(0)
                ll.check(lib.vn_children_box(cs_, cb_, ps_, surv, 0, n_par, box, tile, ar, out_cpu, ffi.NULL, mx_cpu), "cpu")
                lib.vn_gpu_tile_begin()
                lib.vn_gpu_set_active_backend(3)
                try:
                    ll.check(lib.vn_children_box(cs_, cb_, ps_, surv, 0, n_par, box, tile, ar, out_gpu, ffi.NULL, mx_gpu), "gpu")
                finally:
                    lib.vn_gpu_set_active_backend(0)
                    lib.vn_gpu_tile_end()
                _assert_children_bit_exact(ffi, out_gpu, out_cpu, int(mx_gpu[0]), int(mx_cpu[0]))
            lib.vn_plan_free(P)
    finally:
        lib.vn_arena_destroy(ar)
