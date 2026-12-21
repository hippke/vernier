# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests for GPU lazy-zoom ABC cache & residency coherency (gpu_zoom.cu / gpu_ctx.cu).

Reproduces deterministically in ~10 ms the 12.75% stale-ABC failure seen in full
`make GPU=1 test-gpu` runs on main 6a61837 (`test_gpu_zoom_lazy_matches_cpu[1-False-1-False]`),
where `z_sample_hash` skipped words 5..11 of `bs->valid` and `vn_gpu_res_get_ro` re-uploaded
into the same `dev_ptr` without bumping a residency generation counter.
"""
import os
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel

ROOT = Path(__file__).resolve().parents[2]
LIB_PATH = Path(os.environ.get("VERNIER_LIB") or (ROOT / "build" / "libvernier.so"))


def _gpu_ll():
    if not LIB_PATH.is_file():
        pytest.skip(f"libvernier.so not built at {LIB_PATH}")
    ll = lowlevel.load(str(LIB_PATH))
    if not ll.lib.vn_gpu_available():
        pytest.skip("no CUDA GPU available")
    return ll


@pytest.mark.gpu
@pytest.mark.parametrize("n_samp,gap_lo,gap_hi", [
    (32768, 5, 12),    # 4096 B valid: exact reproducer of test_gpu_zoom_lazy_matches_cpu[1-False-1-False] (12.75% off)
    (65536, 17, 29),   # 8192 B valid (> 4096 B): verifies full-hash on bs->valid beyond sample-hash threshold
])
def test_gpu_zoom_valid_buffer_reuse_no_stale_abc(n_samp, gap_lo, gap_hi):
    """Mutating bs->valid in place (same host_ptr, same bytes) must never return stale cached (A, B, C)."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        stride = ((n_samp + 15) // 16) * 16
        dt = 0.05
        T_seg = n_samp * dt
        rng = np.random.default_rng(1211)
        re = np.ascontiguousarray(rng.normal(size=(2, stride)).astype(np.float32))
        im = np.ascontiguousarray(rng.normal(size=(2, stride)).astype(np.float32))
        a2 = np.abs(rng.normal(1.0, 0.2, size=stride)).astype(np.float32) + 0.5
        b2 = np.abs(rng.normal(1.0, 0.2, size=stride)).astype(np.float32) + 0.5
        ab = rng.normal(0.0, 0.2, size=stride).astype(np.float32)
        weight = np.ascontiguousarray(np.vstack([a2, b2, ab]))
        n_words = (n_samp + 63) // 64
        valid = np.full((1, n_words), np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)
        valid[:, gap_lo:gap_hi] = np.uint64(0)

        bs = ffi.new("vn_bandseries *")
        bs.n_det, bs.n_chan, bs.merged = 1, 2, 1
        bs.n_samp, bs.stride = n_samp, stride
        bs.dt, bs.f_het = dt, 200.0
        bs.t0_gps, bs.ref_time_gps = 1000000.0, 1000000.0 + 0.5 * T_seg
        bs.re = ffi.cast("float *", ffi.from_buffer(re))
        bs.im = ffi.cast("float *", ffi.from_buffer(im))
        bs.weight = ffi.cast("float *", ffi.from_buffer(weight))
        bs.valid = ffi.cast("uint64_t *", ffi.from_buffer(valid))

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1], tile.f_c = 199.0, 201.0, 200.0
        tile.fd[0], tile.fd[1], tile.fd_c = -1e-9, 1e-9, 0.0
        tile.fdd[0], tile.fdd[1], tile.fdd_c = 0.0, 0.0, 0.0

        spec_cpu = ffi.new("vn_spectra_spec *")
        spec_cpu.kind, spec_cpu.emit, spec_cpu.T_seg, spec_cpu.P = 5, 1, T_seg, 2
        spec_cpu.n_seg, spec_cpu.n_col_fd, spec_cpu.n_col_fdd, spec_cpu.pad_bins, spec_cpu.lazy = 1, 1, 1, 8, 1
        spec_gpu = ffi.new("vn_spectra_spec *", spec_cpu[0])
        spec_gpu.impl = lib.vn_impl_id(b"spectra", b"zoom", b"cuda_zoom")
        assert spec_gpu.impl > 0

        reqs = ffi.new("vn_spectra_request[]", 4)
        for i, c in enumerate([-800, -120, 45, 720]):
            reqs[i].seg, reqs[i].col, reqs[i].bin_lo, reqs[i].bin_hi = 0, 0, c - 8, c + 8

        # Call 1 (gapped): populates g_gpu.res and g_z_abc
        sp_c1, sp_g1 = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        cnt1, cnt2 = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_spectra_lazy(spec_cpu, bs, tile, reqs, 4, ar, sp_c1, cnt1), "cpu1")
        ll.check(lib.vn_spectra_lazy(spec_gpu, bs, tile, reqs, 4, ar, sp_g1, cnt2), "gpu1")
        np.testing.assert_allclose(
            [sp_g1.abc[0], sp_g1.abc[1], sp_g1.abc[2]],
            [sp_c1.abc[0], sp_c1.abc[1], sp_c1.abc[2]],
            rtol=1e-10, atol=1e-10,
        )

        # Call 2 (gap-free, exact same host buffer address): must miss stale g_z_abc and recompute (A, B, C)
        valid[:, gap_lo:gap_hi] = np.uint64(0xFFFFFFFFFFFFFFFF)
        sp_c2, sp_g2 = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        ll.check(lib.vn_spectra_lazy(spec_cpu, bs, tile, reqs, 4, ar, sp_c2, cnt1), "cpu2")
        ll.check(lib.vn_spectra_lazy(spec_gpu, bs, tile, reqs, 4, ar, sp_g2, cnt2), "gpu_lazy_2")
        np.testing.assert_allclose(
            [sp_g2.abc[0], sp_g2.abc[1], sp_g2.abc[2]],
            [sp_c2.abc[0], sp_c2.abc[1], sp_c2.abc[2]],
            rtol=1e-10, atol=1e-10,
        )
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
def test_gpu_zoom_cubic_fdd_multigroup_matches_cpu():
    """Verify multi-group (n_req > 16) shared-memory quad16 + cubic fdd != 0 matches CPU zoom_lazy_fast."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        n_samp = 65536
        stride = ((n_samp + 15) // 16) * 16
        dt = 0.05
        T_seg = n_samp * dt
        rng = np.random.default_rng(2026)
        re = np.ascontiguousarray(rng.normal(size=(2, stride)).astype(np.float32))
        im = np.ascontiguousarray(rng.normal(size=(2, stride)).astype(np.float32))
        a2 = np.abs(rng.normal(1.0, 0.2, size=stride)).astype(np.float32) + 0.5
        b2 = np.abs(rng.normal(1.0, 0.2, size=stride)).astype(np.float32) + 0.5
        ab = rng.normal(0.0, 0.2, size=stride).astype(np.float32)
        weight = np.ascontiguousarray(np.vstack([a2, b2, ab]))
        n_words = (n_samp + 63) // 64
        valid = np.full((1, n_words), np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)
        valid[:, 100:130] = np.uint64(0)

        bs = ffi.new("vn_bandseries *")
        bs.n_det, bs.n_chan, bs.merged = 1, 2, 1
        bs.n_samp, bs.stride = n_samp, stride
        bs.dt, bs.f_het = dt, 200.0
        bs.t0_gps, bs.ref_time_gps = 1000000.0, 1000000.0 + 0.5 * T_seg
        bs.re = ffi.cast("float *", ffi.from_buffer(re))
        bs.im = ffi.cast("float *", ffi.from_buffer(im))
        bs.weight = ffi.cast("float *", ffi.from_buffer(weight))
        bs.valid = ffi.cast("uint64_t *", ffi.from_buffer(valid))

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1], tile.f_c = 199.0, 201.0, 200.0
        tile.fd[0], tile.fd[1], tile.fd_c = -1e-7, 1e-7, 0.0
        tile.fdd[0], tile.fdd[1], tile.fdd_c = -1e-11, 1e-11, 0.0

        # 7 fd x 3 fdd = 21 columns (> 16, exercising multi-group L2-shared quad16 + cubic fdd != 0)
        spec_cpu = ffi.new("vn_spectra_spec *")
        spec_cpu.kind, spec_cpu.emit, spec_cpu.T_seg, spec_cpu.P = 5, 0, T_seg, 2
        spec_cpu.n_seg, spec_cpu.n_col_fd, spec_cpu.n_col_fdd, spec_cpu.pad_bins, spec_cpu.lazy = 1, 7, 3, 4, 1
        spec_gpu = ffi.new("vn_spectra_spec *", spec_cpu[0])
        spec_gpu.impl = lib.vn_impl_id(b"spectra", b"zoom", b"cuda_zoom")
        assert spec_gpu.impl > 0

        n_req = 21
        reqs = ffi.new("vn_spectra_request[]", n_req)
        for ci in range(n_req):
            cbin = -1500 + ci * 140
            reqs[ci].seg, reqs[ci].col, reqs[ci].bin_lo, reqs[ci].bin_hi = 0, ci, cbin - 6, cbin + 6

        sp_c, sp_g = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        cnt1, cnt2 = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_spectra_lazy(spec_cpu, bs, tile, reqs, n_req, ar, sp_c, cnt1), "cpu")
        ll.check(lib.vn_spectra_lazy(spec_gpu, bs, tile, reqs, n_req, ar, sp_g, cnt2), "gpu")

        n_tot = int(sp_c.n_seg * sp_c.n_col * sp_c.stride)
        ac = np.frombuffer(ffi.buffer(sp_c.data, n_tot * 4), dtype=np.float32)
        ag = np.frombuffer(ffi.buffer(sp_g.data, n_tot * 4), dtype=np.float32)
        np.testing.assert_allclose(ag, ac, rtol=2e-4, atol=2e-4)
    finally:
        lib.vn_arena_destroy(ar)


def test_lazy_zoom_island_batching_cpu_bit_identical(monkeypatch):
    """exec.c lazy-zoom island batching must be bit-identical on CPU (VERNIER_LAZY_ISLAND_BATCH=0 vs 1)."""
    if not LIB_PATH.is_file():
        pytest.skip("build/libvernier.so not built")
    import json
    import math
    from vernier import bench_probes as bp, plan as planmod
    plan_p = ROOT / "tests" / "data" / "plans" / "b1e09.plan.json"
    if not plan_p.is_file():
        pytest.skip("b1e09.plan.json not present")

    ll = lowlevel.load(str(LIB_PATH))
    p = json.loads(plan_p.read_text())
    # Lower stage-0 threshold so multiple distinct frequency islands reach the lazy-zoom stage
    p["stages"][0]["select"]["x"] = max(14.0, float(p["stages"][0]["select"]["x"]) * 0.55)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    ti = cp.tile(0)
    T_sft = float(p["data"].get("T_sft", 1800.0))
    T_read = float(p["data"]["T_read"])
    w = p["data"]["window_gps"]
    w0 = 0.5 * (float(w[0]) + float(w[1])) - 0.5 * T_read - T_sft
    n_sft = max(2, int(math.ceil((T_read + 2.0 * T_sft) / T_sft)))
    lo, hi = float(ti["read_lo_hz"]) - 0.25, float(ti["read_hi_hz"]) + 0.25
    k0 = int(math.floor(lo * T_sft)) - 10
    nb = int(math.ceil((hi - lo) * T_sft)) + 20
    t_end = max(w0 + T_read + 2.0 * T_sft, w0 + n_sft * T_sft)
    rng = np.random.default_rng(777)
    scale = np.float32(math.sqrt(T_sft / 4.0))
    arrays, timing = [], []
    for X, det in enumerate(p["data"]["detectors"]):
        z = (rng.standard_normal((n_sft, nb), dtype=np.float32) +
             1j * rng.standard_normal((n_sft, nb), dtype=np.float32)).astype(np.complex64) * scale
        arrays.append({
            "detector": det, "T_sft": T_sft, "k0": k0,
            "t_start": w0 + T_sft * np.arange(n_sft, dtype=np.float64),
            "bins": z, "sqrt_sn": None,
        })
        timing.append(bp._timing(w0 - 1200.0, t_end + 1200.0, 3 + X))
    dd = {
        "source": "arrays", "arrays": arrays, "timing": timing,
        "noise": "known", "sqrt_sn_known": [1.0] * len(arrays),
        "detectors": list(p["data"]["detectors"]),
    }
    data_obj = lowlevel.Data(ll, dd)
    fl = int(ll.lib.VN_EXEC_UNCERTIFIED)

    monkeypatch.setenv("VERNIER_LAZY_ISLAND_BATCH", "0")
    r0 = lowlevel.execute_tile(ll, cp, data_obj, tile=0, flags=fl, backend="scalar", nthreads=1)
    monkeypatch.setenv("VERNIER_LAZY_ISLAND_BATCH", "1")
    r1 = lowlevel.execute_tile(ll, cp, data_obj, tile=0, flags=fl, backend="scalar", nthreads=1)

    assert r0["conformance"]["evaluated"] == r1["conformance"]["evaluated"]
    assert r0["conformance"]["survivors"] == r1["conformance"]["survivors"]
    assert r0["conformance"]["evaluated"][-1] > 0
    for key in ("stat", "f", "fd", "fdd"):
        a0 = np.asarray(r0["candidates"][key])
        a1 = np.asarray(r1["candidates"][key])
        assert np.array_equal(a0.view(np.uint8), a1.view(np.uint8)), f"{key} not bit-identical"
