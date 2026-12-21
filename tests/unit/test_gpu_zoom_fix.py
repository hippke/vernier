# SPDX-License-Identifier: GPL-3.0-or-later
"""GPU lazy-zoom regression tests: whole-tile GPU lazy zoom, unmerged F-stat weighting,
segment-midpoint t_mid phase reference, per-template (fd, fdd) clustering, and read_factor > 1.

Skips cleanly on CPU-only (GPU=0) builds so `make test` stays green without a GPU.
"""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel
from vernier.bench_probes import _timing
from vernier.lowlevel import Data, Plan, execute_tile, load

ROOT = Path(__file__).resolve().parents[2]
B1E12 = ROOT / "tests/data/plans/b1e12.plan.json"
TILE_ID = 74
VRAM_BUDGET_BYTES = 4_000_000_000
pytestmark = pytest.mark.gpu


def _gpu_ll():
    ll = load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


@pytest.fixture(scope="module")
def ll():
    return _gpu_ll()


@pytest.fixture(scope="module")
def b1e12_plan(ll):
    raw = B1E12.read_bytes()
    return Plan(ll, raw), json.loads(raw)


def _make_b1e12_data(ll, plan, plan_d, mult, noise_scale, seed=12345):
    T_read = plan_d["data"]["T_read"]
    T_sft = plan_d["data"]["T_sft"]
    ref_t = plan_d["box"]["ref_time_gps"]
    dets = plan_d["data"]["detectors"]
    g0 = plan.tile(TILE_ID, None)
    f_lo, f_hi = g0["read_lo_hz"] - 0.2, g0["read_hi_hz"] + 0.2

    n_sft = int(math.ceil((T_read * mult) / T_sft))
    t0 = ref_t - 0.5 * n_sft * T_sft
    t_start = t0 + np.arange(n_sft, dtype=np.float64) * T_sft
    k0 = int(math.floor(f_lo * T_sft)) - 200
    k1 = int(math.ceil(f_hi * T_sft)) + 200
    n_bins = k1 - k0

    rng = np.random.default_rng(seed)
    sigma = noise_scale * math.sqrt(0.25 * T_sft)
    arrays, timings = [], []
    for i, det in enumerate(dets):
        if sigma > 0.0:
            bins = (rng.normal(0.0, sigma, (n_sft, n_bins)) +
                    1j * rng.normal(0.0, sigma, (n_sft, n_bins))).astype(np.complex64)
        else:
            bins = np.zeros((n_sft, n_bins), dtype=np.complex64)
        arrays.append({"detector": det, "T_sft": T_sft, "k0": k0, "t_start": t_start, "bins": bins})
        timings.append(_timing(t0 - 1200.0, t0 + n_sft * T_sft + 1200.0, seed=100 + i))
    return Data(ll, {
        "source": "arrays",
        "arrays": arrays,
        "timing": timings,
        "noise": "known",
        "sqrt_sn_known": [1.0] * len(dets),
    })


def _assert_gpu_matches_cpu(r_cpu, r_gpu, rtol=1e-3, atol=5e-2):
    c_cpu, c_gpu = r_cpu["candidates"], r_gpu["candidates"]
    nc, ng = len(c_cpu["stat"]), len(c_gpu["stat"])
    assert nc > 0 and ng > 0, f"expected candidates: cpu={nc}, gpu={ng}"

    # Loudest candidate must match closely in final statistic and physical coordinates.
    ic = int(np.argmax(c_cpu["stat"]))
    ig = int(np.argmax(c_gpu["stat"]))
    np.testing.assert_allclose(float(c_gpu["stat"][ig]), float(c_cpu["stat"][ic]), rtol=rtol, atol=atol)
    assert abs(float(c_gpu["f"][ig]) - float(c_cpu["f"][ic])) < 1e-6
    assert abs(float(c_gpu["fd"][ig]) - float(c_cpu["fd"][ic])) < 1e-12
    assert abs(float(c_gpu["fdd"][ig]) - float(c_cpu["fdd"][ic])) < 1e-18

    # Top-20 sorted statistics must agree at fp32 tolerance.
    sc = np.sort(np.asarray(c_cpu["stat"], dtype=np.float64))[::-1]
    sg = np.sort(np.asarray(c_gpu["stat"], dtype=np.float64))[::-1]
    k_cmp = min(20, nc, ng)
    np.testing.assert_allclose(sg[:k_cmp], sc[:k_cmp], rtol=rtol, atol=atol)


def test_gpu_zoom_lazy_unmerged_and_tmid(ll):
    """Direct kernel test: GPU vn_spectra_lazy matches CPU on unmerged n_chan=1, n_seg=3 (t_mid!=0), non-zero fd/fdd."""
    ffi, lib = ll.ffi, ll.lib
    n_det = 2
    fs = 4.0
    dt = 1.0 / fs
    T_seg = 1024.0
    n_seg = 3
    n_samp = int(round(n_seg * T_seg * fs))
    stride = (n_samp + 7) & ~7
    n_words = (n_samp + 63) // 64
    t_ref = 1_370_000_000.0
    t0 = t_ref - 0.5 * n_samp * dt

    rng = np.random.default_rng(2026)
    re = np.zeros((n_det, stride), dtype=np.float32)
    im = np.zeros((n_det, stride), dtype=np.float32)
    w = np.zeros((2 * n_det, stride), dtype=np.float32)
    valid = np.full((n_det, n_words), np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)

    t = (t0 - t_ref) + np.arange(n_samp, dtype=np.float64) * dt
    f_sig, fd_sig, fdd_sig = -0.025, 1.5e-7, -2.0e-11
    ph = 2.0 * np.pi * (f_sig * t + 0.5 * fd_sig * t * t + (fdd_sig / 6.0) * t * t * t)
    sig_r, sig_i = np.cos(ph), np.sin(ph)
    for d in range(n_det):
        wa = (0.6 + 0.3 * np.cos(2.0 * np.pi * t / 86164.0 + d)).astype(np.float32)
        wb = (0.4 + 0.25 * np.sin(2.0 * np.pi * t / 86164.0 + 0.5 * d)).astype(np.float32)
        w[2 * d + 0, :n_samp] = wa
        w[2 * d + 1, :n_samp] = wb
        re[d, :n_samp] = (wa * sig_r + 0.7 * wb * sig_r + 0.1 * rng.standard_normal(n_samp)).astype(np.float32)
        im[d, :n_samp] = (wa * sig_i + 0.7 * wb * sig_i + 0.1 * rng.standard_normal(n_samp)).astype(np.float32)
        # Put a small gap in det 1 to exercise valid bitmasks on unmerged data.
        if d == 1:
            valid[d, 5] = np.uint64(0)

    bs = ffi.new("vn_bandseries *")
    bs.n_det = n_det
    bs.n_chan = 1
    bs.merged = 0
    bs.n_samp = n_samp
    bs.stride = stride
    bs.t0_gps = t0
    bs.dt = dt
    bs.f_het = 250.0
    bs.ref_time_gps = t_ref
    bs.re = ffi.from_buffer("float *", re)
    bs.im = ffi.from_buffer("float *", im)
    bs.weight = ffi.from_buffer("float *", w)
    bs.valid = ffi.from_buffer("uint64_t *", valid)

    tile = ffi.new("vn_tile_geom *")
    tile.f_c = 250.0
    tile.f[0], tile.f[1] = 249.0, 251.0
    tile.fd[0], tile.fd[1] = -3.0e-7, 3.0e-7
    tile.fdd[0], tile.fdd[1] = -4.0e-11, 4.0e-11
    tile.band_hz = 2.0

    for emit in (lib.VN_EMIT_POWER, lib.VN_EMIT_COMPLEX):
        spec = ffi.new("vn_spectra_spec *")
        spec.kind = lib.VN_SPEC_ZOOM
        spec.emit = emit
        spec.storage = lib.VN_STORE_F32
        spec.P = 2
        spec.T_seg = T_seg
        spec.n_seg = n_seg
        spec.n_col_fd = 3
        spec.n_col_fdd = 2
        spec.pad_bins = 2
        spec.lazy = 1
        spec.read_factor = 1.0

        n_col = spec.n_col_fd * spec.n_col_fdd
        reqs = ffi.new("vn_spectra_request[]", n_seg * n_col)
        for s in range(n_seg):
            for c in range(n_col):
                idx = s * n_col + c
                reqs[idx].seg = s
                reqs[idx].col = c
                reqs[idx].bin_lo = -80
                reqs[idx].bin_hi = 80

        def _run(backend_enum):
            lib.vn_gpu_set_active_backend(backend_enum)
            arena_p = ffi.new("vn_arena **")
            ll.check(lib.vn_arena_create(0, arena_p), "vn_arena_create")
            sp = ffi.new("vn_segspectra *")
            cnt = ffi.new("vn_counters *")
            try:
                ll.check(lib.vn_spectra_lazy(spec, bs, tile, reqs, n_seg * n_col, arena_p[0], sp, cnt),
                         f"vn_spectra_lazy(emit={emit}, backend={backend_enum})")
                n_f = sp.n_seg * sp.n_col * sp.stride * (4 if emit == lib.VN_EMIT_COMPLEX else 1)
                data = np.frombuffer(ffi.buffer(sp.data, n_f * 4), dtype=np.float32).copy()
                abc = np.frombuffer(ffi.buffer(sp.abc, sp.n_seg * 3 * 8), dtype=np.float64).copy()
                tmid = np.frombuffer(ffi.buffer(sp.t_mid, sp.n_seg * 8), dtype=np.float64).copy()
                act = np.frombuffer(ffi.buffer(sp.seg_active, sp.n_seg), dtype=np.uint8).copy()
                return data, abc, tmid, act
            finally:
                lib.vn_arena_destroy(arena_p[0])
                lib.vn_gpu_set_active_backend(lib.VN_BACKEND_AUTO)

        d_cpu, abc_cpu, tmid_cpu, act_cpu = _run(lib.VN_BACKEND_AVX2)
        d_gpu, abc_gpu, tmid_gpu, act_gpu = _run(lib.VN_BACKEND_GPU)

        assert np.any(np.abs(tmid_cpu) > 100.0), "expected non-zero segment midpoints t_mid"
        np.testing.assert_array_equal(act_gpu, act_cpu)
        np.testing.assert_allclose(abc_gpu, abc_cpu, rtol=1e-6, atol=1e-9)
        np.testing.assert_allclose(tmid_gpu, tmid_cpu, rtol=1e-12, atol=1e-12)
        np.testing.assert_allclose(d_gpu, d_cpu, rtol=2e-3, atol=2e-3)


@pytest.mark.gpu_mem(6)
def test_gpu_b1e12_stage4_centre_and_offcentre_fd_with_read_factor(ll, b1e12_plan):
    """GPU version of the stage-4 lazy-zoom injection test: b1e12 centre & off-centre fd, 1x & 3x read_factor."""
    plan, plan_d = b1e12_plan
    assert ll.lib.vn_gpu_plan_eligible(plan.ptr) == 1

    data_1x = _make_b1e12_data(ll, plan, plan_d, mult=1.0, noise_scale=0.0)
    data_3x = _make_b1e12_data(ll, plan, plan_d, mult=3.0, noise_scale=0.0)
    geom = plan.tile(TILE_ID, data_1x)
    T4 = plan_d["stages"][4]["T"]  # ~1088252 s
    df_tol = 2.0 / T4
    dfd_tol = 1.0e-11

    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        for fd_off in (0.0, 1.0e-10):
            inj = [{
                "f": geom["f_c"] + 0.00123,
                "fd": geom["fd_c"] + fd_off,
                "fdd": geom["fdd_c"],
                "h0": 0.13,
                "cosi": 0.5,
                "psi": 0.3,
                "phi0": 0.7,
            }]
            r1_cpu = execute_tile(ll, plan, data_1x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                                  nthreads=2, inject=inj, backend="auto")
            r3_cpu = execute_tile(ll, plan, data_3x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                                  nthreads=2, inject=inj, backend="auto")

            r1_gpu = execute_tile(ll, plan, data_1x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                                  nthreads=1, inject=inj, backend="gpu")
            st1 = lowlevel.gpu_exec_last_stats(ll)
            assert st1["mode"] == 2
            assert st1["vram_peak_bytes"] <= VRAM_BUDGET_BYTES

            r3_gpu = execute_tile(ll, plan, data_3x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                                  nthreads=1, inject=inj, backend="gpu")
            st3 = lowlevel.gpu_exec_last_stats(ll)
            assert st3["mode"] == 2
            assert st3["vram_peak_bytes"] <= VRAM_BUDGET_BYTES

            assert r1_gpu["conformance"]["survivors"][4] > 0, f"GPU 1x dropped signal at fd_off={fd_off}"
            assert r3_gpu["conformance"]["survivors"][4] > 0, f"GPU 3x dropped signal at fd_off={fd_off}"

            c1, c3 = r1_gpu["candidates"], r3_gpu["candidates"]
            i1, i3 = int(np.argmax(c1["stat"])), int(np.argmax(c3["stat"]))
            s1, s3 = float(c1["stat"][i1]), float(c3["stat"][i3])

            assert s1 > 200.0
            assert 2.5 < (s3 / s1) < 3.5, f"expected ~3x coherent gain on GPU from read_factor=3, got {s3}/{s1}"
            assert abs(float(c1["f"][i1]) - inj[0]["f"]) < df_tol
            assert abs(float(c3["f"][i3]) - inj[0]["f"]) < df_tol
            assert abs(float(c1["fd"][i1]) - inj[0]["fd"]) < dfd_tol
            assert abs(float(c3["fd"][i3]) - inj[0]["fd"]) < dfd_tol

            # GPU equals CPU at fp32 tolerance on both 1x and 3x runs.
            _assert_gpu_matches_cpu(r1_cpu, r1_gpu)
            _assert_gpu_matches_cpu(r3_cpu, r3_gpu)

            # Base pass stays sliced to T_read (1x), while stage 4 lazily re-preps the 3x span on GPU.
            p1_0 = r1_gpu["counters"]["prep"]["units"].get("pass_sample", 0)
            p1_4 = r1_gpu["counters"]["stages"][4]["units"].get("pass_sample", 0)
            p3_0 = r3_gpu["counters"]["prep"]["units"].get("pass_sample", 0)
            p3_4 = r3_gpu["counters"]["stages"][4]["units"].get("pass_sample", 0)
            assert p1_4 == 0
            assert 0.95 < (p3_0 / p1_0) < 1.05
            assert 2.8 < (p3_4 / p3_0) < 3.2
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


def test_gpu_b1e12_stage4_unit_noise_offcentre_fd(ll, b1e12_plan):
    """Exact PLAN-3 failure case on GPU: unit-variance Gaussian noise + off-centre fd injection on b1e12."""
    _, plan_d_orig = b1e12_plan
    # Mirror test_zoom_fix.py: with stage-0 FDMT searching all 584 fd templates (66.2M templates,
    # q0=0.00675 -> ~447k noise survivors/tile), b1e12.plan.json's static per_tile cap (200k) triggers
    # VN_OVF_DECLARE on the loudest clusters (incl. the signal).
    plan_d = json.loads(json.dumps(plan_d_orig))
    plan_d["stages"][0]["select"]["cap"]["per_tile"] = 1_000_000
    from vernier import plan as planmod
    plan = Plan(ll, planmod.canonical_bytes(plan_d))
    data = _make_b1e12_data(ll, plan, plan_d, mult=1.0, noise_scale=1.0, seed=12345)
    geom = plan.tile(TILE_ID, data)
    inj = [{
        "f": geom["f_c"] + 0.00123,
        "fd": geom["fd_c"] + 1.0e-10,
        "fdd": geom["fdd_c"],
        "h0": 0.10,
        "cosi": 0.5,
        "psi": 0.3,
        "phi0": 0.7,
    }]
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        r_cpu = execute_tile(ll, plan, data, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                             nthreads=2, inject=inj, backend="auto")
        r_gpu = execute_tile(ll, plan, data, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                             nthreads=1, inject=inj, backend="gpu")
        st = lowlevel.gpu_exec_last_stats(ll)
        assert st["mode"] == 2
        assert st["vram_peak_bytes"] <= VRAM_BUDGET_BYTES

        assert r_gpu["conformance"]["survivors"][4] > 0
        c = r_gpu["candidates"]
        i = int(np.argmax(c["stat"]))
        assert float(c["stat"][i]) > 250.0
        assert abs(float(c["f"][i]) - inj[0]["f"]) < 2.0 / plan_d["stages"][4]["T"]
        assert abs(float(c["fd"][i]) - inj[0]["fd"]) < 1.0e-11
        _assert_gpu_matches_cpu(r_cpu, r_gpu)
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


def test_gpu_b1e12_read_factor_zero_survivors_skips_reprep(ll, b1e12_plan):
    """When stage 3 produces 0 survivors on 3x data on GPU, stage 4 must not re-prep the extended span."""
    plan, plan_d = b1e12_plan
    data_3x = _make_b1e12_data(ll, plan, plan_d, mult=3.0, noise_scale=0.0)
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        res = execute_tile(ll, plan, data_3x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1, backend="gpu")
        st = lowlevel.gpu_exec_last_stats(ll)
        assert st["mode"] == 2
        assert st["vram_peak_bytes"] <= VRAM_BUDGET_BYTES
        assert res["conformance"]["survivors"][3] == 0
        assert res["conformance"]["survivors"][4] == 0
        assert res["counters"]["stages"][4]["units"].get("pass_sample", 0) == 0
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


@pytest.mark.gpu_mem(6)
def test_gpu_b1e12_stage4_exec_fallback_mode1_matches_cpu(ll, b1e12_plan):
    """Legacy exec.c GPU resident path (mode=1) with inject + read_factor=3 also matches CPU."""
    plan, plan_d = b1e12_plan
    data_3x = _make_b1e12_data(ll, plan, plan_d, mult=3.0, noise_scale=0.0)
    geom = plan.tile(TILE_ID, data_3x)
    inj = [{
        "f": geom["f_c"] + 0.00123,
        "fd": geom["fd_c"] + 1.0e-10,
        "fdd": geom["fdd_c"],
        "h0": 0.13,
        "cosi": 0.5,
        "psi": 0.3,
        "phi0": 0.7,
    }]
    r_cpu = execute_tile(ll, plan, data_3x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                         nthreads=2, inject=inj, backend="auto")
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        ll.lib.vn_gpu_exec_set_mode(1)
        r_gpu = execute_tile(ll, plan, data_3x, TILE_ID, flags=ll.lib.VN_EXEC_UNCERTIFIED,
                             nthreads=1, inject=inj, backend="gpu")
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
    _assert_gpu_matches_cpu(r_cpu, r_gpu)
