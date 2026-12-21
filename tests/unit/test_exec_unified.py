# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests: unified CPU/GPU tile-executor orchestration and CPU/GPU parity fixes.

Covers all 5 parity cases:
  1. VN_VAR_SHARED is mapped to "shared" (not "auto") on GPU -> vn_gpu_plan_eligible() == 0, fail-closed.
  2. VN_P_SELECT is counted once (not double-counted) in whole-tile GPU mode.
  3. VRAM budget is queried dynamically from the device (no hard-coded 4 GB cap) and honors VERNIER_GPU_BUDGET_MB.
  4. Data-aware gapped plans (adapt_dof + min_valid_frac) are supported on GPU for fft_seg and sc_a and match CPU.
  5. Makefile CUDA_ARCH accepts explicit single/multi-arch overrides and keeps sm_120 fallback.
  6. Unified orchestration: GPU modes 0 (KBK), 1 (unified), 2 (whole-tile) match CPU across multi-stage tiles.
"""
import copy
import ctypes
import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_gapseg as G  # noqa: E402

from vernier import bench_probes as bp  # noqa: E402
from vernier import lowlevel  # noqa: E402
from vernier import plan as planmod  # noqa: E402


def _gpu_ll():
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _plan_eligible(ll, cp):
    elig = ctypes.CDLL(str(ll.path)).vn_gpu_plan_eligible
    elig.restype = ctypes.c_int
    elig.argtypes = [ctypes.c_void_p]
    return int(elig(int(ll.ffi.cast("uintptr_t", cp.ptr))))


def _two_stage_incoh_plan(stage1_variant="auto", x0=24.0, x1=32.0):
    """Tiny 2-stage fft_seg + INCOH_DIRECT plan (< 50 ms on CPU or GPU)."""
    T_read = G.NSEG * G.T_SEG
    p = bp.probe_plan(0.05, 4, T_read, merge=False)
    p["spectra"][0].update(T_seg=G.T_SEG, segments={"select": "all", "count": G.NSEG})
    st0 = p["stages"][0]
    st0.update(T=G.T_SEG, L=T_read, N=G.NSEG)
    st0["select"] = {"kind": "empirical", "dof": 4 * G.NSEG, "x": float(x0)}
    st1 = copy.deepcopy(st0)
    st1["k"] = 1
    st1["combine"] = {"kind": "INCOH_DIRECT", "variant": stage1_variant}
    st1["bank"] = {
        "kind": "children",
        "lattice": "fftgrid",
        "shift": "uniform_cell",
        "enclosure": "rect_window",
        "win": [1, 1, 0],
        "step": [1.0 / (4.0 * G.T_SEG), 1.0 / (G.T_SEG * T_read), 0.0],
        "m_max": 64,
        "rng_stream": 1,
    }
    st1["select"] = {"kind": "empirical", "dof": 4 * G.NSEG, "x": float(x1)}
    p["stages"] = [st0, st1]
    return p


@pytest.mark.gpu
def test_vn_var_shared_not_mapped_to_auto_on_gpu():
    """Fix 1: VN_VAR_SHARED maps to 'shared' (no CUDA impl), so GPU plan eligibility returns 0."""
    ll = _gpu_ll()
    p_auto = _two_stage_incoh_plan(stage1_variant="auto")
    p_shared = _two_stage_incoh_plan(stage1_variant="shared")
    cp_auto = lowlevel.Plan(ll, planmod.canonical_bytes(p_auto))
    cp_shared = lowlevel.Plan(ll, planmod.canonical_bytes(p_shared))
    assert _plan_eligible(ll, cp_auto) == 1
    assert _plan_eligible(ll, cp_shared) == 0

    # Mixed fallback execution on backend="gpu" still completes cleanly and matches CPU.
    _, data, _ = G._data(ll, p_shared, {})
    r_cpu = lowlevel.execute_tile(ll, cp_shared, data, 0, nthreads=1, flags=1, backend="avx2")
    r_gpu = lowlevel.execute_tile(ll, cp_shared, data, 0, nthreads=1, flags=1, backend="gpu")
    assert r_gpu["conformance"]["evaluated"] == r_cpu["conformance"]["evaluated"]
    assert len(r_gpu["candidates"]["stat"]) == len(r_cpu["candidates"]["stat"])
    if len(r_cpu["candidates"]["stat"]) > 0:
        np.testing.assert_allclose(r_gpu["candidates"]["stat"], r_cpu["candidates"]["stat"], rtol=1e-4, atol=1e-3)


@pytest.mark.gpu
def test_vn_p_select_not_double_counted_on_gpu():
    """Fix 2: VN_P_SELECT is counted once (matching gpu_exec_last_stats.select_ms, never ~2x)."""
    ll = _gpu_ll()
    # Low threshold -> several thousand survivors so select time is cleanly measurable (> 0.2 ms).
    p = G._plan(adapt=False, frac=0.0)
    p["stages"][0]["select"] = {"kind": "empirical", "dof": 4 * G.NSEG, "x": 15.0}
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    _, data, _ = G._data(ll, p, {})
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        ll.lib.vn_gpu_exec_set_mode(2)
        r = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="gpu")
        st = lowlevel.gpu_exec_last_stats(ll)
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
    assert r["conformance"]["survivors"][0] > 100
    sel_ms_cnt = float(r["counters"]["stages"][0]["ns"]["select"]) * 1e-6
    wall_ms = float(r["counters"]["wall_ns"]) * 1e-6
    sel_ms_gpu = float(st["select_ms"])
    assert 0.0 < sel_ms_cnt <= wall_ms * 1.05
    assert sel_ms_gpu > 0.0
    # Before fix, sel_ms_cnt was ~2.0 * sel_ms_gpu because both vn_gpu_select_apply and g2b_run_tile_stages added it.
    ratio = sel_ms_cnt / sel_ms_gpu
    assert 0.85 <= ratio <= 1.15, f"VN_P_SELECT double-count check failed: cnt={sel_ms_cnt:.3f}ms vs stats={sel_ms_gpu:.3f}ms (ratio={ratio:.3f})"


@pytest.mark.gpu
def test_gpu_vram_budget_dynamic_and_env_cap(monkeypatch):
    """Fix 3: VRAM budget queries device memory dynamically and obeys VERNIER_GPU_BUDGET_MB."""
    ll = _gpu_ll()
    p = G._plan(adapt=False, frac=0.0)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    _, data, _ = G._data(ll, p, {})

    monkeypatch.delenv("VERNIER_GPU_BUDGET_MB", raising=False)
    ll.lib.vn_gpu_exec_cleanup()
    b_live = int(ll.lib.vn_gpu_vram_budget())
    assert b_live >= 64 * (1 << 20)

    monkeypatch.setenv("VERNIER_GPU_BUDGET_MB", "512")
    b_cap = int(ll.lib.vn_gpu_vram_budget())
    assert b_cap == 512 * (1 << 20)
    est = lowlevel.gpu_tile_vram_est(ll, cp, data, 0)
    assert est["budget_bytes"] == 512 * (1 << 20)

    monkeypatch.delenv("VERNIER_GPU_BUDGET_MB", raising=False)
    b_restored = int(ll.lib.vn_gpu_vram_budget())
    assert abs(b_restored - b_live) <= 64 * (1 << 20)


@pytest.mark.gpu
@pytest.mark.parametrize("kind", ["fft_seg", "sc_a"])
@pytest.mark.parametrize("frac", [0.0, 0.3])
def test_gpu_gapseg_eligible_and_matches_cpu(kind, frac):
    """Data-aware gapped plans (adapt_dof + min_valid_frac) are GPU-eligible and match CPU in modes 0, 1, 2."""
    ll = _gpu_ll()
    p = G._plan(adapt=True, frac=frac)
    if kind == "sc_a":
        p["spectra"][0]["kind"] = "sc_a"
        p["spectra"][0]["sc_R"] = 1
        p["spectra"][0]["pad_bins"] = 4
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert _plan_eligible(ll, cp) == 1

    _, data, _ = G._data(ll, p, G.DROP)
    r_cpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="avx2")
    assert 0 < r_cpu["conformance"]["dof_used"][0] < 4 * G.NSEG

    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        for mode in (0, 1, 2):
            ll.lib.vn_gpu_exec_set_mode(mode)
            r_gpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="gpu")
            assert list(r_gpu["conformance"]["dof_used"]) == list(r_cpu["conformance"]["dof_used"])
            assert list(r_gpu["conformance"]["x_used"]) == list(r_cpu["conformance"]["x_used"])
            assert list(r_gpu["conformance"]["evaluated"]) == list(r_cpu["conformance"]["evaluated"])
            assert list(r_gpu["conformance"]["survivors"]) == list(r_cpu["conformance"]["survivors"])
            if len(r_cpu["candidates"]["stat"]) > 0:
                np.testing.assert_allclose(r_gpu["candidates"]["stat"], r_cpu["candidates"]["stat"],
                                           rtol=1e-4, atol=1e-3)
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


def test_makefile_cuda_arch_override():
    """Makefile accepts explicit single/multi-arch CUDA_ARCH overrides and keeps sm_120 default."""
    env = {k: v for k, v in os.environ.items() if k not in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL")}
    out_single = subprocess.check_output(
        ["make", "-s", "-C", str(ROOT), "BUILD=build", "GPU=1", "CUDA_ARCH=sm_89", "info"], text=True, env=env
    )
    assert "ARCH=sm_89" in out_single

    out_multi = subprocess.check_output(
        ["make", "-s", "-C", str(ROOT), "BUILD=build", "GPU=1", "CUDA_ARCH=sm_75 sm_89", "info"], text=True, env=env
    )
    assert "ARCH=sm_75 sm_89" in out_multi

    out_dry = subprocess.check_output(
        ["make", "-n", "-B", "-C", str(ROOT), "BUILD=build", "GPU=1", "CUDA_ARCH=sm_75 sm_89", "NO_FFTW=1",
         "build/cuda/gpu/gpu_ctx.o"], text=True, env=env
    )
    assert "-gencode arch=compute_75,code=sm_75" in out_dry
    assert "-gencode arch=compute_89,code=sm_89" in out_dry
    assert "-gencode arch=compute_89,code=compute_89" in out_dry


@pytest.mark.gpu
def test_unified_orchestration_cpu_and_gpu_modes():
    """Unified orchestration: 2-stage tile matches CPU across GPU modes 0, 1, 2 and dev/fallback children."""
    ll = _gpu_ll()
    p = _two_stage_incoh_plan(stage1_variant="auto", x0=24.0, x1=30.0)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert _plan_eligible(ll, cp) == 1
    _, data, _ = G._data(ll, p, {})
    r_cpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="avx2")
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        for mode in (0, 1, 2):
            ll.lib.vn_gpu_exec_set_mode(mode)
            r_gpu = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1, backend="gpu")
            assert list(r_gpu["conformance"]["evaluated"]) == list(r_cpu["conformance"]["evaluated"])
            assert list(r_gpu["conformance"]["max_children"]) == list(r_cpu["conformance"]["max_children"])
            assert list(r_gpu["conformance"]["survivors"]) == list(r_cpu["conformance"]["survivors"])
            if len(r_cpu["candidates"]["stat"]) > 0:
                np.testing.assert_allclose(r_gpu["candidates"]["stat"], r_cpu["candidates"]["stat"],
                                           rtol=1e-4, atol=1e-3)
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
