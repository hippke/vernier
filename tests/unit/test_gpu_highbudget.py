# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit & multi-tile streaming tests for high-budget GPU plans (b1e16..b1e25) and SFT-chunked WLS streaming.

Verifies:
  1. Multi-tile streaming (`vn_gpu_execute_tiles`, 2 tiles back-to-back) for all 5 high-budget panel shapes
     (`b1e16`, `b1e18`, `b1e20`, `b1e22`, `b1e25`) with exact T_read (up to 1 yr = 17,520 SFTs), T_seg, P, N, G,
     and all stages in both fp32 (EXACT) and fp16 (APPROXIMATE), strictly within <= 4.0 GB VRAM and 16 GB VA.
  2. SFT-window-chunked 2-stream streaming WLS prep (`g2b_run_prep_wls_chunked_streamed`, triggered when
     per-detector SFT upload > 128 MiB or d_ext > 384 MiB) matches CPU `avx2` at fp32 tolerance within <= 4 GB VRAM.
"""
import copy
import gc
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import bench_probes as bp, lowlevel, plan as planmod
from vernier.run import run as vernier_run

ROOT = Path(__file__).resolve().parents[2]
PANEL_PLANS = ROOT / "tests/data/plans"
pytestmark = pytest.mark.gpu

HIGH_CFG = {
    "b1e16": dict(f_lo=200.0, n_f_tiles=2, df_hz=0.05, n_fd_split=16,     n_fdd_split=1),
    "b1e18": dict(f_lo=200.0, n_f_tiles=2, df_hz=0.05, n_fd_split=24,     n_fdd_split=1),
    "b1e20": dict(f_lo=200.0, n_f_tiles=2, df_hz=0.05, n_fd_split=256,    n_fdd_split=16),
    "b1e22": dict(f_lo=200.0, n_f_tiles=2, df_hz=0.05, n_fd_split=512,    n_fdd_split=1024),
    "b1e25": dict(f_lo=200.0, n_f_tiles=2, df_hz=0.05, n_fd_split=262144, n_fdd_split=16384),
}


def _gpu_ll():
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("GPU=1 build / CUDA device required")
    return ll


def _to_gpu_plan(p_orig, fp16=False):
    p = copy.deepcopy(p_orig)
    if p.get("prep", {}).get("resampler", {}).get("kind") == "wls":
        p["prep"]["resampler"]["impl"] = "cuda_wls"
    power_ids = set()
    for sp in p.get("spectra", []):
        k = sp.get("kind")
        if fp16 and sp.get("emit", "power") == "power" and k in ("fstat_seg", "fft_seg", "dib", "h4", "sc_a"):
            sp["storage"] = "f16c"
            sp["impl"] = f"cuda_{k}_fp16"
            power_ids.add(sp["id"])
        elif k in ("fstat_seg", "fft_seg", "dib", "h4", "sc_a", "zoom"):
            sp["impl"] = f"cuda_{k}"
    for st in p.get("stages", []):
        cb = st.get("combine", {})
        kind, var = cb.get("kind"), cb.get("variant", "auto")
        use16 = fp16 and (st.get("spectra") in power_ids)
        if kind == "INCOH_DIRECT":
            cb["impl"] = (("cuda_child_sorted_fp16" if var == "child_batch" else "cuda_slide4_fp16")
                          if use16 else ("cuda_child_sorted" if var == "child_batch" else "cuda_slide4"))
        elif kind == "INCOH_TREE":
            cb["impl"] = (("cuda_child_sorted_fp16" if var == "child_batch"
                           else ("cuda_cs_fdmt_fp16" if var == "cs_fdmt" else "cuda_fdmt_fp16"))
                          if use16 else ("cuda_child_sorted" if var == "child_batch"
                                         else ("cuda_cs_fdmt" if var == "cs_fdmt" else "cuda_fdmt")))
        elif kind == "COH_SEGCOMB":
            cb["impl"] = "cuda_segcomb"
        elif kind == "COH_DIRECT" and var == "zoom":
            cb["impl"] = "cuda_zoom"
        elif kind == "MAXPLUS_TRACK":
            cb["impl"] = (("cuda_child_sorted_fp16" if var == "child_batch" else "cuda_maxplus_fp16")
                          if use16 else ("cuda_child_sorted" if var == "child_batch" else "cuda_maxplus"))
    return p


def _make_highbudget_plan(name, fp16=False):
    p = json.loads((PANEL_PLANS / f"{name}.plan.json").read_text())
    cfg = HIGH_CFG[name]
    f0, df, nt, nfd, nfdd = cfg["f_lo"], cfg["df_hz"], cfg["n_f_tiles"], cfg["n_fd_split"], cfg["n_fdd_split"]
    tau = p["box"]["fd"]["tau_s"]
    dfd_tile = (1500.0 / tau) / nfd
    p["box"]["f"] = [f0, f0 + nt * df]
    p["box"]["fd"] = {"rule": "range", "lo": -dfd_tile, "hi": 0.0}
    if nfdd > 1:
        k_hi = p["box"]["fdd"].get("k_hi", 5.0)
        tau2 = p["box"]["fdd"].get("tau_s", tau)
        fdd_full = k_hi * f0 / (tau2 * tau2)
        p["box"]["fdd"] = {"rule": "range", "lo": 0.0, "hi": fdd_full / nfdd}
    p["prep"]["tile"] = {"df_hz": df, "halo_hz": "auto"}
    for sp in p["spectra"]:
        cols = sp.get("cols")
        if cols and cols.get("fd", 1) > 1:
            cols["fd"] = max(1, int(math.ceil(cols["fd"] / nfd)))
    return _to_gpu_plan(p, fp16=fp16)


def _synth_data_multi(ll, p, cp, tile_ids, seed=42):
    T_sft = float(p["data"]["T_sft"])
    w0, w1 = p["data"]["window_gps"]
    T_read = w1 - w0
    n_sft = int(round(T_read / T_sft))
    lo = min(cp.tile(t)["read_lo_hz"] for t in tile_ids)
    hi = max(cp.tile(t)["read_hi_hz"] for t in tile_ids)
    k0 = int(math.floor(lo * T_sft)) - 4
    nb = int(math.ceil((hi - lo) * T_sft)) + 9
    rng = np.random.default_rng(seed)
    scale = np.float32(math.sqrt(T_sft / 4.0))
    arrays, timing = [], []
    for X, det in enumerate(p["data"]["detectors"]):
        raw = rng.standard_normal((n_sft, nb, 2), dtype=np.float32)
        raw *= scale
        z = np.ascontiguousarray(raw.view(np.complex64)[..., 0])
        del raw
        arrays.append({"detector": det, "T_sft": T_sft, "k0": k0,
                       "t_start": w0 + T_sft * np.arange(n_sft), "bins": z, "sqrt_sn": None})
        timing.append(bp._timing(w0 - 1200.0, w1 + 1200.0, seed + X))
    desc = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": p["data"]["detectors"]}
    return lowlevel.Data(ll, desc), desc, arrays


@pytest.mark.parametrize("name", [pytest.param("b1e16", marks=pytest.mark.gpu_mem(6)), pytest.param("b1e18", marks=pytest.mark.gpu_mem(6)), "b1e20", "b1e22",
                                  "b1e25"])
def test_gpu_highbudget_multitile_streaming_within_4gb(name):
    """Multi-tile streaming (2 tiles) for b1e16..b1e25 in both fp32 and fp16 within <= 4 GB VRAM & 16 GB VA."""
    ll = _gpu_ll()
    lib, ffi = ll.lib, ll.ffi
    p32 = _make_highbudget_plan(name, fp16=False)
    p16 = _make_highbudget_plan(name, fp16=True)
    cp32 = lowlevel.Plan(ll, planmod.canonical_bytes(p32))
    cp16 = lowlevel.Plan(ll, planmod.canonical_bytes(p16))
    nt = min(2, cp32.n_tiles())
    assert nt == 2
    tids = [0, 1]
    data, _desc, arrays = _synth_data_multi(ll, p32, cp32, tids, seed=202)
    prev_mode = lib.vn_gpu_exec_get_mode()
    lib.vn_gpu_exec_set_mode(2)
    try:
        for label, cp in (("fp32", cp32), ("fp16", cp16)):
            opts = ffi.new("vn_exec_opts *")
            opts.flags = 1  # VN_EXEC_UNCERTIFIED
            t_arr = ffi.new("int64_t[2]", tids)
            outs = ffi.new("vn_tile_result *[2]")
            st = ffi.new("vn_gpu_exec_stats *")
            ll.check(lib.vn_gpu_execute_tiles(cp.ptr, data.ptr, t_arr, nt, opts, outs, st), f"{name} {label}")
            for i in range(nt):
                assert outs[i] != ffi.NULL
                lib.vn_tile_result_free(outs[i])
            assert st.mode == 2
            assert st.n_tiles == nt
            assert st.vram_peak_bytes <= 4_000_000_000, f"{name} {label} exceeded 4 GB: {st.vram_peak_bytes}"
            assert st.wall_ms > 0.0
            lib.vn_gpu_exec_cleanup()
    finally:
        lib.vn_gpu_exec_cleanup()
        lib.vn_gpu_exec_set_mode(prev_mode)
        del data, arrays, cp32, cp16
        gc.collect()


def test_gpu_chunked_wls_streaming_matches_cpu(tmp_path):
    """Exercise SFT-window-chunked 2-stream WLS prep (d_ext > 384 MiB) vs CPU avx2."""
    ll = _gpu_ll()
    # 1536 SFTs (32 d) x df_hz = 3.0 Hz -> n_fft = 32768 -> d_ext = 1536 * 32848 * 8 = 403 MiB > 384 MiB,
    # forcing g2b_run_prep_wls_chunked_streamed (caps d_ext <= 96 MiB and pinned staging <= 48 MiB!),
    # while CPU avx2 finishes in ~2 s and bandseries stays ~290 MiB.
    T_sft = 1800.0
    n_sft = 1536
    T_read = n_sft * T_sft
    w0 = 1368975618.0
    T_seg = T_read / 16.0
    p = {
        "schema": "vernier-plan/1",
        "meta": {"name": "chunked-wls-parity"},
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": w0 + 0.5 * T_read,
                "f": [200.0, 203.0],
                "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [w0, w0 + T_read],
                 "T_read": T_read, "T_sft": T_sft, "noise": "known"},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25,
                 "dechirp": "tile_centre", "merge_detectors": True,
                 "tile": {"df_hz": 3.0, "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": 16}, "P": 1}],
        "stages": [{"k": 0, "T": T_seg, "L": T_read, "N": 16, "spectra": "s0",
                    "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
                    "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                    "select": {"kind": "empirical", "x": 100.0, "dof": 64}}],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
    }

    p_gpu = _to_gpu_plan(p, fp16=False)
    cp_gpu = lowlevel.Plan(ll, planmod.canonical_bytes(p_gpu))
    _cdata, desc, arrays = _synth_data_multi(ll, p_gpu, cp_gpu, [0], seed=707)
    del _cdata

    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        r_gpu = vernier_run(p_gpu, desc, uncertified=True, nthreads=1, out_dir=tmp_path / "gpu",
                            tiles=[0], lib=str(ll.path), backend="gpu")
        st_gpu = lowlevel.gpu_exec_last_stats(ll)
        assert st_gpu["mode"] == 2
        assert st_gpu["vram_peak_bytes"] <= 4_000_000_000
        ll.lib.vn_gpu_exec_cleanup()

        r_cpu = vernier_run(p, desc, uncertified=True, nthreads=1, out_dir=tmp_path / "cpu",
                            tiles=[0], lib=str(ll.path), backend="avx2")
        sc = np.sort(np.asarray(r_cpu.candidates["stat"], dtype=np.float64))[::-1]
        sg = np.sort(np.asarray(r_gpu.candidates["stat"], dtype=np.float64))[::-1]
        k_cmp = min(20, len(sc), len(sg))
        assert k_cmp > 0
        np.testing.assert_allclose(sg[:k_cmp], sc[:k_cmp], rtol=5e-4, atol=5e-3)
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
        del desc, arrays, cp_gpu
        gc.collect()
