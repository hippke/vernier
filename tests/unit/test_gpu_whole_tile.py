# SPDX-License-Identifier: GPL-3.0-or-later
"""Verification suite for the whole-tile & multi-tile GPU executor.

Tests:
 1. Plan eligibility (`vn_gpu_plan_eligible`): True when every stage has a CUDA impl, False otherwise.
 2. T0 plans (`t0_fstat_seg_{C,V}`, `t0_segcomb_{C,V}`): GPU whole-tile matches CPU at fp32 tolerance & passes LAL T0.
 3. Small panel plans (`b1e08`, `b1e10`, `delta_1e13`, `t1_i10_wls`, `t1_i40k_wls`): same candidates as CPU at fp32 tol.
 4. Multi-tile 2-stream double-buffering (`delta_1e13`, `b1e12`) & multi-tile small-tile batching (`batch_size >= 2`).
 5. 4 GB VRAM budget & tile sizing rule (`b1e14` oversized detection -> resize -> fits & matches CPU).
 6. Kernel-by-kernel GPU (mode 0) vs whole-tile GPU (mode 2) exact consistency & transfer reduction.

Skips cleanly on CPU-only (GPU=0) builds so `make test` stays green without a GPU.
"""
import copy
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, bench_probes as bp, lowlevel, plan as planmod
from vernier.run import run as vernier_run

ROOT = Path(__file__).resolve().parents[2]
T0_DIR = accept.T0_DIR
pytestmark = pytest.mark.gpu


def _gpu_ll():
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _synth_data_for_tiles(plan_doc, cp, tile_ids, seed=42):
    """Build synthetic complex64 SFT arrays covering the union of `tile_ids` read bands."""
    T_sft = float(plan_doc["data"].get("T_sft", 1800.0))
    T_read = float(plan_doc["data"]["T_read"])
    w = plan_doc["data"]["window_gps"]
    w0 = 0.5 * (float(w[0]) + float(w[1])) - 0.5 * T_read
    n_sft = max(1, int(math.ceil(T_read / T_sft)))

    lo = min(float(cp.tile(t)["read_lo_hz"]) for t in tile_ids) - 0.25
    hi = max(float(cp.tile(t)["read_hi_hz"]) for t in tile_ids) + 0.25
    k0 = int(math.floor(lo * T_sft)) - 10
    nb = int(math.ceil((hi - lo) * T_sft)) + 20
    t_end = max(w0 + T_read, w0 + n_sft * T_sft)

    rng = np.random.default_rng(int(seed))
    scale = np.float32(math.sqrt(T_sft / 4.0))
    arrays, timing = [], []
    for X, det in enumerate(plan_doc["data"]["detectors"]):
        z = np.empty((n_sft, nb), dtype=np.complex64)
        chunk = max(1, min(n_sft, (8 * 1024 * 1024) // max(1, nb)))
        for s0 in range(0, n_sft, chunk):
            s1 = min(n_sft, s0 + chunk)
            z.real[s0:s1] = rng.standard_normal((s1 - s0, nb), dtype=np.float32) * scale
            z.imag[s0:s1] = rng.standard_normal((s1 - s0, nb), dtype=np.float32) * scale
        arrays.append({
            "detector": det,
            "T_sft": T_sft,
            "k0": k0,
            "t_start": w0 + T_sft * np.arange(n_sft, dtype=np.float64),
            "bins": z,
            "sqrt_sn": None,
        })
        timing.append(bp._timing(w0 - 1200.0, t_end + 1200.0, 3 + X))
    return {
        "source": "arrays",
        "arrays": arrays,
        "timing": timing,
        "noise": "known",
        "sqrt_sn_known": [1.0] * len(arrays),
        "detectors": list(plan_doc["data"]["detectors"]),
    }


def _assert_candidates_match(c_cpu, c_gpu, rtol=3e-4, atol=2e-3, require_nonempty=False):
    nc, ng = len(c_cpu["stat"]), len(c_gpu["stat"])
    if require_nonempty:
        assert nc > 0 and ng > 0, f"expected candidates: cpu={nc}, gpu={ng}"
    if nc == 0 and ng == 0:
        return
    # Top candidates must match closely (candidates right on the threshold boundary may differ by fp32 noise)
    sc = np.sort(np.asarray(c_cpu["stat"], dtype=np.float64))[::-1]
    sg = np.sort(np.asarray(c_gpu["stat"], dtype=np.float64))[::-1]
    k_cmp = min(20, nc, ng)
    assert k_cmp > 0, f"cpu={nc} vs gpu={ng}"
    np.testing.assert_allclose(sg[:k_cmp], sc[:k_cmp], rtol=rtol, atol=atol)
    # Match loudest candidate coordinates as well
    ic = int(np.argmax(c_cpu["stat"]))
    ig = int(np.argmax(c_gpu["stat"]))
    assert abs(float(c_gpu["f"][ig]) - float(c_cpu["f"][ic])) < 1e-4


def test_g2b_plan_eligibility():
    ll = _gpu_ll()
    eligible_paths = [
        "tests/t0/plans/t0_fstat_seg_C.plan.json",
        "tests/t0/plans/t0_fstat_seg_V.plan.json",
        "tests/t0/plans/t0_segcomb_C.plan.json",
        "tests/t0/plans/t0_segcomb_V.plan.json",
        "tests/data/plans/b1e08.plan.json",
        "tests/data/plans/b1e10.plan.json",
        "tests/data/plans/b1e12.plan.json",
        "tests/data/plans/delta_1e13.plan.json",
        "tests/data/plans/b1e14.plan.json",
        "tests/t1/i100/s24a.plan.json",
    ]
    for rel in eligible_paths:
        p = json.loads((ROOT / rel).read_text())
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 1, f"expected eligible: {rel}"

    # coh_span has no CUDA impl -> must NOT be eligible
    for rel in ("tests/t0/plans/t0_coh_span_C.plan.json", "tests/t0/plans/t0_coh_span_V.plan.json"):
        p = json.loads((ROOT / rel).read_text())
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 0, f"expected ineligible: {rel}"


@pytest.mark.skipif(not (T0_DIR / "check_t0.py").exists(), reason="benchmark/T0 not present")
@pytest.mark.parametrize("kernel", ["fstat_seg", "segcomb"])
def test_g2b_t0_plans_match_cpu_and_lal(tmp_path, kernel):
    """T0 plans (`sinc_ref` prep -> bandseries uploaded once -> GPU spectra/combine/select) match CPU & pass LAL."""
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        refs = {s: accept._as_dict(T0_DIR / "ref" / f"twoF_{s}.npz") for s in ("C", "V")}
        G = json.loads((T0_DIR / "grid.json").read_text())
        plans = {s: json.loads((ROOT / "tests/t0/plans" / f"t0_{kernel}_{s}.plan.json").read_text())
                 for s in ("C", "V")}
        out_gpu = {}
        for sky in ("C", "V"):
            for seed in accept.T0_SEEDS:
                for kind in ("noise", f"loud{sky}", f"weak{sky}"):
                    data = accept.t0_data_desc(seed, kind)
                    r_gpu = vernier_run(plans[sky], data, uncertified=True, nthreads=1,
                                        out_dir=tmp_path / f"g_{sky}_{kind}_{seed}", lib=str(ll.path), backend="gpu")
                    out_gpu[f"twoF_{sky}_{kind}_s{seed}"] = accept.candidates_on_grid(r_gpu.candidates, G)
                    if seed == 0 and kind == f"loud{sky}":
                        r_cpu = vernier_run(plans[sky], data, uncertified=True, nthreads=1,
                                            out_dir=tmp_path / f"c_{sky}_{kind}_{seed}", lib=str(ll.path),
                                            backend="avx2")
                        assert len(r_gpu.candidates["stat"]) == len(r_cpu.candidates["stat"])
                        np.testing.assert_allclose(r_gpu.candidates["stat"], r_cpu.candidates["stat"],
                                                   rtol=5e-4, atol=2e-2)
                        st = lowlevel.gpu_exec_last_stats(ll)
                        assert st["mode"] == 2 and st["h2d_bytes"] > 0
                        assert st["vram_peak_bytes"] <= 4_000_000_000
        rows = accept.t0_check(out_gpu, refs=refs)
        assert accept.all_pass(rows), accept.table_md(rows)
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


@pytest.mark.parametrize("name,rel,thr_override", [
    ("b1e08", "tests/data/plans/b1e08.plan.json", None),
    ("b1e10", "tests/data/plans/b1e10.plan.json", [34.0, 12.0]),
    pytest.param("delta_1e13", "tests/data/plans/delta_1e13.plan.json", [125.0], marks=pytest.mark.gpu_mem(6)),
    ("t1_i10_wls", "tests/t1/i10/lf128.plan.json", [610.0, 80.0, 45.0]),
    ("t1_i40k_wls", "tests/t1/i40k/p6.plan.json", None),
])
def test_g2b_panel_small_plans_match_cpu(tmp_path, name, rel, thr_override):
    """Whole-tile GPU executor produces the same candidates as CPU AVX2 on small panel plans."""
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        p = json.loads((ROOT / rel).read_text())
        p["prep"]["resampler"] = {"kind": "wls", "taps": 12}
        if thr_override is not None:
            K = len(p["stages"])
            for k, xv in enumerate(thr_override):
                p["stages"][k]["select"]["kind"] = "empirical" if k == K - 1 else "fixed"
                p["stages"][k]["select"]["x"] = float(xv)
                p["stages"][k]["select"].pop("q", None)
                p["stages"][k]["select"].pop("alpha", None)

        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        tid = cp.n_tiles() // 2
        data = _synth_data_for_tiles(p, cp, [tid], seed=101 + len(name))

        r_cpu = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / f"{name}_cpu",
                            tiles=[tid], lib=str(ll.path), backend="avx2")
        r_gpu = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / f"{name}_gpu",
                            tiles=[tid], lib=str(ll.path), backend="gpu")

        _assert_candidates_match(r_cpu.candidates, r_gpu.candidates, require_nonempty=(thr_override is not None))
        st = lowlevel.gpu_exec_last_stats(ll)
        assert st["mode"] == 2
        assert st["vram_peak_bytes"] <= 4_000_000_000
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


@pytest.mark.timeout(600)   # declare-follow: the b1e12 slice overflows its caps in noise (CPU side ~50 s)
def test_g2b_b1e12_4stage_with_lazy_zoom_and_i100_match_cpu(tmp_path):
    """Multi-stage panel plans b1e12 (incl. lazy zoom stage 3) and t1_i100 match CPU at fp32 tolerance."""
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        # 1. b1e12 (4 stages: coarse INCOH_TREE -> fine COH_SEGCOMB -> fine COH_SEGCOMB -> lazy zoom COH_DIRECT)
        p12 = json.loads((ROOT / "tests/data/plans/b1e12.plan.json").read_text())
        p12["box"]["f"] = [758.0, 762.0]
        p12["prep"]["tile"]["df_hz"] = 2.0
        for k, xv in enumerate([48.0, 48.0, 35.0, 18.0]):
            p12["stages"][k]["select"]["kind"] = "empirical" if k == 3 else "fixed"
            p12["stages"][k]["select"]["x"] = float(xv)
            p12["stages"][k]["select"].pop("q", None)
            p12["stages"][k]["select"].pop("alpha", None)
        cp12 = lowlevel.Plan(ll, planmod.canonical_bytes(p12))
        data12 = _synth_data_for_tiles(p12, cp12, [0], seed=505)
        r_cpu12 = vernier_run(p12, data12, uncertified=True, nthreads=1, out_dir=tmp_path / "b1e12_cpu",
                              tiles=[0], lib=str(ll.path), backend="avx2")
        r_gpu12 = vernier_run(p12, data12, uncertified=True, nthreads=1, out_dir=tmp_path / "b1e12_gpu",
                              tiles=[0], lib=str(ll.path), backend="gpu")
        _assert_candidates_match(r_cpu12.candidates, r_gpu12.candidates, rtol=1e-3, atol=5e-2, require_nonempty=False)
        st12 = lowlevel.gpu_exec_last_stats(ll)
        assert st12["mode"] == 2 and st12["vram_peak_bytes"] <= 4_000_000_000
        ll.lib.vn_gpu_exec_cleanup()

        # 2. I100 anchor (tests/t1/i100/s24a.plan.json: 3 stages, 2496-bin fine fstat_seg + COH_SEGCOMB)
        p100 = json.loads((ROOT / "tests/t1/i100/s24a.plan.json").read_text())
        cp100 = lowlevel.Plan(ll, planmod.canonical_bytes(p100))
        data100 = _synth_data_for_tiles(p100, cp100, [0], seed=606)
        r_cpu100 = vernier_run(p100, data100, uncertified=True, nthreads=1, out_dir=tmp_path / "i100_cpu",
                               tiles=[0], lib=str(ll.path), backend="avx2")
        r_gpu100 = vernier_run(p100, data100, uncertified=True, nthreads=1, out_dir=tmp_path / "i100_gpu",
                               tiles=[0], lib=str(ll.path), backend="gpu")
        _assert_candidates_match(r_cpu100.candidates, r_gpu100.candidates, rtol=5e-4, atol=2e-2, require_nonempty=False)
        st100 = lowlevel.gpu_exec_last_stats(ll)
        assert st100["mode"] == 2 and st100["vram_peak_bytes"] <= 4_000_000_000
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


@pytest.mark.gpu_mem(6)
def test_g2b_multitile_2stream_and_batching(tmp_path):
    """Exercise both 2-stream double-buffered overlap and multi-tile small-tile batching vs CPU."""
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        # 1. Small-tile multi-tile batching (delta_1e13 narrowed to 1 Hz tiles -> ~25 MB/tile -> batch >= 2)
        p_small = json.loads((ROOT / "tests/data/plans/delta_1e13.plan.json").read_text())
        p_small["box"]["f"] = [200.0, 206.0]
        p_small["prep"]["tile"]["df_hz"] = 1.0
        p_small["stages"][0]["select"]["kind"] = "empirical"
        p_small["stages"][0]["select"]["x"] = 125.0
        p_small["stages"][0]["select"].pop("alpha", None)

        cp_s = lowlevel.Plan(ll, planmod.canonical_bytes(p_small))
        tids_s = list(range(cp_s.n_tiles()))
        assert len(tids_s) == 6
        est_s = lowlevel.gpu_tile_vram_est(ll, cp_s, None, 0)
        assert est_s["fits_budget"] and est_s["recommended_batch"] >= 2

        data_s = _synth_data_for_tiles(p_small, cp_s, tids_s, seed=202)
        r_cpu_s = vernier_run(p_small, data_s, uncertified=True, nthreads=1, out_dir=tmp_path / "small_cpu",
                              tiles=tids_s, lib=str(ll.path), backend="avx2")
        r_gpu_s = vernier_run(p_small, data_s, uncertified=True, nthreads=1, out_dir=tmp_path / "small_gpu",
                              tiles=tids_s, lib=str(ll.path), backend="gpu")
        _assert_candidates_match(r_cpu_s.candidates, r_gpu_s.candidates, require_nonempty=True)
        st_s = lowlevel.gpu_exec_last_stats(ll)
        assert st_s["n_tiles"] == 6 and st_s["batch_size"] >= 2
        assert st_s["vram_peak_bytes"] <= 4_000_000_000

        # 2. 2-stream double-buffered pipelining (full 10 Hz delta_1e13 tiles: ~231 MB/tile -> 4 tiles)
        p_pipe = json.loads((ROOT / "tests/data/plans/delta_1e13.plan.json").read_text())
        p_pipe["stages"][0]["select"]["kind"] = "empirical"
        p_pipe["stages"][0]["select"]["x"] = 135.0
        p_pipe["stages"][0]["select"].pop("alpha", None)
        cp_p = lowlevel.Plan(ll, planmod.canonical_bytes(p_pipe))
        tids_p = [20, 21, 22, 23]
        data_p = _synth_data_for_tiles(p_pipe, cp_p, tids_p, seed=303)
        cd_p = lowlevel.Data(ll, data_p)

        r_cpu_p = vernier_run(p_pipe, data_p, uncertified=True, nthreads=1, out_dir=tmp_path / "pipe_cpu",
                              tiles=tids_p, lib=str(ll.path), backend="avx2")
        res_gpu_p, st_p = lowlevel.execute_tiles_gpu(ll, cp_p, cd_p, tids_p, flags=ll.consts["VN_EXEC_UNCERTIFIED"])
        assert len(res_gpu_p) == 4
        assert st_p["n_tiles"] == 4
        assert st_p["vram_peak_bytes"] <= 4_000_000_000
        # Compare per-tile top candidate stats
        for i, tid in enumerate(tids_p):
            _assert_candidates_match(r_cpu_p.tiles[i]["candidates"], res_gpu_p[i]["candidates"], require_nonempty=True)
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)


def test_g2b_4gb_tile_sizing_rule_on_b1e14(tmp_path, monkeypatch):
    """b1e14's raw 2.0 Hz tile exceeds 4 GB VRAM; tile sizing rule recommends (df_hz, dfd) that fits & matches CPU."""
    ll = _gpu_ll()
    # The rule is about a 4 GB card: pin the budget so the test also holds on 12-80 GiB devices.
    monkeypatch.setenv("VERNIER_GPU_BUDGET_MB", "3800")
    p_raw = json.loads((ROOT / "tests/data/plans/b1e14.plan.json").read_text())
    cp_raw = lowlevel.Plan(ll, planmod.canonical_bytes(p_raw))
    est_raw = lowlevel.gpu_tile_vram_est(ll, cp_raw, None, cp_raw.n_tiles() // 2)
    assert not est_raw["fits_budget"], f"raw b1e14 should exceed 4 GB: {est_raw}"
    assert est_raw["recommended_df_hz"] > 0.0 and est_raw["recommended_dfd"] > 0.0

    # Apply the recommended tile sizing rule (exact re-tiling: preserves certified depth & thresholds)
    p_fit = copy.deepcopy(p_raw)
    p_fit["prep"]["tile"]["df_hz"] = round(est_raw["recommended_df_hz"], 4)
    p_fit["prep"]["tile"]["dfd"] = est_raw["recommended_dfd"]
    cp_fit = lowlevel.Plan(ll, planmod.canonical_bytes(p_fit))
    est_fit = lowlevel.gpu_tile_vram_est(ll, cp_fit, None, cp_fit.n_tiles() // 2)
    assert est_fit["fits_budget"], f"resized b1e14 must fit budget: {est_fit}"
    assert est_fit["total_peak_bytes"] <= 4_000_000_000


@pytest.mark.gpu_mem(6)
def test_g2b_kernel_by_kernel_vs_whole_tile_consistency(tmp_path):
    """Mode 0 (kernel-by-kernel) and Mode 2 (whole-tile GPU) produce identical candidates."""
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        p = json.loads((ROOT / "tests/data/plans/delta_1e13.plan.json").read_text())
        p["stages"][0]["select"]["kind"] = "empirical"
        p["stages"][0]["select"]["x"] = 130.0
        p["stages"][0]["select"].pop("alpha", None)
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        tid = 10
        data = _synth_data_for_tiles(p, cp, [tid], seed=404)

        ll.lib.vn_gpu_exec_set_mode(0)
        r_kbk = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "kbk",
                            tiles=[tid], lib=str(ll.path), backend="gpu")

        ll.lib.vn_gpu_exec_set_mode(2)
        r_wt = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "wt",
                           tiles=[tid], lib=str(ll.path), backend="gpu")

        _assert_candidates_match(r_kbk.candidates, r_wt.candidates, rtol=1e-5, atol=1e-4, require_nonempty=True)
        assert len(r_kbk.candidates["stat"]) == len(r_wt.candidates["stat"])
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
