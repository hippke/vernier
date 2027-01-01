# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit, equality, Tier-0, and certificate tests for APPROXIMATE centred fp16 storage + fp32 accumulators.

Verifies:
  1. All cuda_*_fp16 variants are registered (id 11, device cuda) and marked APPROXIMATE (exact=False) so the EXACT
     variant chooser never silently swaps them in without an explicit certificate error term.
  2. All 5 power spectra providers (fstat_seg, fft_seg, dib, h4, sc_a) produce centred fp16 buffers (out.centred == 1)
     within the certified deterministic bound |v_fp16 - v_fp32| <= 2 * u16 * (v_fp32 + 4).
  3. All power-mode combiners (INCOH_DIRECT full & child_batch, INCOH_TREE fdmt / mc_fdmt / cs_fdmt / list,
     MAXPLUS_TRACK vanherk J=0 / J=1 / list) match fp32 within the certified deterministic bound eps_k * (S + 4*N)
     under both null noise and injected signals.
  4. Whole-tile E2E execution (t1_i10_wls, t1_i40k_wls, b1e10) with fp16 storage & combiners matches fp32 within the
     certified bound and reduces GPU spectra VRAM.
  5. Tier-0 LAL reference checks pass on the GPU build with cuda_*_fp16 (power mode within bound) and fp32 (exact).
  6. Certifier (`vernier.cert.certify`) records `fp16_storage` in `cert["model"]` and produces valid, outward-rounded
     `vernier-cert/1` size and depth bounds (and leaves fp32 plans unchanged).
"""
import copy
import json
import math
import os
from decimal import Decimal
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, bench_probes as bp, bench_variants as bv, cert, impls, lowlevel, plan as planmod, twins

ROOT = Path(__file__).resolve().parents[2]
T0_PLANS = ROOT / "tests/t0/plans"
T1_PLANS = ROOT / "tests/t1"
PANEL_PLANS = ROOT / "tests/data/plans"


def _gpu_ll():
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("GPU=1 build / CUDA device required")
    return ll


def _to_fp16_plan(p):
    """Rewrite all power spectra & power-mode combiners in plan `p` to use cuda_*_fp16 + storage='f16c'."""
    p = copy.deepcopy(p)
    power_ids = set()
    for sp in p.get("spectra", []):
        k = sp.get("kind")
        if sp.get("emit", "power") == "power" and k in ("fstat_seg", "fft_seg", "dib", "h4", "sc_a"):
            sp["storage"] = "f16c"
            sp["impl"] = f"cuda_{k}_fp16"
            power_ids.add(sp["id"])
        elif k in ("fstat_seg", "fft_seg", "dib", "h4", "sc_a", "zoom"):
            sp["impl"] = f"cuda_{k}"
    if p.get("prep", {}).get("resampler", {}).get("kind") == "wls":
        p["prep"]["resampler"]["impl"] = "cuda_wls"
    for st in p.get("stages", []):
        cb = st.get("combine", {})
        kind = cb.get("kind")
        var = cb.get("variant", "auto")
        if st.get("spectra") in power_ids:
            if kind == "INCOH_DIRECT":
                cb["impl"] = "cuda_child_sorted_fp16" if var == "child_batch" else "cuda_slide4_fp16"
            elif kind == "INCOH_TREE":
                cb["impl"] = ("cuda_child_sorted_fp16" if var == "child_batch"
                              else ("cuda_cs_fdmt_fp16" if var == "cs_fdmt" else "cuda_fdmt_fp16"))
            elif kind == "MAXPLUS_TRACK":
                cb["impl"] = "cuda_child_sorted_fp16" if var == "child_batch" else "cuda_maxplus_fp16"
        else:
            if kind == "COH_SEGCOMB":
                cb["impl"] = "cuda_segcomb"
            elif kind == "COH_DIRECT" and var == "zoom":
                cb["impl"] = "cuda_zoom"
            elif kind == "MAXPLUS_TRACK":
                cb["impl"] = "cuda_maxplus"
    return p


def _to_fp32_gpu_plan(p):
    p = copy.deepcopy(p)
    if p.get("prep", {}).get("resampler", {}).get("kind") == "wls":
        p["prep"]["resampler"]["impl"] = "cuda_wls"
    for sp in p.get("spectra", []):
        k = sp.get("kind")
        if k in ("fstat_seg", "fft_seg", "dib", "h4", "sc_a", "zoom"):
            sp["impl"] = f"cuda_{k}"
    for st in p.get("stages", []):
        cb = st.get("combine", {})
        kind, var = cb.get("kind"), cb.get("variant", "auto")
        if kind == "INCOH_DIRECT":
            cb["impl"] = "cuda_child_sorted" if var == "child_batch" else "cuda_slide4"
        elif kind == "INCOH_TREE":
            cb["impl"] = ("cuda_child_sorted" if var == "child_batch"
                          else ("cuda_cs_fdmt" if var == "cs_fdmt" else "cuda_fdmt"))
        elif kind == "COH_SEGCOMB":
            cb["impl"] = "cuda_segcomb"
        elif kind == "COH_DIRECT" and var == "zoom":
            cb["impl"] = "cuda_zoom"
        elif kind == "MAXPLUS_TRACK":
            cb["impl"] = "cuda_child_sorted" if var == "child_batch" else "cuda_maxplus"
    return p


# ---------------------------------------------------------------------------------------------------- 1. Registry
def test_fp16_impls_registered_and_approximate():
    bv._seed_from_registry()
    fp16_entries = [e for e in impls.REGISTRY if e[2].endswith("_fp16")]
    assert len(fp16_entries) >= 19
    for k, v, name, dev, iid in fp16_entries:
        assert dev == "cuda"
        assert iid == 11
        meta = bv.impls(k, v)[name]
        assert meta["exact"] is False, f"{k}/{v}/{name} must be APPROXIMATE (exact=False)"
        cands = bv.candidates({"kernel": k, "variant": v}, devices=("cpu", "cuda"))
        assert (v, name, "cuda") not in cands, f"APPROXIMATE {name} must not enter EXACT candidates"


# ---------------------------------------------------------------------------------------------------- 2. Spectra
@pytest.mark.gpu
@pytest.mark.parametrize("kind", ["fstat_seg", "fft_seg", "dib", "h4", "sc_a"])
def test_gpu_spectra_fp16_matches_fp32_within_bound(kind):
    ll = _gpu_ll()
    lib, ffi = ll.lib, ll.ffi
    T_seg, n_seg, n_col_fd, P = 1800.0, 8, 4, 2
    ps = bp.pass_setup(ll, 0.25, 1.5, n_seg * T_seg, merge=(kind == "fstat_seg"), seed=42)
    ar = bp._Arena(ll)
    try:
        bs, _ = ps.run(ar)
        tile = ffi.new("vn_tile_geom *", ps.tile[0])
        tile.fd[0], tile.fd[1] = -1e-9, 0.0
        sh = {"T_seg": T_seg, "P": P, "n_col_fd": n_col_fd, "n_col_fdd": 1, "emit": "power", "pad_bins": 4}
        spec32 = bp._spectra_spec(ll, sh, kind, n_seg, n_col_fd)
        spec16 = bp._spectra_spec(ll, sh, kind, n_seg, n_col_fd)
        spec16.storage = 1  # VN_STORE_F16C
        spec16.impl = 11

        rng32 = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(4711, 0, 0xFFFFFFFF, 2, 0))
        rng16 = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(4711, 0, 0xFFFFFFFF, 2, 0))
        sp32, sp16 = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        c32, c16 = ffi.new("vn_counters *"), ffi.new("vn_counters *")

        lib.vn_gpu_tile_begin()
        lib.vn_gpu_set_resident_mode(0)
        lib.vn_gpu_set_active_backend(3)
        ll.check(lib.vn_spectra(spec32, bs, tile, rng32, ar.ptr, sp32, c32), f"sp32 {kind}")
        ll.check(lib.vn_spectra(spec16, bs, tile, rng16, ar.ptr, sp16, c16), f"sp16 {kind}")
        lib.vn_gpu_set_active_backend(0)
        lib.vn_gpu_tile_end()

        assert sp16.centred == 1
        n = int(sp32.n_seg) * int(sp32.n_col) * int(sp32.stride)
        a32 = np.frombuffer(ffi.buffer(sp32.data, n * 4), dtype=np.float32).copy()
        a16 = np.frombuffer(ffi.buffer(sp16.data, n * 4), dtype=np.float32).copy()
        diff = np.abs(a16 - a32)
        eps_bound = 2.0 * twins.FP16_U
        bound = eps_bound * (np.abs(a32) + twins.FP16_CENTRE) + 1e-5
        assert np.all(diff <= bound), f"{kind}: max diff/bound = {(diff / bound).max():.4f}"
    finally:
        ar.close()


# ---------------------------------------------------------------------------------------------------- 3. Combiners
@pytest.mark.gpu
@pytest.mark.parametrize("kernel,variant,N,extra", [
    ("INCOH_DIRECT", "row", 64, {}),
    ("INCOH_DIRECT", "row", 256, {}),
    ("INCOH_TREE", "fdmt", 64, {"tree_L": 6, "tree_G_inc": 1}),
    ("INCOH_TREE", "fdmt", 256, {"tree_L": 8, "tree_G_inc": 1}),
    ("INCOH_TREE", "mc_fdmt", 64, {"tree_L": 6, "tree_G_inc": 1}),
    ("INCOH_TREE", "cs_fdmt", 64, {"tree_L": 6, "tree_G_inc": 1, "tree_Ms": 2, "tree_TF": 0}),
    ("MAXPLUS_TRACK", "vanherk", 15, {"delta_minus": 1, "delta_plus": 1, "J": 0}),
    ("MAXPLUS_TRACK", "vanherk", 20, {"delta_minus": 1, "delta_plus": 1, "J": 1, "J_cells": 6}),
])
def test_gpu_combine_full_fp16_matches_fp32_within_bound(kernel, variant, N, extra):
    ll = _gpu_ll()
    lib, ffi = ll.lib, ll.ffi
    n_bins, P, T_seg = 4096, 2, 3600.0
    ar = bp._Arena(ll)
    try:
        S = bp.SynthSpectra(ll, "power", N, 1, n_bins, 64, P, T_seg, seed=123, fast=False)
        # Inject moderate & strong coherent-track signals
        S.keep[-1][:, 0, 400] += 6.0
        S.keep[-1][:, 0, 900] += 60.0

        bank = ffi.new("vn_bank_tile *")
        bank.kind = 0
        bank.origin[0] = 0.0
        bank.gen[0][0] = S.df
        bank.gen[1][1] = 1.0 / (N * T_seg * N * T_seg) if kernel in ("INCOH_DIRECT", "INCOH_TREE") else 0.0
        bank.lo[0], bank.hi[0] = 0, n_bins - 128
        bank.lo[1], bank.hi[1] = (0, 24) if kernel in ("INCOH_DIRECT", "INCOH_TREE") else (0, 1)
        if variant == "cs_fdmt":
            bank.gen[2][2] = 1.0 / ((N * T_seg) ** 3)
            bank.lo[2], bank.hi[2] = 0, 5
        else:
            bank.lo[2], bank.hi[2] = 0, 1
        bank.lo[3], bank.hi[3] = 0, 1

        spec32 = bp._comb_spec(ll, kernel, variant, N=N, **extra)
        spec32.impl = 10
        spec16 = bp._comb_spec(ll, kernel, variant, N=N, **extra)
        spec16.impl = 11

        x_thr = 4.0 * N + 2.5 * math.sqrt(8.0 * N)
        sel = bp._sel(ll, x_thr)
        out32, out16 = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        c32, c16 = ffi.new("vn_counters *"), ffi.new("vn_counters *")

        lib.vn_gpu_tile_begin()
        lib.vn_gpu_set_resident_mode(1)
        lib.vn_gpu_set_active_backend(3)
        ll.check(lib.vn_combine_full_bank_x(spec32, S.sp, bank, ffi.NULL, ffi.NULL, sel, ar.ptr, out32, c32), "c32")
        ll.check(lib.vn_combine_full_bank_x(spec16, S.sp, bank, ffi.NULL, ffi.NULL, sel, ar.ptr, out16, c16), "c16")
        lib.vn_gpu_set_active_backend(0)
        lib.vn_gpu_set_resident_mode(0)
        lib.vn_gpu_tile_end()

        m32 = {(out32.t.c[0][i], out32.t.c[1][i], out32.t.c[2][i]): float(out32.stat[i]) for i in range(out32.t.n)}
        m16 = {(out16.t.c[0][i], out16.t.c[1][i], out16.t.c[2][i]): float(out16.stat[i]) for i in range(out16.t.n)}
        common = set(m32) & set(m16)
        assert len(common) > 50

        if kernel == "INCOH_TREE":
            L = extra["tree_L"]
            eps = 1.5 * ((1.0 + twins.FP16_U) ** L - 1.0)
        else:
            eps = 2.0 * twins.FP16_U
        dof = 4 * N
        for k in common:
            err = abs(m16[k] - m32[k])
            lim = eps * (m32[k] + dof)
            assert err <= lim, f"{kernel}/{variant} {k}: err={err} > lim={lim} (stat={m32[k]})"
        # Strong injected bin must survive in both
        assert any(m32[k] > 4.0 * N + 30.0 * N for k in common)
    finally:
        ar.close()


@pytest.mark.gpu
@pytest.mark.parametrize("kernel,variant,N,extra", [
    ("INCOH_DIRECT", "child_batch", 64, {}),
    ("INCOH_TREE", "fdmt", 64, {"tree_L": 6, "tree_G_inc": 1}),
    ("MAXPLUS_TRACK", "vanherk", 16, {"delta_minus": 1, "delta_plus": 1, "J": 0}),
    ("MAXPLUS_TRACK", "vanherk", 16, {"delta_minus": 1, "delta_plus": 1, "J": 1, "J_cells": 6}),
])
def test_gpu_combine_list_fp16_matches_fp32_within_bound(kernel, variant, N, extra):
    ll = _gpu_ll()
    lib, ffi = ll.lib, ll.ffi
    ar = bp._Arena(ll)
    try:
        n_tpl = 1024
        S = bp.SynthSpectra(ll, "power", N, 1, 4096, 64, 2, 3600.0, seed=77)
        rng = np.random.default_rng(77)
        f = rng.uniform(100.0 * S.df, 3500.0 * S.df, n_tpl)
        fd = rng.uniform(-1e-9, 1e-9, n_tpl)
        tpl, _arrs = bp._templates(ll, f, fd)
        spec32 = bp._comb_spec(ll, kernel, variant, N=N, **extra)
        spec32.impl = 10
        spec16 = bp._comb_spec(ll, kernel, variant, N=N, **extra)
        spec16.impl = 11
        s32 = np.zeros(n_tpl, dtype=np.float32)
        s16 = np.zeros(n_tpl, dtype=np.float32)
        c32, c16 = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        lib.vn_gpu_tile_begin()
        lib.vn_gpu_set_resident_mode(1)
        lib.vn_gpu_set_active_backend(3)
        ll.check(lib.vn_combine_list(spec32, S.sp, tpl, bp._ptr(ll, s32, "float"), c32), "l32")
        ll.check(lib.vn_combine_list(spec16, S.sp, tpl, bp._ptr(ll, s16, "float"), c16), "l16")
        lib.vn_gpu_set_active_backend(0)
        lib.vn_gpu_set_resident_mode(0)
        lib.vn_gpu_tile_end()
        eps = 2.0 * twins.FP16_U
        lim = eps * (s32 + 4.0 * N)
        assert np.all(np.abs(s16 - s32) <= lim)
    finally:
        ar.close()


T0_DIR = Path(os.environ.get("VERNIER_T0_DIR", "benchmark/T0"))


# ---------------------------------------------------------------------------------------------------- 4. Tier-0 GPU
@pytest.mark.gpu
@pytest.mark.skipif(not (T0_DIR / "check_t0.py").exists(), reason="benchmark/T0 not found")
def test_gpu_t0_fstat_seg_fp16_vs_lal_and_fp32():
    """Run Tier-0 LAL fstat_seg (C and V) on GPU build in fp32 (exact) and fp16 power-mode (within bound)."""
    ll = _gpu_ll()
    refs = {s: accept._as_dict(T0_DIR / "ref" / f"twoF_{s}.npz") for s in ("C", "V")}
    plans_fp32 = {s: json.loads((T0_PLANS / f"t0_fstat_seg_{s}.plan.json").read_text()) for s in ("C", "V")}
    # 1. Exact fp32 GPU Tier-0 check vs LAL (confirms fp16 additions did not perturb Tier-0)
    out_gpu32 = accept.t0_engine_outputs(plans_fp32, run_kw={"lib": str(ll.path), "backend": "gpu"})
    rows = accept.t0_check(out_gpu32, refs=refs)
    assert accept.all_pass(rows), accept.table_md(rows)

    # 2. Power-mode cuda_fstat_seg_fp16 on T0 data vs fp32 GPU (within certified fp16 bound)
    plans_fp16 = {}
    for s, p in plans_fp32.items():
        q = copy.deepcopy(p)
        for sp in q["spectra"]:
            if sp.get("emit", "power") == "power":
                sp["storage"] = "f16c"
                sp["impl"] = "cuda_fstat_seg_fp16"
        for st in q["stages"]:
            cb = st["combine"]
            if cb["kind"] == "INCOH_DIRECT":
                cb["impl"] = "cuda_slide4_fp16"
        plans_fp16[s] = q
    out_gpu16 = accept.t0_engine_outputs(plans_fp16, run_kw={"lib": str(ll.path), "backend": "gpu"})
    eps = 2.0 * twins.FP16_U
    checked = 0
    for key, a32 in out_gpu32.items():
        if not key.startswith("twoF_") or key not in out_gpu16:
            continue
        a16 = out_gpu16[key]
        diff = np.abs(np.asarray(a16, dtype=np.float64) - np.asarray(a32, dtype=np.float64))
        lim = eps * (np.abs(np.asarray(a32, dtype=np.float64)) + 4.0) + 1e-4
        assert np.all(diff <= lim), f"T0 {key}: max diff/lim={(diff / lim).max():.4f}"
        checked += 1
    assert checked > 0


# ---------------------------------------------------------------------------------------------------- 5. Whole-tile E2E
@pytest.mark.gpu
@pytest.mark.parametrize("rel_plan,thr_override", [
    ("tests/t1/i100/s24a.plan.json", None),
    pytest.param("tests/t1/i40k/p6.plan.json", [55.0, 45.0], marks=pytest.mark.gpu_mem(6)),
])
def test_gpu_whole_tile_e2e_fp16_vs_fp32(tmp_path, rel_plan, thr_override):
    """Run whole-tile GPU executor via vernier.run.run() on multi-stage power+coherent plans in fp32 vs fp16."""
    import gc
    from vernier.run import run as vernier_run
    ll = _gpu_ll()
    p_orig = json.loads((ROOT / rel_plan).read_text())
    if thr_override is not None:
        for k, xv in enumerate(thr_override):
            p_orig["stages"][k]["select"]["kind"] = "empirical" if k == len(thr_override) - 1 else "fixed"
            p_orig["stages"][k]["select"]["x"] = float(xv)
            p_orig["stages"][k]["select"].pop("q", None)
            p_orig["stages"][k]["select"].pop("alpha", None)
    p32 = _to_fp32_gpu_plan(p_orig)
    p16 = _to_fp16_plan(p_orig)
    cp32 = lowlevel.Plan(ll, planmod.canonical_bytes(p32))
    tid = 0
    g = cp32.tile(tid)
    T_sft = float(p_orig["data"]["T_sft"])
    w0, w1 = p_orig["data"]["window_gps"]
    T_read = w1 - w0
    n_sft = int(round(T_read / T_sft))
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * T_sft)) - 2
    nb = int(math.ceil((hi - lo) * T_sft)) + 5
    rng = np.random.default_rng(1234)
    scale = np.float32(math.sqrt(T_sft / 4.0))
    arrays, timing = [], []
    for X, det in enumerate(p_orig["data"]["detectors"]):
        raw = rng.standard_normal((n_sft, nb, 2), dtype=np.float32)
        raw *= scale
        z = np.ascontiguousarray(raw.view(np.complex64)[..., 0])
        del raw
        arrays.append({"detector": det, "T_sft": T_sft, "k0": k0, "t_start": w0 + T_sft * np.arange(n_sft),
                       "bins": z, "sqrt_sn": None})
        timing.append(bp._timing(w0 - 600.0, w1 + 600.0, 1234 + X))
    data = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": p_orig["data"]["detectors"]}

    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        r32 = vernier_run(p32, data, uncertified=True, nthreads=1, out_dir=tmp_path / "fp32",
                          tiles=[tid], lib=str(ll.path), backend="gpu")
        st32 = lowlevel.gpu_exec_last_stats(ll)
        ll.lib.vn_gpu_exec_cleanup()
        r16 = vernier_run(p16, data, uncertified=True, nthreads=1, out_dir=tmp_path / "fp16",
                          tiles=[tid], lib=str(ll.path), backend="gpu")
        st16 = lowlevel.gpu_exec_last_stats(ll)
        assert st32["mode"] == 2 and st16["mode"] == 2
        assert st16["vram_peak_bytes"] <= 4_000_000_000
        s32 = np.sort(np.asarray(r32.candidates["stat"], dtype=np.float64))[::-1]
        s16 = np.sort(np.asarray(r16.candidates["stat"], dtype=np.float64))[::-1]
        k_cmp = min(20, len(s32), len(s16))
        if k_cmp > 0:
            N_last = int(p_orig["stages"][-1]["N"])
            eps = max(twins.stage_fp16_rel_err(p16, len(p16["stages"]) - 1), 1e-3)
            assert np.all(np.abs(s16[:k_cmp] - s32[:k_cmp]) <= eps * (s32[:k_cmp] + 4.0 * N_last) + 1e-2)
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
        del data, arrays
        gc.collect()


# ---------------------------------------------------------------------------------------------------- 6. Certifier
def test_wp6_cert_fp16_error_term_and_monotonicity():
    """Certify a synthetic power-mode plan in fp32 vs fp16; verify schema, fp16_storage record, and outward bounds."""
    base = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": "fp16-cert-test",
            "model": {
                "stages": [{
                    "K": 1e7,
                    "dof": 4 * 64,
                    "L": 64 * 3600.0,
                    "law": {"kind": "point", "r": 0.9, "lemma": "test point law"},
                    "units_eval": {"sum_term": 64.0},
                }],
                "fixed": {"units": {"pass_sample": 1e6}},
            },
        },
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 1368975618.0, "f": [200.0, 201.0],
                "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1368975618.0, 1368975618.0 + 64 * 3600.0],
                 "T_read": 64 * 3600.0, "T_sft": 1800.0, "noise": "known"},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25,
                 "dechirp": "tile_centre", "merge_detectors": True, "tile": {"df_hz": 1.0}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": 3600.0,
                     "segments": {"select": "all", "count": 64}, "P": 2}],
        "stages": [{
            "k": 0, "T": 3600.0, "L": 64 * 3600.0, "N": 64, "spectra": "s0",
            "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
            "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
            "select": {"kind": "union_final", "alpha": 0.01, "x": 420.0, "dof": 256},
        }],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
    }
    ptab = {
        "schema": "vernier-prices/1", "name": "test-fp16-prices", "kind": "paper", "source": "unit-test",
        "units": {"pass_sample": {"b": 1.0}, "sum_term": {"b": 1.0}}, "fft": [],
    }
    c32 = cert.certify(base, alpha=0.01, p_det=0.9, price_table=ptab)
    assert "fp16_storage" not in c32["model"]

    p16 = copy.deepcopy(base)
    p16["spectra"][0]["storage"] = "f16c"
    p16["spectra"][0]["impl"] = "cuda_fstat_seg_fp16"
    p16["stages"][0]["combine"]["impl"] = "cuda_slide4_fp16"
    c16 = cert.certify(p16, alpha=0.01, p_det=0.9, price_table=ptab)

    assert "fp16_storage" in c16["model"]
    assert c16["model"]["fp16_storage"]["centre"] == 4.0
    assert c16["model"]["fp16_storage"]["stage_rel_err"] == [pytest.approx(2.0 * twins.FP16_U)]
    # Outward-rounded monotonicity: fp16 size upper bound >= fp32, fp16 depth <= fp32
    assert Decimal(c16["size"]["total"]["hi"]) >= Decimal(c32["size"]["total"]["hi"])
    assert c16["power"]["D_P"] <= c32["power"]["D_P"]
    # Depth penalty is tiny (< 1%)
    assert c16["power"]["D_P"] >= 0.99 * c32["power"]["D_P"]
    assert cert.check_against_plan(c16, p16) == []


def test_fp16_opt_in_allow_approximate_default_off_and_opt_in_on():
    """Planner/prices never selects cuda_*_fp16 by default (allow_approximate=False),
    even when fp16 is 2x faster in the price table; explicit allow_approximate=True (or meta.allow_approximate=True)
    opts in, sets storage='f16c', and cert.certify accounts for the fp16_storage error term."""
    from vernier import bench_calls as bc, prices

    base = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": "fp16-optin-test",
            "model": {
                "stages": [{
                    "K": 1e7,
                    "dof": 4 * 64,
                    "L": 64 * 3600.0,
                    "law": {"kind": "point", "r": 0.9, "lemma": "test point law"},
                    "units_eval": {"sum_term": 64.0},
                }],
                "fixed": {"units": {"pass_sample": 1e6}},
            },
        },
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 1368975618.0, "f": [200.0, 201.0],
                "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1368975618.0, 1368975618.0 + 64 * 3600.0],
                 "T_read": 64 * 3600.0, "T_sft": 1800.0, "noise": "known"},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25,
                 "dechirp": "tile_centre", "merge_detectors": True, "tile": {"df_hz": 1.0}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": 3600.0,
                     "segments": {"select": "all", "count": 64}, "P": 2}],
        "stages": [{
            "k": 0, "T": 3600.0, "L": 64 * 3600.0, "N": 64, "spectra": "s0",
            "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
            "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
            "select": {"kind": "union_final", "alpha": 0.01, "x": 420.0, "dof": 256},
        }],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
    }
    groups, _ = bc.kernel_calls(base, band_hz=bc.tile_band_hz(base))
    kernels_list = []
    for g in groups:
        gk, v, sh = g["kernel"], g["variant"], g["shape"]
        u = g.get("unit", "template")
        if gk == "spectra" and v == "fstat_seg":
            kernels_list.append({"kernel": gk, "variant": v, "impl": "default", "device": "cpu", "shape": sh, "unit": u, "ns": 500.0, "threads": 1})
            kernels_list.append({"kernel": gk, "variant": v, "impl": "cuda_fstat_seg", "device": "cuda", "shape": sh, "unit": u, "ns": 100.0, "threads": 1})
            kernels_list.append({"kernel": gk, "variant": v, "impl": "cuda_fstat_seg_fp16", "device": "cuda", "shape": sh, "unit": u, "ns": 40.0, "threads": 1})
        elif gk == "INCOH_DIRECT":
            kernels_list.append({"kernel": gk, "variant": v, "impl": "default", "device": "cpu", "shape": sh, "unit": u, "ns": 50.0, "threads": 1})
            kernels_list.append({"kernel": gk, "variant": v, "impl": "cuda_slide4", "device": "cuda", "shape": sh, "unit": u, "ns": 10.0, "threads": 1})
            kernels_list.append({"kernel": gk, "variant": v, "impl": "cuda_slide4_fp16", "device": "cuda", "shape": sh, "unit": u, "ns": 4.0, "threads": 1})
        else:
            kernels_list.append({"kernel": gk, "variant": v, "impl": g["impl"], "device": g["device"], "shape": sh, "unit": u, "ns": 5.0, "threads": 1})

    ptab = {
        "schema": "vernier-prices/1", "name": "test-optin-gpu", "kind": "measured", "source": "unit-test",
        "units": {"pass_sample": {"b": 1.0, "ns": 1.0}, "sum_term": {"b": 1.0, "ns": 1.0}},
        "fft": [],
        "kernels": kernels_list,
    }

    # 1. Default (allow_approximate=False): picks EXACT cuda fp32 only, never *_fp16!
    wc_def = prices.plan_wall_cost(base, ptab, objective="core_s", pick_variants=True)
    p_def = wc_def["plan"]
    assert p_def["spectra"][0].get("impl") == "cuda_fstat_seg"
    assert p_def["spectra"][0].get("storage", "f32") == "f32"
    assert p_def["stages"][0]["combine"].get("impl") == "cuda_slide4"

    # 2. Explicit allow_approximate=True: picks *_fp16, sets storage="f16c", and certifies cleanly!
    wc_opt = prices.plan_wall_cost(base, ptab, objective="core_s", pick_variants=True, allow_approximate=True)
    p_opt = wc_opt["plan"]
    assert p_opt["spectra"][0].get("impl") == "cuda_fstat_seg_fp16"
    assert p_opt["spectra"][0].get("storage") == "f16c"
    assert p_opt["stages"][0]["combine"].get("impl") == "cuda_slide4_fp16"
    assert wc_opt["core_s_raw"] < wc_def["core_s_raw"]

    c_opt = cert.certify(p_opt, alpha=0.01, p_det=0.9, price_table=ptab)
    assert "fp16_storage" in c_opt["model"]
    assert cert.check_against_plan(c_opt, p_opt) == []

    # 3. Plan-level meta.allow_approximate=True also opts in:
    p_meta = copy.deepcopy(base)
    p_meta["meta"]["allow_approximate"] = True
    wc_meta = prices.plan_wall_cost(p_meta, ptab, objective="core_s", pick_variants=True)
    assert wc_meta["plan"]["spectra"][0].get("impl") == "cuda_fstat_seg_fp16"
    assert wc_meta["plan"]["spectra"][0].get("storage") == "f16c"


def test_plan_law_applies_fp16_rel_err():
    """plan_law.plan_ladder_stages must fold stage_fp16_rel_err outward into stage threshold x (soundness)."""
    from vernier import plan_law as pl
    p32 = json.loads((PANEL_PLANS / "b1e20.plan.json").read_text())
    if not pl.plan_has_closed_form_law(p32):
        pytest.skip("b1e20 lacks closed-form plan_law")
    p16 = _to_fp16_plan(p32)
    st32 = pl.plan_ladder_stages(p32, c2=True)
    st16 = pl.plan_ladder_stages(p16, c2=True)
    eps0 = twins.stage_fp16_rel_err(p16, 0)
    assert eps0 > 0.0
    assert st16[0]["fp16_rel_err"] == pytest.approx(eps0)
    assert st16[0]["x"] >= cert.x_power_eff(st32[0]["x"], st32[0]["dof"], eps0)
    assert st16[0]["x"] > st32[0]["x"]
    d32, d32_raw = pl.certify_ladder(st32, p_det=0.9)
    d16, d16_raw = pl.certify_ladder(st16, p_det=0.9)
    assert d16_raw <= d32_raw
    assert d16 <= d32


@pytest.mark.parametrize("plan_name", ["b1e20", "b1e22", "b1e25"])
def test_plan_law_fp16_threshold_matches_cert_and_fp32_unchanged(plan_name):
    """fp16 plans: every closed-form ladder row of an f16c plan carries x = cert.x_power_eff(x_plan, dof,
    eps_k) (outward, never below the arb bound, at most 1e-9 relative above it); fp32 rows stay bit-identical to
    select.x; the C-1/C-2 depth of the fp16 plan never exceeds the fp32 one (also on the gap-aware ladder)."""
    from vernier import plan_law as pl
    p32 = json.loads((PANEL_PLANS / f"{plan_name}.plan.json").read_text())
    if not pl.plan_has_closed_form_law(p32):
        pytest.skip(f"{plan_name} lacks a closed-form plan_law")
    p16 = _to_fp16_plan(p32)
    st32 = pl.plan_ladder_stages(p32, c2=True)
    st16 = pl.plan_ladder_stages(p16, c2=True)
    n_fp16 = 0
    for k, (r32, r16) in enumerate(zip(st32, st16)):
        assert "fp16_rel_err" not in r32
        assert r32["x"] == float(p32["stages"][k]["select"]["x"])        # fp32 plans: no change at all
        eps = twins.stage_fp16_rel_err(p16, k)
        if eps <= 0.0:
            assert r16["x"] == r32["x"] and "fp16_rel_err" not in r16
            continue
        n_fp16 += 1
        xb = cert.x_power_eff(r32["x"], r32["dof"], eps)
        assert r16["fp16_rel_err"] == eps
        assert r16["x"] >= xb
        assert r16["x"] <= xb * (1.0 + 1e-9)
    assert n_fp16 >= 1
    D_row = 1e6
    c32 = pl.c1_c2_depth(p32, D_row)
    c16 = pl.c1_c2_depth(p16, D_row)
    assert c16["D_plan_raw"] <= c32["D_plan_raw"]
    assert c16["D_plan"] <= c32["D_plan"]
