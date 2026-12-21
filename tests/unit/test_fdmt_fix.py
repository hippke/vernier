# SPDX-License-Identifier: GPL-3.0-or-later
"""FDMT / INCOH_TREE regression tests:
1. C plan decoder == Python twin bank derivation for INCOH_TREE (FDMT / CS-FDMT),
   multi-segment INCOH_DIRECT, half-bin filters (sc_a/dib/h4 eff_P = 2), and unchanged I4 plans.
2. Stage-0 and end-to-end injection recovery across the tile's fd range for b1e12.
3. Stage-0 and multi-stage (stages 0-2) injection recovery across fd and fdd (m_int = -2..+2)
   for the MTF CS-FDMT (b1e16 sc_a) design.
4. Stage-0 off-centre fd injection recovery for the I10 anchor (asymmetric ref_time_gps).
5. GPU=1 parity with CPU on positive bank.gen[1][1] > 0 (FDMT + CS-FDMT gen[2][2] > 0).
"""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, twins_bank as tb
from vernier.bench_probes import _timing

ROOT = Path(__file__).resolve().parents[2]
B1E12 = ROOT / "tests/data/plans/b1e12.plan.json"
B1E16 = ROOT / "tests/data/plans/b1e16.plan.json"
I10 = ROOT / "tests/t1/i10/lf128.plan.json"


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


def _slice_tile_f(plan_doc, tile, f_lo, df_hz):
    p = json.loads(json.dumps(plan_doc))
    p["box"]["f"] = [float(f_lo), float(f_lo + df_hz)]
    p["box"]["fd"] = {"rule": "range", "lo": float(tile["fd"][0]), "hi": float(tile["fd"][1])}
    p["box"]["fdd"] = {"rule": "range", "lo": float(tile["fdd"][0]), "hi": float(tile["fdd"][1])}
    p["prep"]["tile"]["df_hz"] = float(df_hz)
    return p


def _make_data(ll, plan_doc, tile, mult=1.0, noise_scale=0.0, seed=12345):
    T_read = plan_doc["data"]["T_read"]
    T_sft = plan_doc["data"]["T_sft"]
    ref_t = plan_doc["box"]["ref_time_gps"]
    dets = plan_doc["data"]["detectors"]
    w0, w1 = plan_doc["data"]["window_gps"]
    span = min(w1 - w0, T_read * mult)
    n_sft = int(math.ceil(span / T_sft))
    if abs(ref_t - 0.5 * (w0 + w1)) < 0.25 * (w1 - w0):
        t0 = ref_t - 0.5 * n_sft * T_sft
    else:
        t0 = w0
    t_start = t0 + np.arange(n_sft, dtype=np.float64) * T_sft
    f_lo, f_hi = tile["read_lo_hz"] - 0.1, tile["read_hi_hz"] + 0.1
    k0 = int(math.floor(f_lo * T_sft)) - 100
    k1 = int(math.ceil(f_hi * T_sft)) + 100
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
    return lowlevel.Data(ll, {
        "source": "arrays",
        "arrays": arrays,
        "timing": timings,
        "noise": "known",
        "sqrt_sn_known": [1.0] * len(dets),
    })


@pytest.mark.smoke
@pytest.mark.parametrize("rel,exp_ndim0,exp_anchored0", [
    ("tests/data/plans/b1e10.plan.json", 2, 0),
    ("tests/data/plans/b1e12.plan.json", 2, 0),
    ("tests/data/plans/b1e14.plan.json", 3, 0),
    ("tests/data/plans/b1e16.plan.json", 3, 0),
    ("tests/data/plans/b1e18.plan.json", 3, 0),
    ("tests/data/plans/b3e10.plan.json", 2, 0),
    ("tests/t1/i10/lf128.plan.json", 2, 0),
    ("tests/t1/i40k/p6.plan.json", 2, 1),
])
def test_bank_derivation_matches_twin_across_all_tree_and_direct_plans(ll, rel, exp_ndim0, exp_anchored0):
    """C decoder derive() and Python twins_bank.plan_bank_geom() agree bit-for-bit on all stages."""
    p = json.loads((ROOT / rel).read_text())
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    for k in range(cp.n_stages):
        cb = cp.stage(k).bank
        gb = tb.plan_bank_geom(p, k)
        assert cb.f_bin_hz == gb["f_bin_hz"], (rel, k)
        assert tuple(cb.step) == gb["step"], (rel, k)
        assert cb.anchored == int(gb["anchored"]), (rel, k)
    b0 = cp.stage(0).bank
    assert b0.anchored == exp_anchored0
    ndim0 = 1 + int(b0.step[1] > 0.0) + int(b0.step[2] > 0.0)
    assert ndim0 == exp_ndim0
    # Half-bin filter (sc_a) in b1e16 must use eff_P = 2 (not spec.P = 4)
    if rel.endswith("b1e16.plan.json"):
        sp_c = {s["id"]: s for s in p["spectra"]}["coarse"]
        assert abs(b0.f_bin_hz - 1.0 / (2.0 * sp_c["T_seg"])) <= 1e-18


def _run_b1e12_fd_sweep(ll, p, tid, offsets, mult=3.0, min_final_stat=1500.0):
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    tile = cp.tile(tid)
    p0 = json.loads(json.dumps(p))
    p0["stages"] = [p0["stages"][0]]
    p0["stages"][0]["select"] = {"kind": "empirical", "x": p["stages"][0]["select"]["x"]}
    cp0 = lowlevel.Plan(ll, planmod.canonical_bytes(p0))

    cd = _make_data(ll, p, tile, mult=mult, noise_scale=0.0)
    f_inj = tile["f_c"] + 0.012345
    step_fd0 = cp.stage(0).bank.step[1]
    assert step_fd0 > 0.0

    for fd_off in offsets:
        fd_inj = tile["fd_c"] + fd_off
        inj = [{"f": f_inj, "fd": fd_inj, "fdd": tile["fdd_c"], "h0": 0.08, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]

        r0 = lowlevel.execute_tile(ll, cp0, cd, tid, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1, inject=inj)
        c0 = r0["candidates"]
        assert len(c0["stat"]) > 0, f"b1e12 stage 0 lost fd_off={fd_off:+.1e}"
        i0 = int(np.argmax(c0["stat"]))
        assert float(c0["stat"][i0]) > 450.0, f"low stage-0 stat at fd_off={fd_off:+.1e}"
        assert abs(float(c0["fd"][i0]) - fd_inj) <= 3.0 * step_fd0, (fd_off, c0["fd"][i0] - fd_inj)

        rf = lowlevel.execute_tile(ll, cp, cd, tid, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1, inject=inj)
        cf = rf["candidates"]
        assert len(cf["stat"]) > 0, f"b1e12 end-to-end lost fd_off={fd_off:+.1e}"
        iF = int(np.argmax(cf["stat"]))
        assert float(cf["stat"][iF]) > min_final_stat, f"low final stat at fd_off={fd_off:+.1e}"
        assert abs(float(cf["f"][iF]) - f_inj) < 2.0 / p["stages"][4]["T"]
        assert abs(float(cf["fd"][iF]) - fd_inj) < 1.0e-11


def test_b1e12_stage0_and_e2e_offcentre_fd_recovery(ll):
    """Stage-0 FDMT and full 5-stage b1e12 recover injections across negative and positive off-centre fd."""
    p_full = json.loads(B1E12.read_text())
    t74 = lowlevel.Plan(ll, planmod.canonical_bytes(p_full)).tile(74)
    p = _slice_tile_f(p_full, t74, t74["f_c"] - 0.1, 0.2)
    p["box"]["fd"] = {"rule": "range", "lo": float(t74["fd_c"] - 6.0e-8), "hi": float(t74["fd_c"] + 6.0e-8)}
    # Raise intermediate thresholds on the noiseless injection to keep only the peak neighborhood (~5 survivors)
    for k in range(4):
        p["stages"][k]["select"]["x"] = 400.0
    _run_b1e12_fd_sweep(ll, p, 0, (-5.0e-8, 5.0e-8), mult=1.0, min_final_stat=450.0)


@pytest.mark.slow
def test_b1e12_stage0_and_e2e_offcentre_fd_recovery_full_tile(ll):
    """Full 10 Hz tile 74, 7-offset sweep of b1e12 stage 0 and end-to-end recovery."""
    p = json.loads(B1E12.read_text())
    _run_b1e12_fd_sweep(ll, p, 74, (0.0, -1.0e-9, 1.0e-9, -1.0e-8, 1.0e-8, -5.0e-8, 5.0e-8))


def _run_mtf_b1e16_sweep(ll, points):
    p = json.loads(B1E16.read_text())
    p_mtf = json.loads(json.dumps(p))
    p_mtf["box"]["f"] = [500.0, 500.02]
    p_mtf["box"]["fd"] = {"rule": "range", "lo": -1.0e-9, "hi": 0.0}
    p_mtf["box"]["fdd"] = {"rule": "range", "lo": -1.3e-17, "hi": 1.3e-17}
    p_mtf["prep"]["tile"] = {"df_hz": 0.02, "dfd": 1.0e-9, "dfdd": 2.6e-17}
    p_mtf["stages"] = p_mtf["stages"][:3]
    p_mtf["stages"][0]["select"] = {"kind": "fixed", "dof": 2048, "x": 950.0, "cap": {"per_tile": 4096, "overflow": "declare"}}
    p_mtf["stages"][1]["select"] = {"kind": "fixed", "dof": 4152, "x": 1900.0, "cap": {"per_tile": 4096, "overflow": "declare"}}
    p_mtf["stages"][2]["select"] = {"kind": "empirical", "dof": 948, "x": 2000.0}

    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p_mtf))
    tm = cp.tile(0)
    st0 = cp.stage(0)
    s_fd0, s_fdd0 = st0.bank.step[1], st0.bank.step[2]
    assert s_fd0 > 0.0 and s_fdd0 > 0.0

    p0 = json.loads(json.dumps(p_mtf))
    p0["stages"] = [p0["stages"][0]]
    p0["stages"][0]["select"] = {"kind": "empirical", "dof": 2048, "x": 950.0}
    cp0 = lowlevel.Plan(ll, planmod.canonical_bytes(p0))

    cd = _make_data(ll, p_mtf, tm, mult=1.0, noise_scale=0.0)
    f_inj = tm["f_c"] + 0.002345

    for idx, (fd_off, fdd_mult) in enumerate(points):
        fd_inj = tm["fd_c"] + fd_off
        fdd_inj = tm["fdd_c"] + fdd_mult * s_fdd0
        inj = [{"f": f_inj, "fd": fd_inj, "fdd": fdd_inj, "h0": 0.02, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]

        if idx == 0 or len(points) > 3:
            r0 = lowlevel.execute_tile(ll, cp0, cd, 0, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1, inject=inj)
            c0 = r0["candidates"]
            assert len(c0["stat"]) > 0, f"MTF stage 0 lost fd_off={fd_off:+.1e}, fdd={fdd_mult:+.1f}*s"
            i0 = int(np.argmax(c0["stat"]))
            assert float(c0["stat"][i0]) > 1000.0
            assert abs(float(c0["f"][i0]) - f_inj) <= 2.0 * st0.bank.f_bin_hz
            assert abs(float(c0["fd"][i0]) - fd_inj) <= 3.0 * s_fd0
            assert abs(float(c0["fdd"][i0]) - fdd_inj) <= 1.0 * s_fdd0

        rf = lowlevel.execute_tile(ll, cp, cd, 0, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1, inject=inj)
        cf = rf["candidates"]
        assert len(cf["stat"]) > 0, f"MTF stages 0-2 lost fd_off={fd_off:+.1e}, fdd={fdd_mult:+.1f}*s"
        im = int(np.argmax(cf["stat"]))
        assert float(cf["stat"][im]) > 2500.0
        assert abs(float(cf["f"][im]) - f_inj) <= 2.0 * cp.stage(2).bank.step[0]
        assert abs(float(cf["fd"][im]) - fd_inj) <= 2.0 * cp.stage(2).bank.step[1]
        assert abs(float(cf["fdd"][im]) - fdd_inj) <= 2.0 * cp.stage(2).bank.step[2]


def test_mtf_b1e16_cs_fdmt_offcentre_fd_and_fdd_recovery(ll):
    """MTF CS-FDMT (b1e16 sc_a, L=9, N=512, Ms=2) recovers centre and extreme +-fd/+-fdd through stages 0-2."""
    _run_mtf_b1e16_sweep(ll, ((2.0e-10, -2.0), (-2.0e-10, 2.0)))


@pytest.mark.slow
def test_mtf_b1e16_cs_fdmt_offcentre_fd_and_fdd_recovery_full_grid(ll):
    """Full 6-point (fd, fdd) grid for MTF CS-FDMT stages 0-2."""
    _run_mtf_b1e16_sweep(ll, ((0.0, 0.0), (-3.0e-10, 0.0), (2.0e-10, -2.0), (-2.0e-10, -1.0), (2.0e-10, 1.0), (-2.0e-10, 2.0)))


def test_i10_stage0_offcentre_fd_recovery(ll):
    """I10 anchor (lf128, asymmetric ref_time_gps, dechirp=none) recovers off-centre fd across [-3.5e-8, 0]."""
    p_full = json.loads(I10.read_text())
    t0_full = lowlevel.Plan(ll, planmod.canonical_bytes(p_full)).tile(0)
    # Narrow 0.05 Hz band slice preserves exact asymmetric ref_time_gps, dechirp=none, T_seg, N, and fd bounds
    p = _slice_tile_f(p_full, t0_full, p_full["box"]["f"][0], 0.05)
    p0 = json.loads(json.dumps(p))
    p0["stages"] = [p0["stages"][0]]
    p0["stages"][0]["select"] = {"kind": "empirical", "x": 600.0}
    cp0 = lowlevel.Plan(ll, planmod.canonical_bytes(p0))
    tile = cp0.tile(0)
    cd = _make_data(ll, p, tile, mult=1.0, noise_scale=0.0)
    f_inj = tile["f_c"] + 0.005
    step_fd0 = cp0.stage(0).bank.step[1]
    assert step_fd0 > 0.0

    for fd_inj in (0.0, -3.5e-8):
        inj = [{"f": f_inj, "fd": fd_inj, "fdd": 0.0, "h0": 0.12, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]
        r0 = lowlevel.execute_tile(ll, cp0, cd, 0, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1, inject=inj)
        c0 = r0["candidates"]
        assert len(c0["stat"]) > 0, f"I10 stage 0 lost fd={fd_inj:+.2e}"
        i0 = int(np.argmax(c0["stat"]))
        assert float(c0["stat"][i0]) > 1200.0
        assert abs(float(c0["f"][i0]) - f_inj) <= 2.0 * cp0.stage(0).bank.f_bin_hz
        assert abs(float(c0["fd"][i0]) - fd_inj) <= 3.0 * step_fd0


@pytest.mark.gpu
def test_gpu_incoh_tree_pos_fd_and_cs_fdd_parity(ll):
    """GPU=1 parity: gpu_incoh_tree matches CPU on positive gen[1][1] > 0 (FDMT and CS-FDMT gen[2][2] > 0)."""
    if not ll.lib.vn_gpu_available():
        pytest.skip("built with GPU=0 or no CUDA device")
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(0)  # kernel-by-kernel flushes host inject_bandseries to GPU
    try:
        p = json.loads(B1E12.read_text())
        p0 = json.loads(json.dumps(p))
        p0["stages"] = [p0["stages"][0]]
        p0["stages"][0]["select"] = {"kind": "empirical", "x": 400.0}
        cp0 = lowlevel.Plan(ll, planmod.canonical_bytes(p0))
        tid = 74
        tile = cp0.tile(tid)
        cd = _make_data(ll, p, tile, mult=1.0, noise_scale=0.0)
        inj = [{"f": tile["f_c"] + 0.012345, "fd": tile["fd_c"] + 3.0e-8, "fdd": tile["fdd_c"],
                "h0": 0.08, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]
        r_cpu = lowlevel.execute_tile(ll, cp0, cd, tid, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1,
                                      backend="avx2", inject=inj)
        r_gpu = lowlevel.execute_tile(ll, cp0, cd, tid, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1,
                                      backend="gpu", inject=inj)
        c_cpu, c_gpu = r_cpu["candidates"], r_gpu["candidates"]
        assert len(c_cpu["stat"]) > 0 and len(c_cpu["stat"]) == len(c_gpu["stat"])
        np.testing.assert_allclose(c_gpu["stat"], c_cpu["stat"], rtol=1e-4, atol=1e-3)
        np.testing.assert_allclose(c_gpu["f"], c_cpu["f"], rtol=0.0, atol=1e-12)
        np.testing.assert_allclose(c_gpu["fd"], c_cpu["fd"], rtol=0.0, atol=1e-18)

        # Also test MTF CS-FDMT (gen[1][1] > 0 and gen[2][2] > 0, m_int = +2) CPU vs GPU
        pm = json.loads(B1E16.read_text())
        pm["box"]["f"] = [500.0, 500.02]
        pm["box"]["fd"] = {"rule": "range", "lo": -1.0e-9, "hi": 0.0}
        pm["box"]["fdd"] = {"rule": "range", "lo": -1.3e-17, "hi": 1.3e-17}
        pm["prep"]["tile"] = {"df_hz": 0.02, "dfd": 1.0e-9, "dfdd": 2.6e-17}
        pm["stages"] = [pm["stages"][0]]
        pm["stages"][0]["select"] = {"kind": "empirical", "dof": 2048, "x": 950.0}
        cpm = lowlevel.Plan(ll, planmod.canonical_bytes(pm))
        tm = cpm.tile(0)
        cdm = _make_data(ll, pm, tm, mult=1.0, noise_scale=0.0)
        s_fdd0 = cpm.stage(0).bank.step[2]
        inj_m = [{"f": tm["f_c"] + 0.002345, "fd": tm["fd_c"] - 2.0e-10, "fdd": tm["fdd_c"] + 2.0 * s_fdd0,
                  "h0": 0.02, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]
        rc_m = lowlevel.execute_tile(ll, cpm, cdm, 0, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1,
                                     backend="avx2", inject=inj_m)
        rg_m = lowlevel.execute_tile(ll, cpm, cdm, 0, flags=ll.consts["VN_EXEC_UNCERTIFIED"], nthreads=1,
                                     backend="gpu", inject=inj_m)
        assert len(rc_m["candidates"]["stat"]) > 0
        assert len(rc_m["candidates"]["stat"]) == len(rg_m["candidates"]["stat"])
        np.testing.assert_allclose(rg_m["candidates"]["stat"], rc_m["candidates"]["stat"], rtol=1e-4, atol=2e-2)
        np.testing.assert_allclose(rg_m["candidates"]["fdd"], rc_m["candidates"]["fdd"], rtol=0.0, atol=1e-24)
    finally:
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
