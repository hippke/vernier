# SPDX-License-Identifier: GPL-3.0-or-later
"""PLAN-3 regression tests: stage-4 lazy zoom recovery (baseband bins, per-template fd/fdd, read_factor > 1)."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import plan as planmod
from vernier.bench_probes import _timing
from vernier.lowlevel import Data, Plan, execute_tile

ROOT = Path(__file__).resolve().parents[2]
B1E12 = ROOT / "tests/data/plans/b1e12.plan.json"
TILE_ID = 74


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


def _slice_b1e12(ll, df_hz=0.2, fd_half=1.5e-8):
    p_full = json.loads(B1E12.read_text())
    t74 = Plan(ll, planmod.canonical_bytes(p_full)).tile(TILE_ID)
    p = json.loads(json.dumps(p_full))
    p["box"]["f"] = [float(t74["f_c"] - 0.5 * df_hz), float(t74["f_c"] + 0.5 * df_hz)]
    if fd_half is not None:
        p["box"]["fd"] = {"rule": "range", "lo": float(t74["fd_c"] - fd_half), "hi": float(t74["fd_c"] + fd_half)}
    else:
        p["box"]["fd"] = {"rule": "range", "lo": float(t74["fd"][0]), "hi": float(t74["fd"][1])}
    p["box"]["fdd"] = {"rule": "range", "lo": float(t74["fdd"][0]), "hi": float(t74["fdd"][1])}
    p["prep"]["tile"]["df_hz"] = float(df_hz)
    return Plan(ll, planmod.canonical_bytes(p)), p


@pytest.fixture(scope="module")
def b1e12_slice(ll):
    return _slice_b1e12(ll, df_hz=0.2, fd_half=1.5e-8)


@pytest.fixture(scope="module")
def b1e12_plan(ll):
    raw = B1E12.read_bytes()
    return Plan(ll, raw), json.loads(raw)


def _make_b1e12_data(ll, plan, plan_d, mult, noise_scale, seed=12345, tile_id=TILE_ID):
    T_read = plan_d["data"]["T_read"]
    T_sft = plan_d["data"]["T_sft"]
    ref_t = plan_d["box"]["ref_time_gps"]
    dets = plan_d["data"]["detectors"]
    g0 = plan.tile(tile_id, None)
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


@pytest.fixture(scope="module")
def b1e12_slice_clean_data(ll, b1e12_slice):
    plan, plan_d = b1e12_slice
    return (
        _make_b1e12_data(ll, plan, plan_d, mult=1.0, noise_scale=0.0, tile_id=0),
        _make_b1e12_data(ll, plan, plan_d, mult=3.0, noise_scale=0.0, tile_id=0),
    )


def test_b1e12_stage4_centre_and_offcentre_fd_with_read_factor(ll, b1e12_slice, b1e12_slice_clean_data):
    """b1e12 stage 4 recovers both tile-centre and off-centre fd injections, and gains ~3x 2F from read_factor=3."""
    plan, plan_d = b1e12_slice
    data_1x, data_3x = b1e12_slice_clean_data
    geom = plan.tile(0, data_1x)
    T4 = plan_d["stages"][4]["T"]  # 1088256 s
    df_tol = 2.0 / T4
    dfd_tol = 1.0e-11  # ~3 stage-4 fd steps (3.27e-12 Hz/s)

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
        r1 = execute_tile(ll, plan, data_1x, 0, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1, inject=inj)
        r3 = execute_tile(ll, plan, data_3x, 0, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1, inject=inj)

        assert r1["conformance"]["survivors"][4] > 0, f"1x dropped signal at fd_off={fd_off}"
        assert r3["conformance"]["survivors"][4] > 0, f"3x dropped signal at fd_off={fd_off}"

        c1, c3 = r1["candidates"], r3["candidates"]
        i1, i3 = int(np.argmax(c1["stat"])), int(np.argmax(c3["stat"]))
        s1, s3 = float(c1["stat"][i1]), float(c3["stat"][i3])

        assert s1 > 200.0
        assert 2.5 < (s3 / s1) < 3.5, f"expected ~3x coherent gain from read_factor=3, got {s3}/{s1}"
        assert abs(float(c1["f"][i1]) - inj[0]["f"]) < df_tol
        assert abs(float(c3["f"][i3]) - inj[0]["f"]) < df_tol
        assert abs(float(c1["fd"][i1]) - inj[0]["fd"]) < dfd_tol
        assert abs(float(c3["fd"][i3]) - inj[0]["fd"]) < dfd_tol

        # Base pass stays sliced to T_read (1x), while stage 4 lazily re-preps the 3x span.
        p1_0 = r1["counters"]["prep"]["units"].get("pass_sample", 0)
        p1_4 = r1["counters"]["stages"][4]["units"].get("pass_sample", 0)
        p3_0 = r3["counters"]["prep"]["units"].get("pass_sample", 0)
        p3_4 = r3["counters"]["stages"][4]["units"].get("pass_sample", 0)
        assert p1_4 == 0
        assert 0.95 < (p3_0 / p1_0) < 1.05
        assert 2.8 < (p3_4 / p3_0) < 3.2


def _run_unit_noise_offcentre(ll, plan_d_orig, tile_id):
    plan_d = json.loads(json.dumps(plan_d_orig))
    plan_d["stages"][0]["select"]["cap"]["per_tile"] = 1_000_000
    plan = Plan(ll, planmod.canonical_bytes(plan_d))
    data = _make_b1e12_data(ll, plan, plan_d, mult=1.0, noise_scale=1.0, seed=12345, tile_id=tile_id)
    geom = plan.tile(tile_id, data)
    inj = [{
        "f": geom["f_c"] + 0.00123,
        "fd": geom["fd_c"] + 1.0e-10,
        "fdd": geom["fdd_c"],
        "h0": 0.10,
        "cosi": 0.5,
        "psi": 0.3,
        "phi0": 0.7,
    }]
    res = execute_tile(ll, plan, data, tile_id, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1, inject=inj)
    assert res["conformance"]["survivors"][4] > 0
    c = res["candidates"]
    i = int(np.argmax(c["stat"]))
    assert float(c["stat"][i]) > 250.0
    assert abs(float(c["f"][i]) - inj[0]["f"]) < 2.0 / plan_d["stages"][4]["T"]
    assert abs(float(c["fd"][i]) - inj[0]["fd"]) < 1.0e-11


def test_b1e12_stage4_unit_noise_offcentre_fd(ll, b1e12_slice):
    """Exact PLAN-3 failure case: unit-variance Gaussian noise + off-centre fd injection on b1e12 (0.5 Hz slice)."""
    _, plan_d_orig = b1e12_slice
    _run_unit_noise_offcentre(ll, plan_d_orig, tile_id=0)


@pytest.mark.slow
def test_b1e12_stage4_unit_noise_offcentre_fd_full_tile(ll, b1e12_plan):
    """Full 10 Hz tile 74 unit-variance Gaussian noise + off-centre fd injection (~447k stage-0 survivors)."""
    _, plan_d_orig = b1e12_plan
    _run_unit_noise_offcentre(ll, plan_d_orig, tile_id=TILE_ID)


def test_b1e12_read_factor_zero_survivors_skips_reprep(ll, b1e12_slice, b1e12_slice_clean_data):
    """When stage 3 produces 0 survivors on 3x data, stage 4 must not re-prep the extended span."""
    plan, _ = b1e12_slice
    _, data_3x = b1e12_slice_clean_data
    res = execute_tile(ll, plan, data_3x, 0, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1)
    assert res["conformance"]["survivors"][3] == 0
    assert res["conformance"]["survivors"][4] == 0
    assert res["counters"]["stages"][4]["units"].get("pass_sample", 0) == 0
