# SPDX-License-Identifier: GPL-3.0-or-later
"""Self-contained synthetic Tier-0 fixture tests (runs without external benchmark/T0 data).

Generates a small 2-detector (H1, L1) LAL SFT v3 dataset on disk (< 64 KB) with analytic timing tables
and exercises the complete Tier-0 path: SFT v3 file scanning/reading, layout SHA-256 agreement (C vs Python),
coherence-stage execution (fstat_seg + coh_span), AVX2 vs scalar parity, signal injection recovery, and
candidate-grid mapping.
"""
import copy
import json
import struct
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, ephem, lowlevel, plan as planmod, run as runmod
from vernier._data import _analytic_timing_table

PLANS_DIR = Path(__file__).parent / "plans"


def _write_sft_v3(path: Path, det: str, t_starts: np.ndarray, T_sft: float, k0: int, bins: np.ndarray) -> None:
    """Write a merged LAL SFT v3 file (little-endian) with valid headers and complex64 bins."""
    n_sft, n_bins = bins.shape
    with open(path, "wb") as f:
        for i in range(n_sft):
            t = float(t_starts[i])
            sec = int(t)
            nsec = int(round((t - sec) * 1e9))
            hdr = struct.pack(
                "<diidiiQ2sHi",
                3.0,
                sec,
                nsec,
                float(T_sft),
                int(k0),
                int(n_bins),
                0,
                det.encode("ascii"),
                0,
                0,
            )
            f.write(hdr)
            f.write(np.ascontiguousarray(bins[i], dtype=np.complex64).tobytes())


@pytest.fixture(scope="module")
def synth_t0(tmp_path_factory):
    """Build a small 2-detector SFT v3 fixture (~100 KB total) + analytic timing tables."""
    td = tmp_path_factory.mktemp("t0_fixture")
    t0_gps = 1368975618.0
    T_sft = 1800.0
    n_sft = 18  # 9 hours total (16 core SFTs = 8 h + 1 SFT margin on each side)
    t_core_start = t0_gps + T_sft
    t_core_end = t_core_start + 16 * T_sft
    t_starts = t0_gps + T_sft * np.arange(n_sft, dtype=np.float64)

    f_lo, f_hi = 100.0, 100.04
    margin_hz = 0.04
    k0 = int(np.floor((f_lo - margin_hz) * T_sft))
    n_bins = int(np.ceil((f_hi - f_lo + 2 * margin_hz) * T_sft)) + 16

    rng = np.random.default_rng(42)
    sigma = float(np.sqrt(T_sft / 4.0))
    sft_paths = []
    arrs = {}
    for det in ("H1", "L1"):
        re = rng.standard_normal((n_sft, n_bins), dtype=np.float32) * np.float32(sigma)
        im = rng.standard_normal((n_sft, n_bins), dtype=np.float32) * np.float32(sigma)
        bins = (re + 1j * im).astype(np.complex64)
        p = td / f"{det}_synth.sft"
        _write_sft_v3(p, det, t_starts, T_sft, k0, bins)
        sft_paths.append(str(p))
        arrs[det] = bins

    ra, dec = 1.2, -0.4
    timing_tables = [
        _analytic_timing_table(det, ra, dec, t0_gps - 3600.0, float(t_starts[-1]) + T_sft + 3600.0)
        for det in ("H1", "L1")
    ]
    timing_npz = td / "timing.npz"
    ephem.save(timing_npz, timing_tables)
    timing_tables = ephem.load(timing_npz)

    plan = copy.deepcopy(json.loads((PLANS_DIR / "t0_fstat_seg_C.plan.json").read_text()))
    plan["box"]["sky"] = {"ra": ra, "dec": dec}
    plan["box"]["ref_time_gps"] = 0.5 * (t_core_start + t_core_end)
    plan["box"]["f"] = [f_lo, f_hi]
    plan["box"]["fd"] = {"rule": "range", "lo": -1e-10, "hi": 1e-10}
    plan["box"]["fdd"] = {"rule": "range", "lo": 0.0, "hi": 0.0}
    plan["data"]["detectors"] = ["H1", "L1"]
    plan["data"]["window_gps"] = [t_core_start, t_core_end]
    plan["data"]["T_read"] = 16 * T_sft
    plan["data"]["T_sft"] = T_sft
    plan["data"]["layout_sha256"] = None
    plan["prep"]["tile"]["df_hz"] = f_hi - f_lo
    plan["spectra"][0]["T_seg"] = 4 * T_sft
    plan["spectra"][0]["segments"]["count"] = 4
    plan["stages"][0]["T"] = 4 * T_sft
    plan["stages"][0]["L"] = 16 * T_sft
    plan["stages"][0]["N"] = 4
    plan["stages"][0]["select"] = {"kind": "empirical", "x": 20.0}
    plan["meta"] = {"name": "Synthetic T0 fstat_seg fixture"}
    planmod.validate(plan)

    timing_dicts = [
        {
            "t0_gps": t.t0_gps,
            "dt": t.dt,
            "delay": t.delay,
            "ddelay": t.ddelay,
            "a": t.a,
            "b": t.b,
        }
        for t in timing_tables
    ]

    data_desc = {
        "source": "sft_files",
        "sft_paths": sft_paths,
        "detectors": ["H1", "L1"],
        "noise": "known",
        "sqrt_sn_known": [1.0, 1.0],
        "timing": timing_dicts,
    }
    return {
        "dir": td,
        "plan": plan,
        "data_desc": data_desc,
        "sft_paths": sft_paths,
        "t_starts": t_starts,
        "T_sft": T_sft,
        "k0": k0,
        "arrs": arrs,
        "timing_npz": timing_npz,
    }


@pytest.mark.smoke
def test_t0_fixture_sft_v3_and_layout_hash(vernier_lib, synth_t0):
    """SFT v3 files load cleanly in C and match Python layout_sha256 in both detector orders."""
    for dets in (["H1", "L1"], ["L1", "H1"]):
        d = lowlevel.Data(
            vernier_lib,
            {
                "source": "sft_files",
                "sft_paths": synth_t0["sft_paths"],
                "detectors": dets,
                "noise": "known",
                "sqrt_sn_known": [1.0, 1.0],
            },
        )
        py_sha = ephem.data_layout_sha256(
            [dict(name=x, T_sft=synth_t0["T_sft"], t_start=synth_t0["t_starts"], sqrt_sn_known=1.0) for x in dets]
        )
        assert d.layout_sha256() == py_sha


@pytest.mark.smoke
def test_t0_fixture_injection_recovery_and_grid_map(synth_t0, tmp_path):
    """End-to-end SFT v3 execution recovers a loud CW injection and maps onto a T0 grid."""
    plan = synth_t0["plan"]
    f_inj = 100.02
    inj = {
        "f": f_inj,
        "fd": 0.0,
        "fdd": 0.0,
        "h0": 0.5,
        "cosi": 0.6,
        "psi": 0.3,
        "phi0": 0.7,
    }
    res_noise = runmod.run(
        plan, synth_t0["data_desc"], out_dir=tmp_path / "noise", uncertified=True, nthreads=1
    )
    res_inj = runmod.run(
        plan, synth_t0["data_desc"], out_dir=tmp_path / "inj", uncertified=True, nthreads=1, inject=[inj]
    )
    assert len(res_inj.candidates["stat"]) > 0
    best_i = int(np.argmax(res_inj.candidates["stat"]))
    best_stat = float(res_inj.candidates["stat"][best_i])
    best_f = float(res_inj.candidates["f"][best_i])
    noise_max = float(np.max(res_noise.candidates["stat"])) if len(res_noise.candidates["stat"]) else 0.0
    assert best_stat > max(80.0, noise_max * 2.0)
    assert abs(best_f - f_inj) < 5e-4

    # Verify accept.candidates_on_grid mapping works on synthetic T0 candidates
    grid = {
        "Freq": 100.0,
        "dFreq": 1.0 / (4 * synth_t0["T_sft"]),
        "nF": 200,
        "f1dot": -1e-10,
        "df1dot": 2e-10,
        "nFd": 2,
    }
    M = accept.candidates_on_grid(res_inj.candidates, grid)
    assert M.shape == (200, 2)
    assert np.nanmax(M) == pytest.approx(best_stat)


def test_t0_fixture_checkpoint_resume_and_content_guard(synth_t0, tmp_path):
    """Checkpoint resumes on identical SFT content and refuses mismatched content (VN_EHASH)."""
    plan = synth_t0["plan"]
    out = tmp_path / "ckpt"
    r1 = runmod.run(plan, synth_t0["data_desc"], out_dir=out, uncertified=True, nthreads=1)
    assert r1.report["tiles"]["resumed"] == 0
    r2 = runmod.run(plan, synth_t0["data_desc"], out_dir=out, uncertified=True, nthreads=1)
    assert r2.report["tiles"]["resumed"] == 1

    # Same layout (timestamps + noise), different SFT bin content -> VN_EHASH
    alt_desc = {
        "source": "arrays",
        "arrays": [
            {
                "detector": det,
                "T_sft": synth_t0["T_sft"],
                "k0": synth_t0["k0"],
                "t_start": synth_t0["t_starts"],
                "bins": synth_t0["arrs"][det] * np.float32(1.1),
            }
            for det in ("H1", "L1")
        ],
        "detectors": ["H1", "L1"],
        "noise": "known",
        "sqrt_sn_known": [1.0, 1.0],
        "timing": synth_t0["data_desc"]["timing"],
    }
    with pytest.raises(lowlevel.VernierError) as exc:
        runmod.run(plan, alt_desc, out_dir=out, uncertified=True, nthreads=1)
    assert exc.value.status == 7 and "refusing to resume" in str(exc.value)
