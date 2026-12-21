# SPDX-License-Identifier: GPL-3.0-or-later
"""Fast tests for plan_search, Design, Certificate, SearchResult, Candidates, and checkpoint/resume."""
from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

import vernier
from vernier._design import _parse_budget


@pytest.mark.smoke
def test_budget_parser():
    assert _parse_budget("10 core-hours", "cpu") == (36000.0, "core_s", "cpu")
    assert _parse_budget("30 min", "cpu") == (1800.0, "core_s", "cpu")
    assert _parse_budget("1.5 gpu-hours", "auto") == (5400.0, "core_s", "gpu")
    assert _parse_budget("1e13 ops", "cpu") == (1e13, "b_incl", "cpu")
    assert _parse_budget("2e12 b_excl", "cpu") == (2e12, "b_excl", "cpu")
    assert _parse_budget(120, "cpu") == (120.0, "core_s", "cpu")

    with pytest.raises(ValueError, match="conflicts"):
        _parse_budget("1 gpu-hour", "cpu")
    with pytest.raises(ValueError, match="conflicts"):
        _parse_budget("1 core-hour", "gpu")
    with pytest.raises(ValueError, match="unknown budget unit"):
        _parse_budget("5 parsecs", "cpu")
    with pytest.raises(ValueError, match="positive"):
        _parse_budget(-10.0, "cpu")


@pytest.mark.smoke
def test_plan_certify_save_load_and_run_resume(tmp_path: Path):
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=11)
    target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0, name="TestCasA")

    design = vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)
    assert design.certified
    assert design.depth is not None and design.depth > 0.0
    assert design.n_stages >= 1
    assert design.n_tiles >= 1
    assert design.certificate is not None
    assert design.certificate.false_alarm_bound <= design.alpha
    assert design.certificate.p_det_lower >= design.p_det
    assert design.certificate.verify(design) == []
    assert "Certificate" in design.certificate.summary()
    assert "Design" in design.summary()

    # Design & Certificate save/load round trip (directory and JSON bundle)
    design.save(tmp_path / "design_dir")
    reloaded = vernier.Design.load(tmp_path / "design_dir")
    assert reloaded.plan_sha256 == design.plan_sha256
    assert reloaded.certified
    assert reloaded.depth == design.depth

    design.save(tmp_path / "design.json")
    reloaded_json = vernier.Design.load(tmp_path / "design.json")
    assert reloaded_json.plan_sha256 == design.plan_sha256
    assert reloaded_json.certificate is not None
    assert reloaded_json.certificate.plan_sha256 == design.plan_sha256

    cert_file = design.certificate.save(tmp_path / "cert.json")
    cert_loaded = vernier.Certificate.load(cert_file)
    assert cert_loaded.depth == design.certificate.depth

    # Certified run + tile checkpoint/resume
    ckpt = tmp_path / "run_ckpt"
    res1 = design.run(data, threads=2, checkpoint=ckpt)
    assert res1.certified
    assert res1.n_tiles == design.n_tiles
    assert res1.n_resumed == 0
    assert "certified" in res1.summary()

    res2 = design.run(data, threads=2, checkpoint=ckpt)
    assert res2.certified
    assert res2.n_resumed == res2.n_tiles

    # resume=False clears checkpoints and recomputes
    res3 = design.run(data, threads=2, checkpoint=ckpt, resume=False)
    assert res3.certified
    assert res3.n_resumed == 0

    # Save / load SearchResult round trip
    res_dir = res1.save(tmp_path / "saved_res")
    loaded_res = vernier.SearchResult.load(res_dir)
    assert loaded_res.status == res1.status
    assert len(loaded_res.candidates) == len(res1.candidates)
    assert loaded_res.plan_sha256 == res1.plan_sha256


def test_banded_checkpoint_resume_and_wander(tmp_path: Path):
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=19)
    target = vernier.Target(ra=6.12, dec=1.02, f=(200.0, 200.5), age_yr=330.0)
    design = vernier.plan_search(target, data, budget="1 s", shapes=["fdmt_subcoh_zoom"], time_limit_s=10.0)

    b_ckpt = tmp_path / "banded"
    r1 = design.run(data, threads=2, checkpoint=b_ckpt, band_width=0.25)
    assert len(r1.band_reports) == 2
    assert all(not b["resumed_band"] for b in r1.band_reports)

    r2 = design.run(data, threads=2, checkpoint=b_ckpt, band_width=0.25)
    assert len(r2.band_reports) == 2
    assert all(b["resumed_band"] for b in r2.band_reports)
    assert r2.n_resumed == r2.n_tiles

    # Spin-wandering target selects delta_tracked (MAXPLUS_TRACK)
    w_target = vernier.Target(ra=6.12, dec=1.02, f=(200.0, 200.5), age_yr=330.0, wander=1)
    w_design = vernier.plan_search(w_target, data, budget="10 s", time_limit_s=8.0)
    assert w_design.shape == "delta_tracked"
    assert w_design.certified
    assert w_design.stages[0]["combine"] == "MAXPLUS_TRACK"


def test_candidates_table_operations_and_io(tmp_path: Path):
    raw = {
        "tile": np.array([0, 0, 1], dtype=np.int64),
        "f": np.array([200.1, 200.25, 200.4], dtype=np.float64),
        "fd": np.array([-1e-10, -5e-11, 0.0], dtype=np.float64),
        "fdd": np.zeros(3, dtype=np.float64),
        "stat": np.array([15.0, 42.5, 22.0], dtype=np.float32),
        "chain": np.array([[10.0, 15.0], [30.0, 42.5], [18.0, 22.0]], dtype=np.float32),
    }
    c = vernier.Candidates(raw)
    assert len(c) == 3
    assert c.top(2)[0]["f"] == pytest.approx(200.25)
    assert c.top(2)[1]["f"] == pytest.approx(200.4)
    assert len(c.filter(f=(200.2, 200.5), min_stat=20.0)) == 2
    assert len(c.near(200.2502, df=1e-3)) == 1

    sa = c.to_structured_array()
    assert sa.shape == (3,)
    assert sa["stat"][1] == pytest.approx(42.5)

    p_npz = c.save(tmp_path / "cands.npz")
    c_npz = vernier.Candidates.load(p_npz)
    assert np.array_equal(c_npz.f, c.f)
    assert np.array_equal(c_npz.chain, c.chain)

    p_csv = c.save(tmp_path / "cands.csv")
    c_csv = vernier.Candidates.load(p_csv)
    assert np.allclose(c_csv.f, c.f)
    assert np.allclose(c_csv.stat, c.stat)


def test_gpu_plan_and_missing_gpu_error():
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=1)
    target = vernier.Target(ra=6.12, dec=1.02, f=(200.0, 200.5), age_yr=330.0)
    g_design = vernier.plan_search(target, data, budget="0.1 gpu-s", device="gpu", time_limit_s=8.0)
    assert g_design.device == "gpu"
    assert g_design.certified
    if not vernier._design._gpu_available():
        with pytest.raises(RuntimeError, match="no CUDA GPU available"):
            g_design.run(data, device="gpu")


@pytest.mark.gpu
def test_gpu_end_to_end_run(gpu_available):
    if not gpu_available:
        pytest.skip("libvernier built without CUDA")
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
    target = vernier.Target(ra=6.12, dec=1.02, f=(200.0, 200.5), age_yr=330.0)
    design = vernier.plan_search(target, data, budget="1 s", shapes=["fdmt_subcoh_zoom"], time_limit_s=10.0)
    res_gpu = design.run(data, device="gpu", threads=2)
    assert res_gpu.certified
