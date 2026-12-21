# SPDX-License-Identifier: GPL-3.0-or-later
"""W2 band-series pass cache and source-frame SSB CW injection tests."""
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, lowlevel, run as runmod

T0 = accept.T0_DIR
PLANS = Path(__file__).resolve().parents[1] / "t0" / "plans"
need_t0 = pytest.mark.skipif(not (T0 / "inj.json").exists(), reason=f"benchmark/T0 not found at {T0}")


def _load_plan(name, **prep_overrides):
    p = json.loads((PLANS / name).read_text())
    p["prep"].update(prep_overrides)
    return p


@pytest.mark.external_data
@need_t0
def test_w2_pass_cache_mru_disk_and_corruption(tmp_path):
    plan = _load_plan("t0_fstat_seg_C.plan.json")
    d0 = accept.t0_data_desc(0, "noise")
    d1 = accept.t0_data_desc(1, "noise")
    cache_dir = tmp_path / "prep_cache"
    ll = lowlevel.load()
    ll.lib.vn_x_prep_cache_clear()

    # 1. Cold run: populates disk and MRU cache
    r1 = runmod.run(plan, d0, out_dir=tmp_path / "r1", uncertified=True, prep_cache_dir=cache_dir)
    assert r1.report["cost"]["pass_reused"] is False
    assert r1.report["cost"]["per_stage"][0]["units"].get("resample_out", 0) > 0
    vnbs_files = list(cache_dir.glob("*.vnbs"))
    assert len(vnbs_files) == 1

    # 2. MRU RAM hit: skips prep and is bit-identical
    r2 = runmod.run(plan, d0, out_dir=tmp_path / "r2", uncertified=True, prep_cache_dir=cache_dir)
    assert r2.report["cost"]["pass_reused"] is True
    assert r2.report["cost"]["per_stage"][0]["units"].get("resample_out", 0) == 0

    # 3. Disk cache hit (after clearing MRU): skips prep and is bit-identical
    ll.lib.vn_x_prep_cache_clear()
    r3 = runmod.run(plan, d0, out_dir=tmp_path / "r3", uncertified=True, prep_cache_dir=cache_dir)
    assert r3.report["cost"]["pass_reused"] is True
    assert r3.report["cost"]["per_stage"][0]["units"].get("resample_out", 0) == 0

    c1 = dict(np.load(tmp_path / "r1" / "candidates.npz"))
    c2 = dict(np.load(tmp_path / "r2" / "candidates.npz"))
    c3 = dict(np.load(tmp_path / "r3" / "candidates.npz"))
    for k in c1:
        assert np.array_equal(c1[k], c2[k])
        assert np.array_equal(c1[k], c3[k])

    # 4. Different noise realisation (seed 1) must miss cache and create a distinct entry
    r_s1 = runmod.run(plan, d1, out_dir=tmp_path / "rs1", uncertified=True, prep_cache_dir=cache_dir)
    assert r_s1.report["cost"]["pass_reused"] is False
    assert len(list(cache_dir.glob("*.vnbs"))) == 2

    # 5. Different prep spec (merge_detectors=True) must miss cache
    plan_m = _load_plan("t0_fstat_seg_C.plan.json", merge_detectors=True)
    r_m = runmod.run(plan_m, d0, out_dir=tmp_path / "rm", uncertified=True, prep_cache_dir=cache_dir)
    assert r_m.report["cost"]["pass_reused"] is False
    assert len(list(cache_dir.glob("*.vnbs"))) == 3

    # 6. Corrupt disk file + cleared MRU recomputes cleanly and heals the cache file
    ll.lib.vn_x_prep_cache_clear()
    vnbs_files[0].write_bytes(b"corrupt")
    r_heal = runmod.run(plan, d0, out_dir=tmp_path / "rheal", uncertified=True, prep_cache_dir=cache_dir)
    assert r_heal.report["cost"]["pass_reused"] is False
    c_heal = dict(np.load(tmp_path / "rheal" / "candidates.npz"))
    for k in c1:
        assert np.array_equal(c1[k], c_heal[k])
    ll.lib.vn_x_prep_cache_clear()
    r_after_heal = runmod.run(plan, d0, out_dir=tmp_path / "rafter", uncertified=True, prep_cache_dir=cache_dir)
    assert r_after_heal.report["cost"]["pass_reused"] is True


@pytest.mark.external_data
@need_t0
@pytest.mark.parametrize("kernel,sky,inj_name,merged", [
    ("fstat_seg", "C", "loudC", False),
    ("fstat_seg", "C", "loudC", True),
    ("fstat_seg", "V", "loudV", False),
    ("segcomb", "C", "loudC", False),
    ("segcomb", "C", "loudC", True),
])
def test_w2_injection_matches_t0_real_and_lal(tmp_path, kernel, sky, inj_name, merged):
    G = json.loads((T0 / "grid.json").read_text())
    inj = json.loads((T0 / "inj.json").read_text())["injections"][inj_name]
    lal_ref = accept._as_dict(T0 / "ref" / f"twoF_{sky}.npz")[f"{inj_name}_s0"]

    plan = _load_plan(f"t0_{kernel}_{sky}.plan.json", merge_detectors=merged)
    d_noise = accept.t0_data_desc(0, "noise")
    d_real = accept.t0_data_desc(0, inj_name)
    cache_dir = tmp_path / "cache"
    ll = lowlevel.load()
    ll.lib.vn_x_prep_cache_clear()

    # Populate noise cache, run real injected SFTs, then run W2 from MRU & disk cache
    r_n = runmod.run(plan, d_noise, out_dir=tmp_path / "n", uncertified=True, prep_cache_dir=cache_dir)
    assert r_n.report["cost"]["pass_reused"] is False
    runmod.run(plan, d_real, out_dir=tmp_path / "real", uncertified=True)
    r_mru = runmod.run(plan, d_noise, out_dir=tmp_path / "w2m", uncertified=True,
                       prep_cache_dir=cache_dir, inject=[inj])
    assert r_mru.report["cost"]["pass_reused"] is True
    ll.lib.vn_x_prep_cache_clear()
    r_disk = runmod.run(plan, d_noise, out_dir=tmp_path / "w2d", uncertified=True,
                        prep_cache_dir=cache_dir, inject=[inj])
    assert r_disk.report["cost"]["pass_reused"] is True

    # Ensure cache was NOT polluted by the injection
    r_n2 = runmod.run(plan, d_noise, out_dir=tmp_path / "n2", uncertified=True, prep_cache_dir=cache_dir)
    assert r_n2.report["cost"]["pass_reused"] is True
    c_n = dict(np.load(tmp_path / "n" / "candidates.npz"))
    c_n2 = dict(np.load(tmp_path / "n2" / "candidates.npz"))
    for k in c_n:
        assert np.array_equal(c_n[k], c_n2[k])

    c_mru = dict(np.load(tmp_path / "w2m" / "candidates.npz"))
    c_disk = dict(np.load(tmp_path / "w2d" / "candidates.npz"))
    for k in c_mru:
        assert np.array_equal(c_mru[k], c_disk[k])

    M_real = accept.candidates_on_grid(dict(np.load(tmp_path / "real" / "candidates.npz")), G)
    M_w2 = accept.candidates_on_grid(c_mru, G)
    ij_real = np.unravel_index(np.nanargmax(M_real), M_real.shape)
    ij_w2 = np.unravel_index(np.nanargmax(M_w2), M_w2.shape)
    ij_lal = np.unravel_index(np.nanargmax(lal_ref), lal_ref.shape)
    assert ij_w2 == ij_real == ij_lal
    assert abs(M_w2[ij_w2] - M_real[ij_real]) / M_real[ij_real] < 0.02
    assert abs(M_w2[ij_w2] - lal_ref[ij_lal]) / lal_ref[ij_lal] < 0.02
    assert np.corrcoef(M_real.ravel(), M_w2.ravel())[0, 1] > 0.999


@pytest.mark.external_data
@need_t0
def test_w2_injection_ref_time_shift_and_checkpoint_isolation(tmp_path):
    G = json.loads((T0 / "grid.json").read_text())
    inj = dict(json.loads((T0 / "inj.json").read_text())["injections"]["loudC"])
    plan = _load_plan("t0_fstat_seg_C.plan.json")
    d_noise = accept.t0_data_desc(0, "noise")
    cache_dir = tmp_path / "cache"

    # Shift injection epoch by -1000 s and verify identical recovered peak
    dt = -1000.0
    inj_shifted = dict(inj)
    inj_shifted["refTime"] = inj["refTime"] + dt
    inj_shifted["Freq"] = inj["Freq"] + inj["f1dot"] * dt
    cyc = inj["Freq"] * dt + 0.5 * inj["f1dot"] * dt * dt
    inj_shifted["phi0"] = float(inj["phi0"] + 2.0 * np.pi * (cyc - np.floor(cyc)))

    runmod.run(plan, d_noise, out_dir=tmp_path / "ref", uncertified=True,
               prep_cache_dir=cache_dir, inject=[inj])
    runmod.run(plan, d_noise, out_dir=tmp_path / "sh", uncertified=True,
               prep_cache_dir=cache_dir, inject=[inj_shifted])
    M_ref = accept.candidates_on_grid(dict(np.load(tmp_path / "ref" / "candidates.npz")), G)
    M_sh = accept.candidates_on_grid(dict(np.load(tmp_path / "sh" / "candidates.npz")), G)
    assert np.nanmax(np.abs(M_ref - M_sh)) < 1e-3

    # Checkpoint isolation: running noise then injection in the SAME out_dir must fail with VN_EHASH
    # (different content hash) rather than silently reusing the noise tile checkpoint!
    shared_out = tmp_path / "shared"
    runmod.run(plan, d_noise, out_dir=shared_out, uncertified=True, prep_cache_dir=cache_dir)
    with pytest.raises(lowlevel.VernierError):
        runmod.run(plan, d_noise, out_dir=shared_out, uncertified=True,
                   prep_cache_dir=cache_dir, inject=[inj])
