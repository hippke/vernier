# SPDX-License-Identifier: GPL-3.0-or-later
"""Fast tests for vernier.Data, vernier.load_sfts, vernier.LineMask, and vernier.Target."""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
import pytest

import vernier
from vernier import ephem, lowlevel


@pytest.mark.smoke
def test_target_constructors_and_validation():
    t = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(190.0, 210.0), age_yr=330.0, name="Cas A")
    assert math.isclose(t.ra, (23 + 23 / 60 + 27.9 / 3600) * math.pi / 12, rel_tol=1e-9)
    assert math.isclose(t.dec, (58 + 48 / 60 + 42 / 3600) * math.pi / 180, rel_tol=1e-9)
    assert t.bandwidth == 20.0
    assert t.fd_range[0] < 0.0 and t.fd_range[1] == 0.0
    assert t.fdd_range[1] > 0.0
    assert "Cas A" in t.summary()

    t_deg = vernier.Target.from_degrees(180.0, -45.0, (100.0, 105.0), fd=(-1e-9, 0.0), braking_index=(2.0, 7.0))
    assert math.isclose(t_deg.ra, math.pi, rel_tol=1e-12)
    assert math.isclose(t_deg.dec, -math.pi / 4, rel_tol=1e-12)
    box = t_deg.to_box(ref_time=1370000000.0)
    assert box["fd"]["rule"] == "range"
    assert box["fdd"] == {"rule": "braking", "n_lo": 2.0, "n_hi": 7.0}

    t_rt = vernier.Target.from_box(box, wander=1, name="RT")
    assert math.isclose(t_rt.ra, t_deg.ra)
    assert t_rt.wander_delta == 1
    assert t_rt.with_band(101.0, 102.0).f == (101.0, 102.0)

    # Clear errors on bad inputs
    with pytest.raises(ValueError, match="age_yr=.*or fd="):
        vernier.Target(1.0, 0.0, (100.0, 101.0))
    with pytest.raises(ValueError, match="not both"):
        vernier.Target(1.0, 0.0, (100.0, 101.0), age_yr=300, fd=(-1e-9, 0.0))
    with pytest.raises(ValueError, match="0 < f_lo < f_hi"):
        vernier.Target(1.0, 0.0, (200.0, 100.0), age_yr=300)
    with pytest.raises(ValueError, match="ra must be"):
        vernier.Target(-0.1, 0.0, (100.0, 101.0), age_yr=300)
    with pytest.raises(ValueError, match="dec must be"):
        vernier.Target(1.0, 2.0, (100.0, 101.0), age_yr=300)
    with pytest.raises(ValueError, match="cannot parse"):
        vernier.Target("not-an-angle", 0.0, (100.0, 101.0), age_yr=300)
    with pytest.raises(ValueError, match="wander"):
        vernier.Target(1.0, 0.0, (100.0, 101.0), age_yr=300, wander=-1)


@pytest.mark.smoke
def test_sft_roundtrip_layout_hash_and_masks(tmp_path: Path):
    synth = vernier.Data.synthetic((200.0, 200.5), duration_days=1.0, sqrt_sn={"H1": 1.2, "L1": 0.8}, seed=3)
    assert synth.detectors == ("H1", "L1")
    assert synth.noise == "known"
    assert synth.n_sfts["H1"] == 50  # 48 core + 2 margin SFTs
    assert "Data(arrays)" in synth.summary()

    # Write real LAL SFT v3 files and reload via glob pattern
    written = synth.to_sfts(tmp_path / "sfts")
    assert len(written) == 2
    loaded = vernier.load_sfts(
        str(tmp_path / "sfts" / "*.sft"),
        band=(200.0, 200.5),
        detectors=("H1", "L1"),
        sqrt_sn={"H1": 1.2, "L1": 0.8},
        timing="analytic",
    )
    assert loaded.detectors == ("H1", "L1")
    assert loaded.window_gps == synth.window_gps
    assert loaded.layout_sha256 == synth.layout_sha256

    # Verify Python layout_sha256 matches C vn_data_layout_sha256 byte-for-byte
    ll = lowlevel.load()
    ll_desc = loaded._to_lowlevel_desc((6.1, 1.0))
    c_data = lowlevel.Data(ll, ll_desc)
    assert c_data.layout_sha256() == loaded.layout_sha256

    # Line masks alter layout_sha256 and pass C validation
    masked = loaded.with_masks(vernier.LineMask("H1", 200.1, 200.15), ("L1", 200.3, 200.32))
    assert len(masked.masks) == 2
    assert masked.layout_sha256 != loaded.layout_sha256
    c_masked = lowlevel.Data(ll, masked._to_lowlevel_desc((6.1, 1.0)))
    assert c_masked.layout_sha256() == masked.layout_sha256

    # Band selection and ASD estimation (both known and running_median from SFT files)
    sub = loaded.select_band(200.1, 200.3)
    assert sub.band == (200.1, 200.3)
    asd_known = sub.asd(width_hz=0.1)
    expected_harm = math.sqrt(2.0 / (1.0 / 1.2**2 + 1.0 / 0.8**2))
    assert np.allclose(asd_known["sqrt_sn"], expected_harm, rtol=1e-12)

    loaded_rm = vernier.load_sfts(tmp_path / "sfts", band=(200.0, 200.5), noise="running_median", timing="analytic")
    asd_rm = loaded_rm.asd(width_hz=0.25)
    assert np.all(np.isfinite(asd_rm["sqrt_sn"]))
    assert np.allclose(asd_rm["sqrt_sn"], expected_harm, rtol=0.15)


def test_data_from_description_and_errors(tmp_path: Path):
    synth = vernier.Data.synthetic((150.0, 150.4), duration_days=0.5, sqrt_sn=1.0, seed=5)
    sfts = synth.to_sfts(tmp_path / "sfts")
    tabs = synth._resolve_timing((1.0, 0.5))
    tim_path = tmp_path / "timing.npz"
    ephem.save(tim_path, tabs)

    desc = {
        "schema": "vernier-data/1",
        "source": "sft_files",
        "sft_paths": [str(p.relative_to(tmp_path)) for p in sfts],
        "detectors": ["H1", "L1"],
        "noise": {"kind": "known", "sqrt_sn": [1.0, 1.0]},
        "timing": {"file": "timing.npz"},
        "masks": [{"det": "H1", "f_lo": 150.2, "f_hi": 150.22}],
    }
    desc_path = tmp_path / "data.json"
    desc_path.write_text(json.dumps(desc))
    d = vernier.Data.from_description(desc_path)
    assert d.detectors == ("H1", "L1")
    assert len(d.masks) == 1
    assert len(d._resolve_timing((1.0, 0.5))) == 2

    # Error checks
    with pytest.raises(FileNotFoundError):
        vernier.load_sfts(tmp_path / "does_not_exist_*.sft")
    with pytest.raises(ValueError, match="outside SFT coverage"):
        vernier.load_sfts(tmp_path / "sfts", band=(500.0, 501.0), timing="analytic")
    with pytest.raises(ValueError, match="unknown detector"):
        synth.with_masks(vernier.LineMask("V1", 150.1, 150.2))
    with pytest.raises(ValueError, match="f_lo <= f_hi"):
        vernier.LineMask("H1", 200.0, 199.0)
