# SPDX-License-Identifier: GPL-3.0-or-later
"""Fast tests for sensitivity, signal injection/recovery, upper_limit, and certified atlas browsing."""
from __future__ import annotations

import math
from pathlib import Path

import pytest

import vernier


@pytest.mark.smoke
def test_inject_recover_sensitivity_and_upper_limit(tmp_path: Path):
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=2.0, seed=42)
    target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0)
    design = vernier.plan_search(target, data, budget="1 s", shapes=["fdmt_subcoh_zoom"], time_limit_s=10.0)

    # Certified strain sensitivity h0(f) = sqrt(S_n) / D90
    sens = vernier.sensitivity(design, data, band_width=0.25)
    assert sens.h0.shape == (2,)
    assert design.depth is not None
    assert math.isclose(sens.at(200.2), 2.0 / design.depth, rel_tol=1e-9)
    assert "Sensitivity" in sens.summary()
    with pytest.raises(ValueError, match="outside"):
        sens.at(199.0)

    # Inject a strong CW signal and recover it within 1 mHz
    sig = vernier.Injection.from_depth(
        depth=4.0,
        sqrt_sn=2.0,
        f=200.25,
        fd=-1.0e-10,
        cosi=0.8,
        psi=0.2,
        phi0=1.0,
    )
    cache = tmp_path / "prep_cache"
    ir = vernier.inject(design, data, sig, threads=2, prep_cache=cache)
    assert ir.n_detected == 1
    assert ir.detection_fraction == 1.0
    assert ir.recovered[0] is not None
    assert abs(ir.recovered[0]["f"] - sig.f) < 1e-3
    assert ir.recovered[0]["stat"] > 100.0
    assert "1/1 detected" in ir.summary()

    # Very weak signal (depth=500) should not be detected
    weak = vernier.Injection.from_depth(depth=500.0, sqrt_sn=2.0, f=200.35, fd=-5e-11, cosi=0.0, psi=0.0, phi0=0.0)
    ir_weak = vernier.inject(design, data, weak, threads=2, prep_cache=cache)
    assert ir_weak.n_detected == 0

    # Empirical upper limit reusing the prep_cache
    ul = vernier.upper_limit(
        design,
        data,
        level=0.90,
        depths=[4.0, 10.0, 16.0, 24.0],
        n_per_depth=4,
        batch_size=4,
        nboot=40,
        seed=7,
        threads=2,
        prep_cache=cache,
    )
    assert ul.n_injections == 16
    assert math.isfinite(ul.depth) and ul.depth > 5.0
    assert math.isclose(ul.h0, 2.0 / ul.depth, rel_tol=1e-9)
    assert len(ul.table) == 4
    assert "UpperLimit" in ul.summary()
    d_ul = ul.to_dict()
    assert d_ul["level"] == 0.90

    # Per-band upper limit (2 sub-bands of 0.25 Hz)
    ul_band = vernier.upper_limit(
        design,
        data,
        level=0.90,
        depths=[4.0, 16.0],
        n_per_depth=2,
        batch_size=2,
        band_width=0.25,
        nboot=10,
        seed=11,
        threads=2,
        prep_cache=cache,
    )
    assert len(ul_band.per_band) == 2
    assert ul_band.n_injections == 8
    assert "sub-bands: 2" in ul_band.summary()

    # Injection.random draws isotropic signals inside target box
    rnd = vernier.Injection.random(target, depth=10.0, sqrt_sn=2.0, n=5, seed=3)
    assert len(rnd) == 5
    assert all(200.0 <= j.f <= 200.5 and -1.0 <= j.cosi <= 1.0 and math.isclose(j.h0, 0.2) for j in rnd)


@pytest.mark.smoke
def test_atlas_browse_filter_frontier_and_to_design():
    a = vernier.atlas()
    assert len(a) > 500
    assert a.n_certified == len(a)
    assert "sc_bcc" in a.shapes
    assert "mtf" in a.shapes
    assert "Atlas(" in a.summary()

    a_all = vernier.atlas(certified_only=False)
    assert len(a_all) >= len(a)

    sub = a.filter(shape="mtf", min_depth=30.0, max_cost=1e16)
    assert len(sub) > 0
    assert all(e.shape == "mtf" and e.depth >= 30.0 and e.cost_incl <= 1e16 for e in sub)

    best = a.best(max_cost=1e15)
    assert best.id in a
    assert a[best.id].id == best.id
    assert a.get("nonexistent-id") is None
    assert "certified" in best.summary()

    front = a.frontier([1e11, 1e14, 1e17])
    assert len(front) == 3
    assert front[0]["D"] < front[1]["D"] < front[2]["D"]

    # Convert atlas entry to a validated Design
    d = best.to_design()
    assert d.n_stages == best.n_stages
    assert d.shape == best.shape
    assert "Design(" in d.summary()

    with pytest.raises(ValueError, match="no atlas entry"):
        a.best(max_cost=1.0)
    with pytest.raises(KeyError):
        _ = a["no-such-row"]
