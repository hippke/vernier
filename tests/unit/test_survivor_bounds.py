# SPDX-License-Identifier: GPL-3.0-or-later
"""Survivor bounds on the executor's instance basis (planner_shapes.survivor_bounds 'instance').
Verified against executor survivor counts on gap-free and gapped data."""
import copy
import json

import pytest

from vernier import planner_atlas as PA
from vernier import planner_shapes as S
from vernier import twins_bank as tb

pytestmark = pytest.mark.smoke

ATLAS = PA.default_atlas_path()


@pytest.fixture(scope="module")
def rows():
    if not ATLAS.exists():
        pytest.skip("atlas not present")
    return [json.loads(line) for line in ATLAS.open()]


def _rect_multistage(rows, n=3, max_tiles=200):
    out = []
    for r in rows:
        p = r.get("plan")
        if not isinstance(p, dict) or len(p["stages"]) < 2:
            continue
        if any(st["bank"].get("lattice", st["bank"]["kind"]) not in ("fftgrid", "rect_fmean") for st in p["stages"]):
            continue
        if S._tile_band_components(p)["n_tiles"] > max_tiles:
            continue
        out.append(copy.deepcopy(p))
        if len(out) >= n:
            break
    if not out:
        pytest.skip("no small rect multi-stage atlas plan")
    return out


def _whole_box_count(plan, k):
    lo, hi = tb.box_bounds(plan["box"])
    t = {"id": 0}
    for d, key in enumerate(("f", "fd", "fdd")):
        t[key] = [lo[d], hi[d]]
        t[key + "_c"] = 0.5 * (lo[d] + hi[d])
    st = plan["stages"][k]
    return tb.BankTile(st, plan["box"], t, seed=(plan.get("rng") or {}).get("seed", 0),
                       **tb.plan_bank_geom(plan, k)).count()


def test_lattice_reach_bounds_the_children_bank(rows):
    """L_k >= the stage-k lattice points of the padded box (the children region of every tile)."""
    for p in _rect_multistage(rows):
        for k in range(1, len(p["stages"])):
            assert S.stage_lattice_reach(p, k) >= _whole_box_count(p, k)


def test_stage0_count_is_exact_and_mu_monotone(rows):
    for p in _rect_multistage(rows):
        K, L, mu = S.stage_instance_counts(p)
        ex = float(S.stage0_exact_count_tiles(p))
        assert K[0] == L[0] >= ex                       # exact for global banks, closed-form bound for anchored ones
        if not tb.plan_bank_geom(p, 0)["anchored"]:
            assert K[0] == ex
        assert mu[0] == 1.0 and all(b >= a for a, b in zip(mu, mu[1:]))
        Kd, _, mud = S.stage_instance_counts(p, dedup=True)
        assert all(m == 1.0 for m in mud) and all(a <= b for a, b in zip(Kd, K))


def test_instance_bound_dominates_distinct_bound(rows):
    for p in _rect_multistage(rows):
        inst = S.survivor_bounds(p)
        dist = S.survivor_bounds(p, mode="distinct")
        assert all(a["E_surv"] >= b["E_surv"] * (1 - 1e-12) for a, b in zip(inst, dist))
        assert all(r["basis"] != "planner" for r in inst)


def test_final_size_bound_is_monotone_in_the_threshold(rows):
    p = _rect_multistage(rows, n=1)[0]
    b0 = S.final_size_bound(p)[0]
    q = copy.deepcopy(p)
    q["stages"][-1]["select"]["x"] = float(q["stages"][-1]["select"]["x"]) + 5.0
    assert S.final_size_bound(q)[0] < b0


def test_certificate_fails_closed_on_an_unsized_final_threshold(rows):
    """azf_zoom (e0950-like): x_fin was sized for B L templates, the executor's bank has P = 2 times more."""
    from vernier import planner_adapters as A
    from vernier import prices
    for r in rows:
        p = r.get("plan")
        if r.get("shape") != "azf_zoom" or not isinstance(p, dict) or len(p["stages"]) != 1:
            continue
        p = copy.deepcopy(p)
        if S._tile_band_components(p)["n_tiles"] > 200:
            continue
        S.conform_caps(p)
        fb = S.final_size_bound(p)[0]
        a_hi = 0.01 * (1 - S.CAP_SIZE_SHARE) * 0.98
        if fb <= a_hi:
            continue
        with pytest.raises(ValueError, match="final-stage size bound"):
            A._build_certificate(p, S.REF_DATA_LAYOUT, 1.0, 1e9, 1e9, prices.resolve_table("paper-V2"))
        q = copy.deepcopy(p)
        sel = q["stages"][-1]["select"]
        while S.final_size_bound(q)[0] > a_hi:
            sel["x"] = float(sel["x"]) + 0.25
        c = A._build_certificate(q, S.REF_DATA_LAYOUT, 1.0, 1e9, 1e9, prices.resolve_table("paper-V2"))
        assert float(c["size"]["total"]["hi"]) <= 0.01
        return
    pytest.skip("no single-stage azf_zoom atlas plan with an unsized final threshold")
