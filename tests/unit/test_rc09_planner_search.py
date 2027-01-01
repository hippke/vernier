# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests for the planner candidate search, exec_res C-4 un-capping, over-budget rebalancing, and Phase 2a fallback."""
import copy

import pytest

from vernier import (
    cert as cert_mod,
    plan as plan_mod,
    plan_law as pl,
    planner,
    planner_adapters as pa,
    planner_atlas as atlas_mod,
    planner_execres as xr,
    planner_rebalance as rb,
    planner_shapes as ps,
    price_rows as pr,
    prices as P,
)


def test_execres_certify_uncaps_c4_d_row_and_keeps_base_identical(atlas_by_id, monkeypatch):
    """After C-4 atlas regeneration, row['D'] holds the un-shifted C-4 depth; exec_res variants must certify
    at min(D_fam, D_plan) rather than being capped at the un-shifted row['D'], while non-exec_res plans stay unchanged. Checked under the C-4 law the rule was made for (cross_ant/1 changes both depths)."""
    monkeypatch.setenv("VERNIER_CROSS_LAW", "c4")
    row = atlas_by_id["n4-cert-061"]
    tab = P.attach_price_rows(P.resolve_table("paper-M2"), pr.load_named("r77"), rows_scope="sc_bcc")
    box = copy.deepcopy(ps.REF_BOX)
    box["rect_at_fmax"] = "per_tile"
    lay = copy.deepcopy(ps.REF_DATA_LAYOUT)
    ad = pa.AtlasShapeAdapter("sc_bcc")
    ev = ad.evaluate({"atlas_row": row}, 1e18, box, lay, tab, objective="core_s", max_ram_bytes=59 * (1 << 30),
                     rank_only=False)
    p0 = ev["plan"]
    D_base, _, c_base = ad.certify({"atlas_row": row}, p0, box, lay, tab, objective="core_s")
    assert D_base == pytest.approx(float(row["D"]), abs=0.02)

    q = xr.apply(p0, {"shift": "coarse", "pc": 1, "cc": 1, "pf": 2, "cf": 1},
                 factor=1.0, source=xr.ROWS_PRICE_SOURCE)
    D_xr, _, c_xr = ad.certify({"atlas_row": row}, q, box, lay, tab, objective="core_s")
    D_plan, _ = pl.certify_ladder(pl.plan_ladder_stages(q, params=row.get("params"), c2=True), p_det=0.9)
    assert D_xr == pytest.approx(D_plan, abs=1e-9)
    assert D_xr > D_base + 3.0
    assert D_xr <= float(row["recert"]["D_fam"]) + 1e-9
    cert_mod.validate(c_xr)
    assert not cert_mod.check_against_plan(c_xr, q)


def test_rebalance_certified_depth_returns_design_sigma_d_row(atlas_by_id):
    """planner_rebalance.certified_depth returns D_row at design sigma (> C-4 D_plan), so exec_res on a rebalanced
    plan is not capped at the un-shifted C-4 depth."""
    row = atlas_by_id["n4-cert-089"]
    ref = rb.build_plan(row["params"], ps.REF_BOX, ps.REF_DATA_LAYOUT)
    D_cert, D_row, D_plan = rb.certified_depth(ref, row["params"])
    assert D_cert == pytest.approx(min(D_row, D_plan), abs=1e-9)
    assert D_row > D_plan + 5.0


def test_prescreen_depth_and_candidates_rank_low_p_execres_rows(atlas_by_id):
    """Pure-float exec_res pre-screen runs without arb and ranks low-P rows by their exec_res upside."""
    from pathlib import Path
    tab_path = Path(__file__).resolve().parents[2] / "tests/data/prices/bench_baseline_ref.json"
    tab = P.attach_price_rows(P.resolve_table(str(tab_path)), pr.load_named("r77"), rows_scope="sc_bcc")
    box = copy.deepcopy(ps.REF_BOX)
    box["rect_at_fmax"] = "per_tile"
    lay = copy.deepcopy(ps.REF_DATA_LAYOUT)
    ad = pa.AtlasShapeAdapter("sc_bcc")
    entries = []
    for rid in ("n4-cert-102", "n4-cert-026"):
        r = atlas_by_id[rid]
        ev = ad.evaluate({"atlas_row": r}, 1e18, box, lay, tab, objective="core_s", max_ram_bytes=59 * (1 << 30),
                         rank_only=True)
        entries.append({"shape": "sc_bcc", "row": r, "plan": ev["plan"], "D_fam": r["recert"]["D_fam"]})
    assert atlas_by_id["n4-cert-102"]["D"] < atlas_by_id["n4-cert-026"]["D"]
    ranked = xr.prescreen_candidates(entries, 1e18, tab, "core_s", max_ram_bytes=59 * (1 << 30), top_k=2)
    assert len(ranked) == 2
    assert ranked[0]["row"]["id"] == "n4-cert-102"


def test_fit_tile_to_ram_keeps_final_size_bound_valid(atlas_by_id):
    """RAM re-tiling on REF_BOX must never leave final_size_bound above alpha_fin (fixes core_s 1e14 fallback to mtf)."""
    row = atlas_by_id["unify-0532"]
    tab = P.resolve_table("paper-M2")
    ad = pa.AtlasShapeAdapter("coherent_prefix")
    ev = ad.evaluate({"atlas_row": row}, 1e18, ps.REF_BOX, ps.REF_DATA_LAYOUT, tab, objective="core_s",
                     max_ram_bytes=59 * (1 << 30), rank_only=False)
    assert ev is not None and ev["feas"]
    D_c, _, cdoc = ad.certify({"atlas_row": row}, ev["plan"], ps.REF_BOX, ps.REF_DATA_LAYOUT, tab, objective="core_s")
    assert D_c > 125.0
    plan_mod.validate(ev["plan"])
    cert_mod.validate(cdoc)
    assert not cert_mod.check_against_plan(cdoc, ev["plan"])
