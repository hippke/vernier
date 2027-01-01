# SPDX-License-Identifier: GPL-3.0-or-later
"""Cell-union regression of the final threshold: fit_tile_to_ram fits a per-tile plan as its rectangle, where
per_tile_has_cells is False, so the rectangle's re-conform sized the final threshold without the per-tile fd / fdd cell
copies that the certificate counts (cell union). The deepest coherent_prefix / sc_bcc rows on REF_BOX then failed
certification (final size bound 0.009502-0.00951 > 0.0095) and core_s 1e14 fell from D 130 to the mtf pick D 75.63."""
import pytest

from vernier import planner, planner_adapters, planner_atlas, planner_shapes, prices
from vernier import cert as certmod
from pathlib import Path

REF_PRICES = Path(__file__).resolve().parents[1] / "data" / "prices" / "bench_prices_ref.json"


@pytest.fixture(scope="module")
def atlas_by_id():
    return {r["id"]: r for r in planner_atlas.load_atlas()}


@pytest.mark.parametrize("rid", ["smb-b2400_It_2Ct_dopt", "unify-0532"])
def test_deep_per_tile_row_with_cells_certifies(atlas_by_id, rid):
    row = atlas_by_id[rid]
    tbl = planner._price_rows_table(prices.resolve_table(str(REF_PRICES)), None, "core_s")
    ad = planner_adapters.AtlasShapeAdapter(row["shape"])
    ev = ad.evaluate({"atlas_row": row}, 1e14, planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, tbl,
                     objective="core_s", max_ram_bytes=planner.REF_RAM_BYTES, rank_only=False)
    assert ev and ev["feas"]
    p = ev["plan"]
    # the case of the bug: a per-tile plan that the RAM fit gave fd / fdd cells
    assert (p.get("box") or {}).get("rect_at_fmax") == "per_tile"
    assert planner_shapes.per_tile_has_cells(p)
    bound = planner_shapes.final_size_bound(p)[0]
    assert bound <= (1.0 - planner_shapes.CAP_SIZE_SHARE) * planner_shapes._alpha_of(p)
    d_cert, cost, c = ad.certify({"atlas_row": row}, p, planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, tbl,
                                 objective="core_s")
    assert d_cert > 120.0
    assert certmod.check_against_plan(c, p) == []


def test_exact_cell_children_have_the_minkowski_f_reach(atlas_by_id):
    """children_f_reach returned inf for exact_cell children stages, so the per-tile cell-union
    overlap term of exact_cell plans (opt-in VERNIER_CHILD_ENCLOSURE / use_exact_cells) blew up 5,500-118,000x and the
    deepest exact_cell SC-BCC picks failed the final size bound. exact_cell children are a subset of the
    minkowski_ellipsoid children (same outer ellipsoid E_c), so they get the same reach."""
    import copy
    row = atlas_by_id["smb-b2400_It_2Ct_dopt"]
    tbl = planner._price_rows_table(prices.resolve_table(str(REF_PRICES)), None, "core_s")
    ad = planner_adapters.AtlasShapeAdapter(row["shape"])
    ev = ad.evaluate({"atlas_row": row}, 1e14, planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, tbl,
                     objective="core_s", max_ram_bytes=planner.REF_RAM_BYTES, rank_only=False)
    p = ev["plan"]
    q = copy.deepcopy(p)
    ks = planner_shapes.use_exact_cells(q)
    assert ks, "the SC-BCC plan has A3* -> A3* children stages"
    for k in ks:
        r_m, r_e = planner_shapes.children_f_reach(p, k), planner_shapes.children_f_reach(q, k)
        assert r_e < float("inf") and r_e == pytest.approx(r_m, rel=1e-12)
        assert planner_shapes.per_tile_cell_overlap_extra(q, k) == pytest.approx(
            planner_shapes.per_tile_cell_overlap_extra(p, k), rel=1e-12)
    assert planner_shapes.final_size_bound(q)[0] <= (1.0 - planner_shapes.CAP_SIZE_SHARE) * planner_shapes._alpha_of(q)
