# SPDX-License-Identifier: GPL-3.0-or-later
"""Tile-face regression: copies of children across stage-0 tile faces. Stage 0 is partitioned by the tile faces, but the
children of every later stage are clipped to the global box (per-tile boxes: in f), so a point within the children
reach of a face is evaluated by the tiles on both sides. The certificate's stage instance counts NB_k (1 <= k < K-1)
counted distinct points; the executor's summed per-tile evaluations exceeded them (b1e12 slice, 2 x 2 tiles, all
parents surviving: stage 1 6183 > 5928). NB_k now adds planner_shapes.tile_face_overlap_extra."""
import pytest

from vernier import plan as planmod
from vernier import planner_shapes as ps
from vernier.lowlevel import Plan, execute_tile

from test_zoom_fix import _make_b1e12_data, _slice_b1e12


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


def _all_survive_plan(ll, per_tile):
    _, d = _slice_b1e12(ll, df_hz=0.02, fd_half=3e-9)
    d["stages"] = d["stages"][:3]
    for st in d["stages"]:
        st["select"].pop("cap", None)
        st["select"]["x"] = 0.0            # every template survives: each tile evaluates its whole children reach
    d["stages"][-1]["select"] = {"kind": "union_final", "dof": d["stages"][-1]["select"]["dof"], "alpha": 0.01,
                                 "x": 1e9}
    d["prep"]["tile"]["df_hz"] = 0.01      # 2 f tiles
    d["prep"]["tile"]["dfd"] = (d["box"]["fd"]["hi"] - d["box"]["fd"]["lo"]) / 2 * (1 + 1e-9)   # 2 fd tiles / cells
    if per_tile:
        d["box"]["rect_at_fmax"] = "per_tile"
    return Plan(ll, planmod.canonical_bytes(d)), d


@pytest.mark.timeout(600)
@pytest.mark.parametrize("per_tile", [False, True])
def test_nb_counts_tile_face_copies(ll, per_tile):
    plan, d = _all_survive_plan(ll, per_tile)
    assert plan.n_tiles() == 4
    data = _make_b1e12_data(ll, plan, d, mult=1.0, noise_scale=1.0, tile_id=0)
    ev1 = sum(execute_tile(ll, plan, data, t, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1)["conformance"]["evaluated"][1]
              for t in range(4))
    K, L, _ = ps.stage_instance_counts(d, dedup=True, global_distinct=True)
    distinct, _ = ps.stage_box_count(d, 1)
    assert ev1 > distinct                       # copies across the stage-0 tile faces exist
    assert ps.tile_face_overlap_extra(d, 1) > 0
    assert L[1] >= ev1, (L[1], ev1)             # the certificate counts them
    assert ps.tile_face_overlap_extra(d, len(d["stages"]) - 1) == 0.0   # final stage: partitioned (I5)


def test_children_reach_rect_window_is_the_window():
    """Rect-window children are placed at the rounded parent lam (no frame drift between stages): per stage the reach
    is (max |window offset| + 1) child steps."""
    import json
    from pathlib import Path
    p = json.loads((Path(__file__).resolve().parents[2] / "tests/data/plans/b1e12.plan.json").read_text())
    r1 = ps._children_reach_dims(p, 1)
    s1, _ = ps._inst_steps(p, 1)
    w = p["stages"][1]["bank"]["win"]
    for dd in range(3):
        ww = w[dd]
        cells = max(abs(ww[0]), abs(ww[1])) if isinstance(ww, list) else abs(ww)
        assert r1[dd] == pytest.approx((cells + 1.0) * s1[dd] if s1[dd] > 0 else 0.0)


def test_exact_cell_children_reach_equals_minkowski():
    """exact_cell children (opt-in) are a subset of the minkowski_ellipsoid children (same outer
    ellipsoid E_c), so the per-dimension reach and the tile-face term are the minkowski ones (were inf)."""
    import copy
    from pathlib import Path
    from vernier import planner, planner_adapters, planner_atlas, prices
    row = next(r for r in planner_atlas.load_atlas() if r["id"] == "smb-b2400_It_2Ct_dopt")
    tbl = prices.resolve_table(str(Path(__file__).resolve().parents[1] / "data" / "prices" / "bench_prices_ref.json"))
    ad = planner_adapters.AtlasShapeAdapter(row["shape"])
    ev = ad.evaluate({"atlas_row": row}, 1e14, ps.REF_BOX, ps.REF_DATA_LAYOUT, tbl, objective="core_s",
                     max_ram_bytes=planner.REF_RAM_BYTES, rank_only=False)
    p = ev["plan"]
    q = copy.deepcopy(p)
    ks = ps.use_exact_cells(q)
    assert ks
    for k in ks:
        assert ps._children_reach_dims(q, k) == pytest.approx(ps._children_reach_dims(p, k), rel=1e-12)
        assert all(v < float("inf") for v in ps._children_reach_dims(q, k))
        assert ps.children_f_reach(q, k) == pytest.approx(ps.children_f_reach(p, k), rel=1e-12)
    for k in range(1, len(q["stages"]) - 1):
        ps._TFX_CACHE.clear()
        assert ps.tile_face_overlap_extra(q, k) == pytest.approx(ps.tile_face_overlap_extra(p, k), rel=1e-12)
