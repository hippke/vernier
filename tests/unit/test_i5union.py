# SPDX-License-Identifier: GPL-3.0-or-later
"""Cell-union regression (merge check I5): a per-tile box cut into fd (fdd) cells. Every cell's bank region is a
padded box of its own (per-tile box), so neighbouring cells overlap by the pad at every stage and both evaluate the final
templates of the overlap; the old merge refused them ("final-stage clipping failed (I5)"; kernel-benchmark box, fdd = 0 'h' design,
tiles 316 / 317). The merge now keeps the union at cell faces: per template the row with the highest statistic,
flagged CELL_DUP. Duplicates anywhere else (f tile faces, rectangle boxes) stay an I5 error."""
import numpy as np
import pytest

from vernier import plan as planmod
from vernier import run as runmod
from vernier.lowlevel import Plan, execute_tile

from test_zoom_fix import _make_b1e12_data, _slice_b1e12


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


def _cand(tile, f, fd, fdd, stat, flags=None):
    n = len(tile)
    return {"tile": np.asarray(tile), "f": np.asarray(f, float), "fd": np.asarray(fd, float),
            "fdd": np.asarray(fdd, float), "stat": np.asarray(stat, np.float32),
            "chain": np.zeros((n, 2), np.float32), "cluster": np.zeros(n, np.int64),
            "flags": np.zeros(n, np.uint32) if flags is None else np.asarray(flags, np.uint32),
            "cluster_size": np.ones(n, np.int64), "shift_id": np.zeros(n, np.int64)}


def _results(c):
    out = []
    for t in sorted(set(c["tile"].tolist())):
        m = c["tile"] == t
        out.append({"tile": int(t), "candidates": {k: v[m] for k, v in c.items()}})
    return out


def test_template_groups_tolerances_and_interleaving():
    """Groups of 2-4 copies (a corner of 2 x 2 cells), last-bit fd / fdd differences far below a step, and rows of
    other templates with equal f / fd sorting between two copies are all grouped exactly."""
    e = 3e-25   # neighbouring cells' fd of one template differ in the last bits (des_fdd0_h: <= 3.1e-25)
    c = _cand(tile=[0, 1, 2, 3, 0, 0, 1],
              f=[100.0] * 7,
              fd=[1e-9, 1e-9 + e, 1e-9, 1e-9 + e, 1e-9, 1e-9 + 2e-14, 1e-9 + 2e-14],
              fdd=[1e-19, 1e-19, 1e-19 + 1e-33, 1e-19, 2e-19, 1e-19, 1e-19],
              stat=[50, 60, 55, 40, 70, 80, 81])
    rows = np.arange(7)
    g = runmod.template_groups(c, rows)
    assert len({g[i] for i in (0, 1, 2, 3)}) == 1          # 4 copies of one template (corner)
    assert g[4] != g[0] and g[5] != g[0] and g[5] == g[6]  # other fdd / other fd step: other templates
    pairs = runmod.duplicate_candidates(c)
    assert len(pairs) == 4                                 # 3 extra copies + 1 at the second template


def test_union_merge_at_cell_faces_and_i5_elsewhere():
    c = _cand(tile=[0, 1, 1, 2], f=[100.0, 100.0, 100.5, 100.0], fd=[0.0] * 4, fdd=[0.0] * 4, stat=[50, 60, 70, 55])
    groups = {0: (99.0, 101.0), 1: (99.0, 101.0), 2: (99.0, 101.0)}
    st = {}
    out = runmod.merge_candidates(_results(c), groups, st)
    assert st["cell_face_duplicates"] == 2 and len(out["f"]) == 2
    i = int(np.flatnonzero(out["f"] == 100.0)[0])
    assert out["tile"][i] == 1 and out["stat"][i] == 60 and out["flags"][i] & runmod.CELL_DUP
    j = int(np.flatnonzero(out["f"] == 100.5)[0])
    assert not out["flags"][j] & runmod.CELL_DUP
    # ties: the lowest tile id
    c2 = _cand(tile=[0, 1], f=[100.0, 100.0], fd=[0.0, 0.0], fdd=[0.0, 0.0], stat=[60, 60])
    assert runmod.merge_candidates(_results(c2), {0: (1, 2), 1: (1, 2)})["tile"].tolist() == [0]
    # another f tile (f tile face) or no cell groups (rectangle box): still an I5 error
    with pytest.raises(RuntimeError, match="I5"):
        runmod.merge_candidates(_results(c), {0: (99.0, 101.0), 1: (99.0, 101.0), 2: (101.0, 103.0)})
    with pytest.raises(RuntimeError, match="I5"):
        runmod.merge_candidates(_results(c))
    # cap-declared rows of earlier stages are never merged or checked
    c3 = _cand(tile=[0, 1], f=[100.0, 100.0], fd=[0.0, 0.0], fdd=[0.0, 0.0], stat=[60, 61], flags=[1, 1])
    c3["chain"][:, -1] = np.nan
    assert len(runmod.merge_candidates(_results(c3))["f"]) == 2


def _cells_plan(ll, n_fd=2):
    _, d = _slice_b1e12(ll, df_hz=0.2, fd_half=1.5e-8)
    d["box"]["rect_at_fmax"] = "per_tile"
    d["prep"]["tile"]["dfd"] = (d["box"]["fd"]["hi"] - d["box"]["fd"]["lo"]) / n_fd * (1 + 1e-9)
    return Plan(ll, planmod.canonical_bytes(d)), d


@pytest.mark.parametrize("k", [-0.5, 0.0, 0.5])
def test_source_on_an_fd_cell_face_is_kept_as_union(ll, k):
    """Loud noise-free source k final fd steps from the face between two cells: the cells report overlapping
    final templates (main's merge raised I5); the union merge keeps every template either cell reported, with the
    higher statistic, and the source is detected."""
    plan, d = _cells_plan(ll)
    g0 = plan.tile(0)
    from vernier import twins_bank as tb
    K = len(d["stages"])
    step = float(tb.BankTile(d["stages"][K - 1], d["box"], tb.plan_tiles(d)[0], seed=(d.get("rng") or {}).get("seed", 0),
                             **tb.plan_bank_geom(d, K - 1)).gen[1][1])
    data = _make_b1e12_data(ll, plan, d, mult=1.0, noise_scale=0.0, tile_id=0)
    inj = [{"f": g0["f_c"] + 0.00123, "fd": g0["fd"][1] + k * step, "fdd": g0["fdd_c"], "h0": 0.13, "cosi": 0.5,
            "psi": 0.3, "phi0": 0.7}]
    res = [{"tile": t, "candidates": execute_tile(ll, plan, data, t, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1,
                                                  inject=inj)["candidates"]} for t in (0, 1)]
    with pytest.raises(RuntimeError, match="I5"):
        runmod.merge_candidates(res)
    groups = runmod.cell_groups(d, plan, [0, 1])
    assert groups is not None and groups[0] == groups[1]
    st = {}
    out = runmod.merge_candidates(res, groups, st)
    assert st["cell_face_duplicates"] > 0 and runmod.duplicate_candidates(out) == []
    # union: every final template of either cell is present once, with the higher statistic
    raw = {}
    for r in res:
        c = r["candidates"]
        for f, fd, fdd, s, fl in zip(c["f"], c["fd"], c["fdd"], c["stat"], c["flags"]):
            if fl & 1:
                continue
            key = (round(float(f) / 1e-10), round(float(fd) / 1e-19), round(float(fdd) / 1e-28))
            raw[key] = max(raw.get(key, -np.inf), float(s))
    fin = (np.asarray(out["flags"]) & 1) == 0
    got = {(round(float(f) / 1e-10), round(float(fd) / 1e-19), round(float(fdd) / 1e-28)): float(s)
           for f, fd, fdd, s in zip(out["f"][fin], out["fd"][fin], out["fdd"][fin], out["stat"][fin])}
    assert len(got) == int(fin.sum())
    assert got == raw
    n_flag = int(((np.asarray(out["flags"]) & runmod.CELL_DUP) != 0).sum())
    assert 1 <= n_flag <= st["cell_face_duplicates"]   # one flagged row per merged template (2-4 copies each)
    x_fin = d["stages"][K - 1]["select"]["x"]
    near = fin & (np.abs(out["f"] - inj[0]["f"]) < 4.0 / d["stages"][K - 1]["T"])
    assert near.any() and out["stat"][near].max() >= x_fin


def test_cell_groups_only_for_per_tile_cells(ll):
    plan, d = _cells_plan(ll)
    assert runmod.cell_groups(d, plan, [0, 1]) is not None
    _, d1 = _slice_b1e12(ll, df_hz=0.2, fd_half=1.5e-8)
    d1["prep"]["tile"]["dfd"] = (d1["box"]["fd"]["hi"] - d1["box"]["fd"]["lo"]) / 2 * (1 + 1e-9)
    p1 = Plan(ll, planmod.canonical_bytes(d1))
    assert d1["box"]["rect_at_fmax"] is True and runmod.cell_groups(d1, p1, [0, 1]) is None   # rectangle cells


def test_certificate_counts_every_cell_copy(ll):
    """Certificate (cell union): for a per-tile box with cells the stage instance counts NB_k (k >= 1) bound the summed
    per-cell evaluations (exact twin counts of every cell's children region), not only the distinct points; boxes
    without cells keep the distinct count."""
    from vernier import planner_shapes as ps
    from vernier import twins_bank as tb
    _, d = _slice_b1e12(ll, df_hz=0.2, fd_half=1.5e-8)
    d0 = __import__("copy").deepcopy(d)
    d["box"]["rect_at_fmax"] = "per_tile"
    d["prep"]["tile"]["dfd"] = (d["box"]["fd"]["hi"] - d["box"]["fd"]["lo"]) / 3 * (1 + 1e-9)
    d["prep"]["tile"]["dfdd"] = (d["box"]["fdd"]["hi"] - d["box"]["fdd"]["lo"]) / 2 * (1 + 1e-9)
    assert ps.per_tile_has_cells(d) and not ps.per_tile_has_cells(d0)
    tiles = tb.plan_tiles(d)
    assert len(tiles) == 6
    seed = (d.get("rng") or {}).get("seed", 0)
    K, L, _ = ps.stage_instance_counts(d, dedup=True, global_distinct=True)
    for k in range(1, len(d["stages"])):
        g = tb.plan_bank_geom(d, k)
        inst = sum(tb.BankTile(d["stages"][k], d["box"], t, seed=seed, **g).count() for t in tiles)
        distinct, _ = ps.stage_box_count(d, k)
        assert inst > distinct                  # the cells' overlap is evaluated more than once
        assert L[k] >= inst, (k, L[k], inst)    # the certificate counts every copy
    K0, L0, _ = ps.stage_instance_counts(d0, dedup=True, global_distinct=True)
    for k in range(1, len(d0["stages"])):
        assert L0[k] == min(ps.stage_lattice_reach(d0, k), ps.stage_box_count(d0, k)[0])   # unchanged path
