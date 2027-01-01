# SPDX-License-Identifier: GPL-3.0-or-later
"""Label-only N4 (SC-BCC) atlas rows and fine-column spacing regressions: the prebuilt plan of a
row (map.json ladder + label tails) inserts stages, shifts the tails and uses mu 0.3, so the copied certificate depth
is not delivered (unify-0550: N4-model D90 of the translated ladder 72.0 vs 83.22; unify-0567: 101.3 vs 125.16).
The planner must reject them (the faithful n4-cert rows with params remain)."""
import math

import numpy as np
import pytest
from scipy import special, stats

from vernier import planner_adapters as A, planner_atlas as AT, planner_shapes as S


@pytest.fixture(scope="module")
def atlas():
    # the rows as stored in atlas/frontier.jsonl, read directly: AT.load_atlas() is a process-wide cache whose row
    # plans the planner replaces by their conformed versions (raised x_fin), so after test_planner in the
    # same process the cached ladders are no longer the rows' own
    import json
    with open(AT.DEFAULT_ATLAS_PATH) as f:
        rows = [json.loads(ln) for ln in f if ln.strip()]
    return {r["id"]: r for r in rows}


def _n4_power(stages, D, nc=100):
    """N4 SCBCCDesign.pdet with the 100-atom BCC offset law (float, for the test only)."""
    t = np.linspace(0.0, 1.0, 101)
    rho = np.sqrt(t)
    cap = lambda d: np.pi * np.maximum(0, rho - d) ** 2 * (3 * rho - np.maximum(0, rho - d)) / 3
    v = 4 * np.pi / 3 * rho ** 3 - 8 * cap(math.sqrt(0.6)) - 6 * cap(2 / math.sqrt(5))
    F = np.maximum.accumulate(np.clip(v / (32 / (5 * math.sqrt(5))), 0, 1)); F[-1] = 1.0
    w = np.diff(np.concatenate([[0.0], F])); mt, mw = t[w > 0], w[w > 0]
    c = np.arange(nc) / nc
    g = ((1 + c * c) ** 2 / 4 + c * c) / 0.8
    miss = np.zeros(nc)
    for L, dof, x, mu, sig in stages:
        keep = np.clip(1 - (np.sqrt(mu * mt) + sig) ** 2, 0, None)
        lam = (0.24 * L * g / D ** 2)[:, None] * keep[None, :]
        miss += np.maximum(special.chndtr(x, dof, lam), stats.ncx2.cdf(x, dof, lam)) @ mw
    return float(np.mean(np.maximum(0, 1 - miss)))


def _ladder(plan, sig):
    return [(st["L"], st["select"]["dof"], st["select"]["x"], st["bank"]["mu"], sig) for st in plan["stages"]]


def test_label_only_n4_rows_are_rejected(atlas):
    assert "4 stages" in AT.atlas_row_truncated(atlas["unify-0550"])
    assert "truncated" in AT.atlas_row_truncated(atlas["unify-0567"])
    bad = [r for r in atlas.values() if r["source"] == "UNIFY:N4"]
    assert bad and all(AT.n4_label_mismatch(r) for r in bad)
    # rows with N4 params are translated by n4_to_plan and stay feasible candidates
    for rid in ("n4-cert-012", "n4-cert-043"):
        assert AT.n4_label_mismatch(atlas[rid]) == ""


def test_translated_ladder_does_not_deliver_the_row_depth(atlas):
    """The reason for the guard, in the certificate's own (N4) model: the faithful design (n4-cert-012) has power
    >= 0.9 at D = 83.22, the label-only twin's translated ladder (unify-0550) does not (0.73)."""
    p_good = _n4_power(_ladder(atlas["n4-cert-012"]["plan"], 0.0562), 83.22)
    p_bad = _n4_power(_ladder(atlas["unify-0550"]["plan"], 0.0562), 83.22)
    assert p_good >= 0.895 and p_bad < 0.8


def test_planner_adapter_marks_them_infeasible(atlas):
    ad = A.AtlasShapeAdapter("sc_bcc")
    ev = ad.evaluate({"atlas_row": atlas["unify-0550"]}, 1e30, S.ATLAS_BOX, S.REF_DATA_LAYOUT,
                     A._prices.resolve_table("paper-M2"), objective="b_incl")
    assert ev is not None and not ev["feas"]


def _fresh_fitted(row, ram=14e9):
    import copy
    r = copy.deepcopy(row)
    r.pop("plan", None)                       # fresh translation (n4_to_plan), not the prebuilt atlas plan
    p, *_ = A.AtlasShapeAdapter("sc_bcc")._plan_from_row(r, S.ATLAS_BOX, S.REF_DATA_LAYOUT, "paper-M2", "core_s", 1e8)
    S.fit_tile_to_ram(p, ram)
    return p


@pytest.mark.parametrize("rid", ["n4-cert-012", "n4-cert-044"])
def test_fd_columns_keep_their_spacing_per_tile(atlas, rid):
    """Fine (complex) spectra of N4 plans have 1.6-2.3-d segments; their fd columns must keep the
    FD_COL_SPACING spacing per fd tile (was: 64 per box, then / n_fd -> 1-2 per tile, the first COH_SEGCOMB stage kept ~0.2
    of the signal); the coarse ones 2 / T^2 (was: 4096 per box -> 5 / T^2 per tile at 1e21)."""
    p = _fresh_fitted(atlas[rid])
    tc = S._tile_band_components(p)
    assert tc["n_fd"] > 1
    y = {"fine": S.FD_COL_SPACING["fine_long"], "coarse": S.FD_COL_SPACING["coarse_bcc"]}
    for sp in p["spectra"]:
        width = tc["tile_dfd"] + tc["tile_dfdd"] * 0.5 * sp["segments"]["count"] * sp["T_seg"]   # fdd drift
        spacing = width * sp["T_seg"] ** 2 / sp["cols"]["fd"]
        assert spacing <= y[sp["id"]] * 1.001, (sp["id"], sp["cols"], spacing)


def test_apply_n_fd_scales_columns_by_the_actual_cell():
    """With a design de-chirp cell (orig dfd) smaller than box / n_fd the cell stays: the columns must stay too."""
    import copy
    at = {r["id"]: r for r in AT.load_atlas()}
    p = _fresh_fitted(at["n4-cert-012"])
    q = copy.deepcopy(p)
    cols0 = [sp["cols"]["fd"] for sp in q["spectra"]]
    S.fit_tile_to_ram(q, 14e9)                 # refit of a fitted plan (conform re-runs it): no change in spacing
    assert [sp["cols"]["fd"] for sp in q["spectra"]] == cols0
