# SPDX-License-Identifier: GPL-3.0-or-later
"""SC-BCC stage-threshold re-balancing (planner_rebalance, planner knob "rebalance"): transplanting the unchanged
design reproduces the plan; a re-balanced g1e19 (n4-cert-089) certifies at >= the reference depth and is predicted
cheaper; the knob is on under wall-clock objectives and never under operation-count objectives."""
import pytest

from vernier import plan as planmod
from vernier import planner as PL
from vernier import planner_rebalance as RB
from vernier import planner_shapes as S
from vernier import price_rows as PR
from vernier import prices as P


@pytest.mark.timeout(300)   # ~10 s on an idle core (law bisections + 2 certifications)
def test_rebalance_transplant_identity_and_g1e19(atlas_by_id):
    row = atlas_by_id["n4-cert-089"]
    par = row["params"]
    ref = RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT)
    same = RB.transplant(ref, RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT), RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT))
    assert planmod.sha256(same) == planmod.sha256(ref)
    D_ref, _, _ = RB.certified_depth(ref, par)
    res = RB.rebalance(par, D_ref, P.resolve_table("paper-M2"), PR.default_rows(), S.REF_BOX, S.REF_DATA_LAYOUT,
                       ref_plan=ref, q0_mults=(0.4, 1.0), mu0_mults=(0.91, 1.0))
    assert res is not None
    assert res["D_cert"] >= D_ref
    # executed-provider sigma: the coarse stage's executed P / fd spacing dominates the ladder, so the
    # joint (mu, q) rebalance gains ~1.00x (it gained > 1.25x under the C-2 design sigma)
    assert res["gain_pred"] >= 1.0
    if res["gain_pred"] > 1.01:   # direction of the move only when the rebalance moves at all (C-4: often none)
        assert res["q"][0] < res["q_ref"][0] and res["q"][1] > res["q_ref"][1]
    planmod.validate(res["plan"])
    # only stage fields and the children expectation move
    for st_new, st_ref in zip(res["plan"]["stages"], ref["stages"]):
        assert st_new["N"] == st_ref["N"] and st_new["combine"] == st_ref["combine"]
    assert res["plan"]["stages"][-1]["select"] == ref["stages"][-1]["select"]


def test_rebalance_knob_gating():
    m2 = P.resolve_table("paper-M2")
    assert PL._rebalance_enabled(None, "core_s", m2)              # default on under wall-clock objectives
    assert PL._rebalance_enabled({}, "wall_8t", m2)
    assert not PL._rebalance_enabled({"rebalance": False}, "core_s", m2)
    assert not PL._rebalance_enabled(None, "b_incl", m2)           # operation-count plans never change
    assert not PL._rebalance_enabled({"rebalance": True}, "b_excl", m2)


@pytest.mark.timeout(600)   # ~1-2 min on an idle core (short joint search + certification)
def test_rebalance_joint_g1e19(atlas_by_id):
    """mode "joint": all intermediate q_k and all mu_k move; certified depth >= reference, the final threshold is
    re-sized to the same certified false-alarm bound, the plan validates and only stage fields change."""
    row = atlas_by_id["n4-cert-089"]
    par = row["params"]
    ref = RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT)
    D_ref, _, _ = RB.certified_depth(ref, par)
    fsb_ref = S.final_size_bound(ref)[0]
    res = RB.rebalance_joint(par, D_ref, P.resolve_table("paper-M2"), PR.default_rows(), S.REF_BOX, S.REF_DATA_LAYOUT,
                             ref_plan=ref, maxfev=40, with_q01=False)
    assert res is not None and res["mode"] == "joint"
    assert res["D_cert"] >= D_ref
    assert res["gain_pred"] > 1.05
    assert len(res["mu"]) == len(par["stages"]) and len(res["q"]) == len(par["stages"]) - 1
    pl = res["plan"]
    planmod.validate(pl)
    assert S.final_size_bound(pl)[0] <= fsb_ref * (1.0 + 1e-9)
    for k, (st_new, st_ref) in enumerate(zip(pl["stages"], ref["stages"])):
        assert st_new["N"] == st_ref["N"] and st_new["combine"] == st_ref["combine"]
        assert st_new["bank"]["mu"] == pytest.approx(res["mu"][k], rel=1e-12)
    assert pl["prep"] == ref["prep"]
    # the returned plan is sized exactly (production sizing), not with the search-mode tolerance
    again = RB.build_plan(res["params"], S.REF_BOX, S.REF_DATA_LAYOUT)
    assert again["stages"][-1]["select"]["x"] == pl["stages"][-1]["select"]["x"]
    assert S._SIZE_FINAL_SEARCH is None


def test_size_final_search_mode_is_conservative(atlas_by_id):
    """search-mode sizing (joint search only) gives x_fin >= the exact x_fin within its tolerance, bound <= target."""
    par = atlas_by_id["n4-cert-089"]["params"]
    exact = RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT)
    x_ex = exact["stages"][-1]["select"]["x"]
    with RB._search_sizing(rel_tol=1e-6) as ss:
        ss.state["hint"] = x_ex * 1.003
        fast = RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT)
    x_f = fast["stages"][-1]["select"]["x"]
    assert x_ex * (1.0 - 1e-7) <= x_f <= x_ex * (1.0 + 2e-6)
    assert S.final_size_bound(fast)[0] <= S.final_size_bound(exact)[0] * (1.0 + 1e-6)
    assert S._SIZE_FINAL_SEARCH is None


def test_rebalance_mode_knob():
    assert PL._rebalance_mode(None) == RB.DEFAULT_MODE
    assert PL._rebalance_mode({"rebalance": True}) == RB.DEFAULT_MODE
    assert PL._rebalance_mode({"rebalance": "q01"}) == "q01"
    assert PL._rebalance_mode({"rebalance": "joint"}) == "joint"
    with pytest.raises(ValueError):
        PL._rebalance_mode({"rebalance": "all"})
    assert PL._rebalance_enabled({"rebalance": "joint"}, "core_s", P.resolve_table("paper-M2"))


def test_plan_search_forwards_rebalance(monkeypatch):
    """vernier.plan_search(rebalance=...) reaches the planner's knobs (None leaves them untouched)."""
    import vernier
    from vernier import planner as _pl
    seen = {}

    def fake_plan(*a, **kw):
        seen["knobs"] = kw.get("knobs")
        raise RuntimeError("stop")

    monkeypatch.setattr(_pl, "plan", fake_plan)
    data = vernier.Data.synthetic((100.0, 100.5), 1.0, seed=1)
    tgt = vernier.Target.from_degrees(350.8, 58.8, f=(100.0, 100.5), age_yr=330.0)
    for val, want in ((None, None), ("q01", {"rebalance": "q01"}), (False, {"rebalance": False})):
        try:
            vernier.plan_search(tgt, data, "10 core-hours", rebalance=val)
        except RuntimeError:
            pass
        assert seen["knobs"] == want


def test_rebalance_default_mode_by_box():
    """Default re-balancing: joint on rectangle boxes, q01 on per-tile boxes; explicit modes win."""
    from vernier import planner as _pl
    assert _pl._rebalance_mode(None, {"rect_at_fmax": True}) == "joint"
    assert _pl._rebalance_mode(None, {"rect_at_fmax": "per_tile"}) == "q01"
    assert _pl._rebalance_mode({"rebalance": "joint"}, {"rect_at_fmax": "per_tile"}) == "joint"
    assert _pl._rebalance_mode({"rebalance": True}, {"rect_at_fmax": "per_tile"}) == "q01"


@pytest.mark.timeout(300)
def test_rebalance_preserves_exec_res_fields(atlas_by_id):
    """rebalance and rebalance_joint keep exec_res provider fields (subbin_shift, P, pad_bins, cols, f_stride_q0,
    meta.exec_res) intact, including when mu0 changes stage-0 P / f_stride_q0."""
    from vernier import planner_execres as XR
    row = atlas_by_id["smb-b2000_It2_3Ct_dopt"]
    par = row["params"]
    base = RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT)
    v = {"shift": "coarse", "pc": 2, "cc": 2, "pf": 2, "cf": 1}
    ref = XR.apply(base, v, factor=1.0, source=XR.ROWS_PRICE_SOURCE)
    # Round-trip transplant identity with exec_res
    b0 = RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT, exec_res=ref["meta"]["exec_res"])
    same = RB.transplant(ref, b0, RB.build_plan(par, S.REF_BOX, S.REF_DATA_LAYOUT, exec_res=ref["meta"]["exec_res"]))
    assert planmod.sha256(same) == planmod.sha256(ref)

    D_ref, _, _ = RB.certified_depth(ref, par)
    r77 = PR.load_named("r77")
    tbl = P.attach_price_rows(P.resolve_table("paper-M2"), r77, rows_scope="sc_bcc")
    res_q01 = RB.rebalance(par, D_ref, tbl, r77, S.REF_BOX, S.REF_DATA_LAYOUT,
                           ref_plan=ref, q0_mults=(0.1, 0.22, 1.0), mu0_mults=(0.91, 1.0))
    assert res_q01 is not None and res_q01["D_cert"] >= D_ref - 1e-9
    assert res_q01["plan"]["meta"]["exec_res"] == ref["meta"]["exec_res"]
    res = RB.rebalance_joint(par, D_ref, tbl, r77, S.REF_BOX, S.REF_DATA_LAYOUT,
                             ref_plan=ref, maxfev=30, with_q01=False)
    assert res is not None and res["D_cert"] >= D_ref - 1e-9
    assert res["gain_pred"] > 1.05
    pl = res["plan"]
    planmod.validate(pl)
    assert pl["meta"]["exec_res"] == ref["meta"]["exec_res"]
    sp_ref = {s["id"]: s for s in ref["spectra"]}
    sp_new = {s["id"]: s for s in pl["spectra"]}
    for sid in sp_ref:
        assert sp_new[sid].get("subbin_shift") == sp_ref[sid].get("subbin_shift")
        assert sp_new[sid].get("cols") == sp_ref[sid].get("cols")
        assert sp_new[sid].get("pad_bins") == sp_ref[sid].get("pad_bins")
    assert sp_new["fine"]["P"] == sp_ref["fine"]["P"]
    assert sp_new["coarse"]["P"] % v["pc"] == 0 and sp_new["coarse"]["P"] >= 2 * v["pc"]
    st0 = pl["stages"][0]
    b0_new = st0["bank"]
    fbin = 1.0 / (float(sp_new["coarse"]["P"]) * float(sp_new["coarse"]["T_seg"]))
    step0 = S._a3star_f_step_hz(float(st0["T"]), float(st0["L"]), int(st0["N"]), b0_new["metric"], float(b0_new["mu"]))
    assert int(b0_new["f_stride_q0"]) * fbin <= step0 * (1.0 + 1e-9)
