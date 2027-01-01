# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests for the joint (T_k/G_k + q_k) ladder re-optimisation (planner_rebalance_tg)."""
import copy
import pytest

from vernier import plan as planmod
from vernier import planner_rebalance_tg as RTG
from vernier import planner_shapes as ps


def test_n2_tg_candidates_and_plan_validity(atlas_by_id):
    """N2 TG candidates are deterministic, keep stage-0/spectra fixed, and translate to valid plans."""
    # Pick any fdmt_subcoh_zoom row with >= 2 subcoh stages
    row = next(
        r for r in atlas_by_id.values()
        if ps.canonical_shape(r.get("family")) == "fdmt_subcoh_zoom"
        and len((r.get("params") or {}).get("subcoh_stages", [])) >= 2
        and int(r["params"]["subcoh_stages"][0]["G"]) >= 4
    )
    spec = row["params"]
    c1 = RTG.n2_tg_candidates(spec)
    c2 = RTG.n2_tg_candidates(spec)
    assert [t for t, _ in c1] == [t for t, _ in c2]
    assert c1[0][0] == "orig"
    assert len(c1) >= 2

    ref_plan = ps.n2_to_plan(spec, box=ps.REF_BOX, data_layout=ps.REF_DATA_LAYOUT, alpha=0.01, validate=True)
    # Build first non-trivial G1 candidate
    tag, cand_spec = c1[1]
    assert tag.startswith("G1=")
    cand_plan = RTG.build_n2_candidate_plan(cand_spec, ref_plan, alpha=0.01)
    planmod.validate(cand_plan)
    # Stage 0 and spectra (coarse/fine) are unchanged (except fine cols if conformed)
    assert cand_plan["stages"][0]["T"] == ref_plan["stages"][0]["T"]
    assert cand_plan["stages"][0]["N"] == ref_plan["stages"][0]["N"]
    assert cand_plan["spectra"][0]["T_seg"] == ref_plan["spectra"][0]["T_seg"]
    assert cand_plan["spectra"][1]["T_seg"] == ref_plan["spectra"][1]["T_seg"]
    assert cand_plan["stages"][2]["combine"]["G"] == cand_spec["subcoh_stages"][0]["G"]


def test_n3_tg_candidates_and_coh_guard(atlas_by_id):
    """N3 TG candidates keep stage-0 fixed and reject degenerate G < 2 COH_SEGCOMB stages."""
    row = next(
        r for r in atlas_by_id.values()
        if ps.canonical_shape(r.get("family")) == "mtf"
        and len((r.get("params") or {}).get("st", [])) >= 3
    )
    par = row["params"]
    cands = RTG.n3_tg_candidates(par)
    assert cands[0][0] == "orig"
    assert len(cands) >= 3
    ref_plan = ps.n3_to_plan(par, box=ps.REF_BOX, data_layout=ps.REF_DATA_LAYOUT, alpha=0.01, validate=True)
    # Check that at least one valid candidate builds and keeps COH_SEGCOMB G >= 2
    built = 0
    for tag, pc in cands[1:]:
        pl = RTG.build_n3_candidate_plan(pc, ref_plan, alpha=0.01)
        if pl is not None:
            built += 1
            planmod.validate(pl)
            assert pl["stages"][0]["T"] == ref_plan["stages"][0]["T"]
            assert pl["spectra"][0]["T_seg"] == ref_plan["spectra"][0]["T_seg"]
    assert built >= 1


def test_scbcc_tg_candidates_valid_monotonic(atlas_by_id):
    """SC-BCC TG candidates keep Tp_d/nseg fixed and strictly monotonic m_k."""
    row = atlas_by_id["n4-cert-089"]
    par = row["params"]
    cands = RTG.scbcc_tg_candidates(par)
    assert cands[0][0] == "orig"
    assert len(cands) >= 2
    for tag, pc in cands[1:]:
        assert pc["nseg"] == par["nseg"]
        assert pc["Tp_d"] == par["Tp_d"]
        k0 = int(pc.get("k0_ss", 0))
        ms = [int(s["m"]) for s in pc["stages"][k0 + 1:]]
        assert ms == sorted(ms) and len(set(ms)) == len(ms)


def test_joint_tg_knob_gating():
    """knobs['joint_tg'] is strictly opt-in (default False) and wall-objective only."""
    from vernier import planner as PL
    assert not PL._joint_tg_enabled(None, "core_s")
    assert not PL._joint_tg_enabled({}, "core_s")
    assert not PL._joint_tg_enabled({"joint_tg": True}, "b_incl")
    assert PL._joint_tg_enabled({"joint_tg": True}, "core_s")
    assert PL._joint_tg_enabled({"joint_tg": True}, "wall_8t")
