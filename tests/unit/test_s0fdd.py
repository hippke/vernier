# SPDX-License-Identifier: GPL-3.0-or-later
"""Executed stage-0 law of mtf plans (offline certification tool s0_exec_law) and the stage-0 coverage verdict
(vernier.mtf_fidelity.s0_lattice_verdict)."""
import copy
import json
import os
import sys

import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "python"))
from vernier import mtf_fidelity as F  # noqa: E402

R12 = os.environ.get("VERNIER_N3_FAMILY_SCRIPTS", "")   # desk-only: the N3 family certifier scripts (local.mk)
need_r12 = pytest.mark.skipif(not (R12 and os.path.isdir(R12)), reason="N3 family scripts not available (VERNIER_N3_FAMILY_SCRIPTS)")
ROW = "sj-n3-e1500-r1-n3_k7_fex1_st5-f"          # hp10 figure row: L0 24, M_s 1, family CS table all zero


def _row(rid=ROW):
    for f in ("frontier.jsonl", "frontier_scafix.jsonl"):
        p = os.path.join(ROOT, "python", "vernier", "data", f)
        for line in open(p):
            r = json.loads(line)
            if r.get("id") == rid:
                return r
    pytest.skip(f"row {rid} not in the atlas")


ROW_R1 = "n3-cert-016"                             # G_inc 1, S_sub 1, L0 156, M_s 1, family CS table all zero


@need_r12
def test_patch_with_family_lattice_is_identity_where_strips_agree():
    """G_inc 1, S_sub 1: the executor's strips are the family's; fed the family lattice the patch is the identity."""
    import cert_n3_joint as J
    X = pytest.importorskip("s0_exec_law", reason="offline stage-0 certifier (tools/) is not part of the package tree")
    r = _row(ROW_R1)
    d = J.opt_mtf.build_mtf(r["params"], pset="M2")
    s0 = d.s0_mc
    assert s0.G_inc == 1 and s0.S_sub == 1
    ref = copy.deepcopy({k: v for k, v in s0.__dict__.items() if k != "_qg"})
    lat = dict(s_eff=s0.Dfdd, Ms=s0.M_s, m_int={m: s0.cs_m_ints[m] for m in s0.cs_m_ints}, L_tree=s0.L_tree,
               G_inc=s0.G_inc)
    X.patch_stage0(s0, lat)
    for k in ("Dfdd", "Dfdd_sub", "Y", "zeta", "delta_eff", "M_s", "R_cs"):
        assert getattr(s0, k) == pytest.approx(ref[k], rel=1e-14, abs=0), k
    assert np.allclose(s0.q_res_hb, ref["q_res_hb"], rtol=1e-14, atol=0)
    assert np.allclose(s0.e_grp_hb, ref["e_grp_hb"], rtol=0, atol=0)        # G_inc 1: tau = 0
    assert s0.cs_m_ints == ref["cs_m_ints"]
    a, _ = s0.get_effective_residuals()
    b, _ = J.opt_mtf.build_mtf(r["params"], pset="M2").s0_mc.get_effective_residuals()
    assert np.allclose(a, b, rtol=0, atol=1e-12)


@need_r12
def test_family_law_equals_exec_law_of_coarse_plain_trees():
    """R1: family CS table all zero (and strips agree) -> the family's residual cases are the exec law of Ms = 0 at the
    coarse step with case split R_cs (same residual rows, same pads, same leaf step)."""
    import cert_n3_joint as J
    X = pytest.importorskip("s0_exec_law", reason="offline stage-0 certifier (tools/) is not part of the package tree")
    r = _row(ROW_R1)
    fam = J.opt_mtf.build_mtf(r["params"], pset="M2").s0_mc
    assert not any(fam.cs_m_ints.values()) and fam.M_s == 1
    ex = J.opt_mtf.build_mtf(r["params"], pset="M2").s0_mc
    X.patch_stage0(ex, dict(s_eff=fam.Dfdd_sub, Ms=0, m_int={0: 0}, L_tree=fam.L_tree, G_inc=fam.G_inc), split=fam.R_cs)
    a, _ = fam.get_effective_residuals()
    b, _ = ex.get_effective_residuals()
    assert a.shape == b.shape and np.allclose(a, b, rtol=0, atol=1e-12)
    assert np.allclose(fam.q_res_hb, ex.q_res_hb, rtol=1e-12, atol=0)
    for k in ("Dfdd", "Dfdd_sub", "Y"):
        assert getattr(ex, k) == pytest.approx(getattr(fam, k), rel=1e-12), k


@need_r12
def test_leaf_collapse_and_strip_terms():
    """hp10 (G_inc 3, S_sub 2): executor leaf term -d Dfd tau / delta in every residual row, pad Dfd / 2 |tau|, Y from
    the executor's M_tree - 1 strip."""
    import cert_n3_joint as J
    X = pytest.importorskip("s0_exec_law", reason="offline stage-0 certifier (tools/) is not part of the package tree")
    r = _row()
    s0 = J.opt_mtf.build_mtf(r["params"], pset="M2").s0_mc
    fam_rows, _ = s0.get_effective_residuals()
    Y_fam = s0.Y
    X.patch_stage0(s0, dict(s_eff=s0.Dfdd, Ms=s0.M_s, m_int={m: s0.cs_m_ints[m] for m in s0.cs_m_ints},
                            L_tree=s0.L_tree, G_inc=s0.G_inc))
    rows, _ = s0.get_effective_residuals()
    d0 = np.arange(rows.shape[0]) % s0.M_tree
    assert np.allclose(rows - fam_rows, -d0[:, None] * (s0.Dfd * s0.tau_s / s0.delta)[None, :], rtol=0, atol=1e-12)
    assert np.allclose(s0.e_grp_hb, 0.5 * s0.Dfd * np.abs(s0.tau_s) / s0.delta)
    assert s0.Y > Y_fam and s0.Dc_strip_exec == pytest.approx((s0.M_tree - 1) * s0.Dfd)


@need_r12
def test_exec_lattice_of_stored_plan_and_verdicts():
    X = pytest.importorskip("s0_exec_law", reason="offline stage-0 certifier (tools/) is not part of the package tree")
    import s0_variant as V
    r = _row()
    lat = X.exec_lattice(r["plan"])
    assert lat["active"] and lat["Ms"] == 1 and lat["m_int"] == {-1: -1, 0: 0, 1: 1}
    fam = F.family_geometry(r["params"])["stages"][0]
    assert fam["m_int"] == [0, 0, 0] and fam["L_sub"] == 8
    g0 = F.plan_geometry(r["plan"])[0]
    assert F.s0_lattice_verdict(g0, fam)[0] is False                      # native lattice: 3.9x coarser, other CS
    p8 = V.stage0_variant(r["plan"], 8)
    ok, why = F.s0_lattice_verdict(F.plan_geometry(p8)[0], fam)
    assert not ok and "strips" in why                                     # hp10 has G_inc 3 / S_sub 2: never covered
    r1 = _row(ROW_R1)
    f1 = F.family_geometry(r1["params"])["stages"][0]
    ok, why = F.s0_lattice_verdict(F.plan_geometry(V.stage0_variant(r1["plan"], f1["L_sub"]))[0], f1)
    assert ok and why == "R1"
    p6 = V.stage0_variant(r["plan"], 6)
    assert F.s0_lattice_verdict(F.plan_geometry(p6)[0], fam)[0] is False   # not the family law (exec cert needed)
    lat8 = X.exec_lattice(p8)
    assert lat8["Ms"] == 0 and lat8["s_eff"] == pytest.approx(F.FDDMAX / 8, rel=1e-12)


def test_split_rejects_even():
    import types
    X = pytest.importorskip("s0_exec_law", reason="offline stage-0 certifier (tools/) is not part of the package tree")
    with pytest.raises(ValueError):
        X.patch_stage0(types.SimpleNamespace(L_tree=7, G_inc=3), dict(s_eff=1.0, Ms=0, m_int={0: 0}, L_tree=7, G_inc=3),
                       split=2)


def test_certificate_adjust_s0_row_cap(monkeypatch):
    r = _row()
    plan = copy.deepcopy(r["plan"])
    plan.setdefault("meta", {})["atlas_id"] = ROW
    key = F.s0_lattice_key(plan)
    assert key.startswith("L7G3Ms1:")
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    monkeypatch.setattr(F, "_exec_certs", lambda: {})
    monkeypatch.setattr(F, "_s0_rows", lambda: {(ROW, key): {"row": ROW, "lattice_key": key, "D_s0": 36.0, "split": 5}})
    D, rec = F.certificate_adjust(plan, 36.6)
    assert D == 36.0 and rec["s0_cert"]["D_s0"] == 36.0
    monkeypatch.setattr(F, "_s0_rows", lambda: {})
    D, rec = F.certificate_adjust(plan, 36.6)
    assert D == 36.6 and rec["s0_cert"] is None


def test_conform_stage0_family_mode_keeps_r1_after_conform_plan():
    from vernier import planner_shapes as ps, plan as _plan
    r = _row(ROW_R1)
    p = F.retranslate(r["plan"], r["params"])
    q = copy.deepcopy(p)
    rec = F.conform_stage0(q, r["params"], "family")
    assert rec and rec["L_sub"] == 52
    ps.conform_plan(q, alpha=0.01, size_final=True)
    _plan.validate(q)
    st = q["stages"][0]
    assert st["combine"]["tree"]["Ms"] == 0 and st["bank"]["step"][2] == pytest.approx(F.FDDMAX / 52, rel=1e-12)
    chk = F.check(q, r["params"], x_fin=r["recert"]["x_fin"])
    assert not any(g.startswith("k0:") for g in chk["gaps"]), chk["gaps"]
    assert F.s0_lattice_verdict(F.plan_geometry(q)[0], chk["family"]["stages"][0]) == (True, "R1")
    assert any(g.startswith("k0:") for g in F.check(p, r["params"], x_fin=r["recert"]["x_fin"])["gaps"])
    assert F.conform_stage0(copy.deepcopy(p), r["params"], "native") is None
    with ps.mtf_s0_set("family"):
        assert ps.mtf_s0_mode() == "family"
    assert ps.mtf_s0_mode() == "native"
