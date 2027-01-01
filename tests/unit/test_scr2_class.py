# SPDX-License-Identifier: GPL-3.0-or-later
"""The 'per-detector sc_R = 2 pool class' that detected ~nothing in the injection campaign (unify-0370 0/282,
unify-0388 1/205, sj-n3-e1500-r0-n3_k6_fex1_st4 1/10 at D_cert) was the atlas rows' raw design templates, run as-is by
the campaign harness (recheck.py pool: row['plan'] + tile fit only). The planner conforms each template before it
certifies it, and the row's certificate belongs to the conformed plan. These tests pin (a) what conformance changes for
the three rows, (b) that the stored certificates are not the templates' and (c) the fail-closed guard that refuses a
raw template in measured-only runs and in the injection harness's slice derivation."""
import copy
import json
import os
import sys

import pytest

from vernier import plan as P, planner_adapters as A, planner_atlas as AT, planner_shapes as S

ROWS = ("unify-0370", "unify-0388", "sj-n3-e1500-r0-n3_k6_fex1_st4")


def _raw_row(rid):
    with open(AT.default_atlas_path()) as f:
        for line in f:
            if rid in line:
                r = json.loads(line)
                if r.get("id") == rid:
                    return r
    raise KeyError(rid)


def _conformed(row):
    p, *_ = A.AtlasShapeAdapter(row["shape"])._plan_from_row(copy.deepcopy(row), S.REF_BOX, S.REF_DATA_LAYOUT,
                                                             "paper-V2", "b_incl", 1e20, validate=True)
    return p


@pytest.mark.parametrize("rid", ROWS)
def test_template_is_not_the_certified_plan(rid):
    r = _raw_row(rid)
    tpl = r["plan"]
    assert AT.atlas_template_row(tpl) == rid
    c = r.get("cert")
    assert not isinstance(c, dict) or c.get("plan_sha256") != P.sha256(tpl)


@pytest.mark.slow
def test_ss_chain_template_stage0_unresolved_conformed_resolved():
    r = _raw_row("unify-0370")
    tpl = r["plan"]
    sp = {s["id"]: s for s in tpl["spectra"]}["coarse"]
    assert sp["kind"] == "sc_a" and sp["sc_R"] == 2 and sp["cols"]["fd"] == 2
    assert S.stage0_resolution(tpl) < 2e-3                  # 2 provider columns per tile instead of the drift lattice
    p = _conformed(r)
    assert S.stage0_resolution(p) >= 1.0
    st0, sp = p["stages"][0], {s["id"]: s for s in p["spectra"]}["coarse"]
    assert sp["sc_R"] == 0
    f_bin = 1.0 / (2.0 * sp["T_seg"])
    assert st0["bank"]["step"][1] == pytest.approx(f_bin / ((st0["N"] - 1) * sp["T_seg"]), rel=1e-12)
    assert AT.atlas_template_row(p) is None
    from vernier import _atlas
    e = next(x for x in _atlas.atlas(certified_only=False) if x.id == "unify-0370")
    d = e.to_design()                                       # the planner's reference-box plan of the row
    assert d.certificate is not None                        # stored certificate = the conformed plan's hash
    assert S.stage0_resolution(d.raw_plan) >= 1.0 and AT.atlas_template_row(d.raw_plan) is None


@pytest.mark.slow
def test_ss_chain_js20_template_unresolved():
    tpl = _raw_row("unify-0388")["plan"]
    assert {s["id"]: s for s in tpl["spectra"]}["coarse"]["cols"]["fd"] == 20
    assert S.stage0_resolution(tpl) < S.RESOLUTION_MIN
    assert S.stage0_resolution(_conformed(_raw_row("unify-0388"))) >= 1.0


@pytest.mark.slow
def test_mtf_template_lacks_dechirp_cell_and_windows():
    r = _raw_row("sj-n3-e1500-r0-n3_k6_fex1_st4")
    tpl = r["plan"]
    p = _conformed(r)
    assert "dfd" not in tpl["prep"]["tile"]                 # template: one fd cell = the whole rect fd range
    assert float(p["prep"]["tile"]["dfd"]) < 0.05 * S.box_fd_span(S._normalize_box(p["box"]))
    w_t, w_c = tpl["stages"][1]["bank"]["win"], p["stages"][1]["bank"]["win"]
    assert all(c >= t for t, c in zip(w_t, w_c)) and w_c != w_t
    assert float(p["stages"][-1]["select"]["x"]) > float(tpl["stages"][-1]["select"]["x"])   # 106.5 vs 97.8


def test_refuse_atlas_template(monkeypatch):
    tpl = _raw_row("unify-0370")["plan"]
    with pytest.raises(ValueError, match="design template of atlas row 'unify-0370'"):
        AT.refuse_atlas_template(tpl, "test")
    q = copy.deepcopy(tpl)
    q["meta"]["note"] = "edited"
    assert AT.atlas_template_row(q) is None                 # any change of the plan is not the template
    AT.refuse_atlas_template(q, "test")
    monkeypatch.setenv("VERNIER_ALLOW_ATLAS_TEMPLATE", "1")
    AT.refuse_atlas_template(tpl, "test")


def test_run_refuses_template_measured_only(tmp_path):
    from vernier import run as R
    tpl = _raw_row("unify-0370")["plan"]
    with pytest.raises(ValueError, match="design template"):
        R.run(tpl, None, uncertified=True, mock=True, out_dir=str(tmp_path / "o"))
