# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner option rank="measured": calibrated measured-depth model, default path unchanged, certificate kept."""
import copy
import json
import math
import warnings

import pytest

from vernier import cert as certmod
from vernier import depth_model as DM
from vernier import plan as planmod
from vernier import planner
from vernier import planner_shapes as S

B_LOW = 10 ** -3.0 * 3600.0   # 3.6 core-s: paper-M2 picks an N2 ladder, azf_zoom and ss_chain are also feasible


def _strip_measured(doc):
    d = copy.deepcopy(doc)
    (d.get("meta") or {}).pop("measured_depth", None)
    return d


def test_calibration_file_and_model():
    cal = DM.load_calibration()
    assert cal["schema"] == "vernier-depth-calibration/1" and cal["version"] == "measrank-1"
    assert set(cal["_shape_family"]) == {"azf_zoom", "fdmt_subcoh_zoom", "ss_chain", "mtf", "sc_bcc"}
    f = cal["families"]["N2"]
    lo, hi = f["D_range"]
    d = 0.5 * (lo + hi)
    p = DM.predict("fdmt_subcoh_zoom", d)
    assert p["calibrated"] and not p["extrapolated"]
    assert p["D90_pred"] == pytest.approx(d * math.exp(f["a"] + cal["b"] * math.log(d)), rel=1e-12)
    # The fitted ratios reproduce the measured medians to the model scatter (3 %)
    for fam in cal["families"].values():
        r_mid = DM.predict(fam["shapes"][0], math.sqrt(fam["D_range"][0] * fam["D_range"][1]))["ratio"]
        assert abs(math.log(r_mid / fam["ratio_median"])) < 0.06


def test_clamp_and_uncalibrated():
    cal = DM.load_calibration()
    lo, hi = cal["families"]["ss"]["D_range"]
    below = DM.predict("ss_chain", lo / 4)
    at_lo = DM.predict("ss_chain", lo)
    assert below["extrapolated"] and below["ratio"] == pytest.approx(at_lo["ratio"], rel=1e-12)
    assert DM.predict("ss_chain", hi * 2)["extrapolated"]
    for sh in ("h", "coherent_prefix", "delta_tracked", "unknown_shape"):
        p = DM.predict(sh, 12.0)
        assert not p["calibrated"] and p["ratio"] == 1.0 and p["D90_pred"] == 12.0
    # Within a family the ranking is monotone in D_cert (common slope b > -1)
    assert cal["b"] > -1.0
    ds = [3.3, 5.0, 8.0, 13.0, 29.0]
    preds = [DM.predict("fdmt_subcoh_zoom", d)["D90_pred"] for d in ds]
    assert preds == sorted(preds)


def test_rank_validation():
    with pytest.raises(ValueError, match="unsupported rank"):
        DM.check_rank("d90")
    with pytest.raises(ValueError, match="unsupported rank"):
        planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, B_LOW, objective="core_s", rank="d90")


def test_default_rank_has_no_measured_block():
    p, c, r = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, B_LOW, objective="core_s")
    assert "measured_depth" not in (p.get("meta") or {})
    assert "measured_depth" not in (c.get("meta") or {})
    assert "measured_depth" not in r and "D90_pred" not in r["leaderboard"][0]


def test_measured_rank_keeps_certificate():
    p0, c0, r0 = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, B_LOW, objective="core_s")
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DM.MeasuredDepthWarning)
        p1, c1, r1 = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, B_LOW, objective="core_s", rank="measured")
    # the measured rank may pick another design than the certified rank (N2 law v5: at 3.6 core-s the N2 ladder certifies
    # 3.56 < ss_chain 4.09 but is predicted deeper); either way the pick carries the certificate of ITS plan, stating its
    # own D_cert, and an identical design gets the identical certificate
    assert certmod.check_against_plan(c1, p1) == []
    assert c1["power"]["D_P"] == pytest.approx(r1["D_cert"], abs=1e-9)
    same = planmod.sha256(_strip_measured(p1)) == planmod.sha256(p0)
    if same:
        assert c1["power"]["D_P"] == c0["power"]["D_P"] and r1["D_cert"] == r0["D_cert"]
    md = r1["measured_depth"]
    assert md["calibration"] == "measrank-1" and bool(md["same_as_certified_pick"]) == same
    assert md["D90_pred"] == pytest.approx(DM.predict(r1["shape"], r1["D_cert"])["D90_pred"], rel=1e-5)
    assert p1["meta"]["measured_depth"]["D90_pred"] == md["D90_pred"] == c1["meta"]["measured_depth"]["D90_pred"]
    assert all("D90_pred" in e for e in r1["leaderboard"])


def test_measured_rank_can_change_family(monkeypatch):
    """With a calibration that gives azf_zoom a large ratio, the measured ranking picks the lower-D_cert azf design;
    its certificate is the azf design's own and validates; an extrapolated winner warns."""
    cal = copy.deepcopy(DM.load_calibration())
    cal["families"]["azf"]["a"] = 2.0
    monkeypatch.setattr(DM, "load_calibration", lambda path=None: cal)
    p0, c0, r0 = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, B_LOW, objective="core_s")
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        p1, c1, r1 = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, B_LOW, objective="core_s", rank="measured")
    assert r0["shape"] != "azf_zoom" and r1["shape"] == "azf_zoom"
    assert r1["D_cert"] < r0["D_cert"] and r1["cost_cert"] <= B_LOW * (1 + 1e-9)
    assert certmod.check_against_plan(c1, p1) == []
    md = r1["measured_depth"]
    assert not md["same_as_certified_pick"] and md["certified_pick"]["shape"] == r0["shape"]
    assert md["certified_pick"]["D_cert"] == pytest.approx(r0["D_cert"])
    if md["extrapolated"]:
        assert any(issubclass(x.category, DM.MeasuredDepthWarning) for x in w)


def test_plan_search_rank_measured():
    import vernier
    assert vernier.MeasuredDepthWarning is DM.MeasuredDepthWarning
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=11)
    target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 200.5), age_yr=330.0, name="TestCasA")
    d0 = vernier.plan_search(target, data, budget="1 core-s", time_limit_s=10.0)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DM.MeasuredDepthWarning)
        d1 = vernier.plan_search(target, data, budget="1 core-s", time_limit_s=10.0, rank="measured")
    assert d0.predicted_d90 is None
    assert d1.certified and d1.depth == pytest.approx(d1.report["measured_depth"]["D_cert"])
    assert d1.predicted_d90 == pytest.approx(DM.predict(d1.shape, d1.depth)["D90_pred"], rel=1e-5)
    assert d1.raw_cert["meta"]["measured_depth"]["calibration"] == "measrank-1"
    with pytest.raises(ValueError, match="unsupported rank"):
        vernier.plan_search(target, data, budget="1 core-s", time_limit_s=10.0, rank="bogus")
