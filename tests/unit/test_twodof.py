# SPDX-License-Identifier: GPL-3.0-or-later
"""Antenna 'ab' (dominant-response, 2-dof) stages in the planner path and the certificate model."""
import json

import pytest

from vernier import antenna_ab as ab
from vernier import plan as planmod
from vernier import planner_atlas as pat
from vernier import planner_shapes as ps
from vernier import twins


@pytest.fixture(autouse=True)
def _offbin_audit_mode(monkeypatch):
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery."""
    monkeypatch.setenv("VERNIER_OFFBIN", "off")


N2_SPEC = {"Ns": 8388608, "Js": 3, "spec_chirp": False, "mode": "IB_RAND", "L_tree": 6, "G_inc": 1, "L_fdd": 1,
           "M_tot": 64, "p0": 0.0016875,
           "ss_stages": [{"M": 64, "gam": 7.5, "r_fd": 2, "r_fdd": 2, "p": 2.916e-06}],
           "subcoh_stages": [{"G": 8, "P_f": 6.0, "use_xfft": True, "p": 2e-05},
                             {"G": 64, "P_f": 6.0, "use_xfft": True, "p": None}],
           "r_zoom": 3.0, "R_extra": 0}


def test_load_atlas_filters_ab_rows(tmp_path):
    rows = [{"id": "a", "params": {"Ns": 1}}, {"id": "b", "params": {"Ns": 1, "ab": {"ret0": 0.9, "ret1": 0.9}}},
            {"id": "c", "plan": {"spectra": [{"id": "coarse", "antenna": "ab"}]}}]
    p = tmp_path / "atlas.jsonl"
    p.write_text("\n".join(json.dumps(r) for r in rows) + "\n")
    assert [r["id"] for r in pat.load_atlas(str(p))] == ["a"]
    assert [r["id"] for r in pat.load_atlas(str(p), antenna_ab=True)] == ["a", "b", "c"]


def test_n2_to_plan_ab_marks_coarse_and_certifies_dof():
    base = ps.n2_to_plan(N2_SPEC, validate=True)
    spec = dict(N2_SPEC, ab={"ret0": 0.93, "ret1": 0.93})
    p = ps.n2_to_plan(spec, validate=True)
    assert planmod.check_semantics(p) == []
    coarse = [s for s in p["spectra"] if s["kind"] in ("fft_seg", "sc_a")]
    assert coarse and all(s.get("antenna") == "ab" for s in coarse)
    ids = {s["id"] for s in coarse}
    for st, sb in zip(p["stages"], base["stages"]):
        if st["spectra"] in ids:
            assert st["select"]["dof"] == 2 * int(st["N"]) == sb["select"]["dof"] // 2
            assert twins.stage_dof(st, p) == 2 * int(st["N"])
        else:
            assert st["select"]["dof"] == sb["select"]["dof"]
    assert "antenna_ab" not in base["meta"] and p["meta"]["antenna_ab"] == {"ret0": 0.93, "ret1": 0.93}
    # the default translation is untouched by the antenna 'ab' hook
    assert all("antenna" not in s for s in base["spectra"])


def test_mark_plan_idempotent_and_retained_in_range():
    p = ps.n2_to_plan(N2_SPEC, validate=False, rank_only=True)
    ids = ab.mark_plan(p)
    q = json.loads(json.dumps(p))
    assert ab.mark_plan(q) == ids and q == p
    r, rec = ab.stage_retained_bin_centre(p, 0)
    assert 0.85 < r < 1.0 and rec["segments"] >= int(p["stages"][0]["N"])
    with pytest.raises(ab.NotCertifiable):          # 'ab' stages are not certifiable
        ab.stage_retained(p, 0)
    with pytest.raises(Exception):
        bad = json.loads(json.dumps(p))
        bad["stages"][0]["select"]["dof"] = 4 * int(bad["stages"][0]["N"])
        planmod.validate(bad)


def test_shipped_twodof_rows():
    """data/frontier_twodof.jsonl: the 2-dof designs, WITHDRAWN by the executed-geometry certificate (certified = executable = False,
    record `withdrawn`); visible only with the antenna_ab knob; plans validate; the planner never certifies them."""
    base = pat.load_atlas()
    allr = pat.load_atlas(antenna_ab=True)
    extra = [r for r in allr if r["id"].endswith("-2dof") or r["id"].endswith("-2dof-sameq")]
    assert len(allr) == len(base) + len(extra) and len(extra) >= 1
    assert not any(pat.row_uses_antenna_ab(r) for r in base)
    for r in extra:
        assert pat.row_uses_antenna_ab(r) and r["family"] == "N2"
        assert r["certified"] is False and r["executable"] is False and "cert" not in r
        assert r["withdrawn"]["tag"].startswith("stage-segment audit") and r["withdrawn"]["certified_was"] is True
        planmod.validate(r["plan"])
        assert any(s.get("antenna") == "ab" for s in r["plan"]["spectra"])


def test_ab_plan_certification_fails_closed():
    """The certificate model refuses a plan with antenna 'ab' stages (no sound stage factor)."""
    from pathlib import Path
    data = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"
    d = next(x for x in json.loads(data.read_text()) if x["family"] == "N1" and "idx=7" in x["plan"]["meta"]["name"])
    plan = json.loads(json.dumps(d["plan"]))
    sps = [sp for sp in plan["spectra"] if sp["kind"] in ("fft_seg", "sc_a") and sp.get("emit", "power") == "power"]
    assert sps
    for sp in sps:
        sp["antenna"] = "ab"
    twins.ladder_model(json.loads(json.dumps(d["plan"])))       # the per-detector design builds its model
    with pytest.raises(ab.NotCertifiable):
        twins.ladder_model(plan)
