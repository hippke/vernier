# SPDX-License-Identifier: GPL-3.0-or-later
"""Stage-wise fidelity of mtf plans against the certified N3 family design, the family-geometry translation
(knob mtf_geom=family) and the certificate hook (VERNIER_MTF_FIDELITY)."""
import copy
import os

import pytest

from vernier import mtf_fidelity as F
from vernier import plan as _plan

ROW = "sj-n3-e1500-r1-n3_k7_fex1_st5-f"      # fr_pt_hp10's atlas row


def _mtf_rows():
    import json
    out = {}
    for f in ("frontier.jsonl", "frontier_scafix.jsonl"):
        p = os.path.join(os.path.dirname(F.__file__), "data", f)
        if os.path.exists(p):
            with open(p) as fh:
                for line in fh:
                    r = json.loads(line)
                    if r.get("shape") == "mtf":
                        out[r["id"]] = r
    return out


@pytest.fixture(scope="module")
def row():
    r = _mtf_rows().get(ROW)
    if r is None or not isinstance(r.get("params"), dict) or not isinstance(r.get("plan"), dict):
        pytest.skip("hp10 mtf atlas row not in this atlas")
    return r


def test_family_geometry_hp10(row):
    g = F.family_geometry(row["params"])
    kinds = [s["kind"] for s in g["stages"]]
    assert kinds == ["s0", "fex", "sc", "sc", "sc", "sc", "sc"]
    s0, fex, sc0 = g["stages"][0], g["stages"][1], g["stages"][2]
    assert s0["nblk"] == 384 and fex["nblk"] == 652
    assert sc0["nblk"] == 132 and sc0["span"] == pytest.approx(7.62702e6, rel=1e-5)
    assert sc0["h"] == pytest.approx(57780.4, rel=1e-5)
    assert sc0["step"] == pytest.approx([4.3267e-06, 1.0644e-12, 9.6049e-19], rel=1e-4)
    assert sc0["nchild"] == 18                                  # N3 family design value
    assert g["stages"][-1]["nblk"] == 1 and g["stages"][-1]["p"] is None


def test_stored_plan_has_gap(row):
    chk = F.check(row["plan"], row["params"], x_fin=(row.get("recert") or {}).get("x_fin"))
    assert not chk["covered"]
    k2 = chk["stages"][2]
    assert "block_count" in k2["bad"] and k2["plan"]["nblk"] == 193 and k2["family"]["nblk"] == 132
    assert "coarser_f" in chk["stages"][1]["bad"]               # fex f: half-bin provider grid vs gam 3


def test_retranslate_follows_family(row):
    p = F.retranslate(row["plan"], row["params"])
    _plan.validate(p)
    fam = F.family_geometry(row["params"])["stages"]
    chk = F.check(p, row["params"], x_fin=(row.get("recert") or {}).get("x_fin"))
    for s, f in zip(chk["stages"][2:], fam[2:]):
        assert s["plan"]["nblk"] == f["nblk"]
        assert s["plan"]["step"] == pytest.approx(f["step"], rel=1e-12)
        # remaining SC differences are the executor's fine-segment grid only (T_fine = h0 / 2^m != h_F)
        assert set(s["bad"]) <= {"block_length", "span", "fine_segment", "threshold_higher"}
        assert abs(s["plan"]["h"] / f["h"] - 1.0) <= s["plan"]["seg_T"] / f["h"] + 1e-12   # <= 1 fine segment (read window)
    # non-final SC thresholds are the family's (same p, same dof 4 G)
    for s, f in zip(chk["stages"][2:-1], fam[2:-1]):
        assert s["plan"]["x"] == pytest.approx(f["x"], rel=1e-6)
    # k2 work: the old plan ran 193 blocks x 1785 children per parent
    k2 = p["stages"][2]
    w = k2["bank"]["win"]
    assert k2["N"] == 132 and (2 * w[0] + 1) * (2 * w[1] + 1) * (2 * w[2] + 1) < 300
    assert p["meta"]["mtffid"]["geom"] == "family"
    assert F.exec_signature(p) != F.exec_signature(row["plan"])


def test_certificate_adjust_modes(row, monkeypatch):
    plan = copy.deepcopy(row["plan"])
    plan.setdefault("meta", {})["atlas_id"] = ROW
    # shipped data (combined one-pass certificates): the family-geometry plan of this row is capped by row:family (35.71);
    # the stored OLD-geometry plan has no certificate -> 'report' keeps D and records the gap
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    fam = F.retranslate(plan, row["params"])
    D, rec = F.certificate_adjust(fam, 36.6)
    D_fam = F._exec_certs()[(ROW, "row:family")]["D_exec"]
    D_row0 = F._atlas_mtf_rows()[ROW]["D"]
    assert D == pytest.approx(min(D_fam, 36.6 * D_fam / D_row0)) and D_fam < 36.6 and rec["verdict"] == "gap" and rec["exec_cert_level"] == "row:family"
    # per-segment off-bin law: status of the stored certificate ('f' rows: n/a; PD rows: proven or pending)
    assert rec["exec_cert"]["per_segment"].startswith(("n/a", "proven", "pending"))
    # scaled start (D_cert below the row's D): the row-level cap transfers as the ratio D_exec / D_row
    D_row = F._atlas_mtf_rows()[ROW]["D"]
    D, rec = F.certificate_adjust(fam, 30.0)
    assert D == pytest.approx(min(30.0, 30.0 * D_fam / D_row)) and rec["cap_rel"] == pytest.approx(D_fam / D_row)
    D, rec = F.certificate_adjust(plan, 36.6)
    assert D == 36.6 and rec["exec_cert"] is None
    monkeypatch.setattr(F, "_exec_certs", lambda: {})          # no stored certificate
    D, rec = F.certificate_adjust(plan, 36.6)
    assert D == 36.6 and rec["verdict"] == "gap" and rec["exec_cert"] is None
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        F.certificate_adjust(plan, 36.6)
    sig = F.exec_signature(plan)
    # executed stage-0 law: a stored certificate that models stage 0 with the family's L0 layers does not cover this plan (its stage-0
    # lattice differs); an executed-stage-0 certificate does
    monkeypatch.setattr(F, "_exec_certs", lambda: {(ROW, sig): {"row": ROW, "sig": sig, "D_exec": 35.0,
                                                                "stage0": "family model"}})
    with pytest.raises(ValueError):
        F.certificate_adjust(plan, 36.6)
    monkeypatch.setattr(F, "_exec_certs", lambda: {(ROW, sig): {"row": ROW, "sig": sig, "D_exec": 35.0,
                                                                "stage0": "exec law split 5 (executed stage-0 law)"}})
    D, rec = F.certificate_adjust(plan, 36.6)
    assert D == 35.0 and rec["exec_cert"]["D_exec"] == 35.0
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "off")
    assert F.certificate_adjust(plan, 36.6) == (36.6, None)


R12 = os.environ.get("VERNIER_N3_FAMILY_SCRIPTS", "")   # desk-only: the N3 family certifier scripts (local.mk)


@pytest.mark.skipif(not (R12 and os.path.isdir(R12)), reason="N3 family scripts not available (VERNIER_N3_FAMILY_SCRIPTS)")
def test_port_matches_family_builder():
    import sys
    sys.path.insert(0, R12)
    import opt_mtf
    n = 0
    for r in _mtf_rows().values():
        if r.get("shape") != "mtf" or not isinstance(r.get("params"), dict):
            continue
        d = opt_mtf.build_mtf(r["params"], pset="M2")
        g = F.family_geometry(r["params"])
        if d is None:
            assert g is None
            continue
        sc = [s for s in g["stages"] if s["kind"] == "sc"]
        assert [s["nblk"] for s in sc] == [s.G for s in d.sc]
        for a, b in zip(sc, d.sc):
            assert a["step"] == pytest.approx([b.delta, b.Dfd, b.Dfdd], rel=1e-12)
        n += 1
        if n >= 25:
            break
    assert n > 0
