# SPDX-License-Identifier: GPL-3.0-or-later
"""Own-key guard: R15 / R9_FDMT plans are certified as executed only through an entry for their OWN executed key.

* every certified R15 / R9_FDMT atlas row except the two zoom-stage rows (unify-0295 / unify-0018: law not modelled)
  has an entry for its stored plan's executed key, and certificate_adjust returns min(D, cap) 'proven';
* a plan whose executed geometry differs (child step, stage-0 threshold, block times) is flagged 'transfer unproven'
  (best effort, never above the row's cap) and REFUSED in enforce mode;
* a row without entries is 'unproven' in report mode (D kept) and refused in enforce mode;
* N2 plans keep the N2 executed stage-0 law path (pr_fidelity does not apply)."""
import copy
import json
import os

import pytest

from vernier import n2_fidelity as N2F
from vernier import pr_fidelity as PRF

ATLAS = os.path.join(os.path.dirname(PRF.__file__), "data", "frontier.jsonl")
ZOOM_ROWS = {"unify-0295", "unify-0018"}


def _rows():
    out = []
    for line in open(ATLAS):
        r = json.loads(line)
        if r.get("certified") and str(r.get("family") or "").startswith(("R15:", "R9:")):
            out.append(r)
    return out


@pytest.fixture(autouse=True)
def _report_mode(monkeypatch):
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")


def test_every_row_has_entry_for_own_key():
    rows = _rows()
    assert len(rows) == 51
    for r in rows:
        D, rec = N2F.certificate_adjust(r["plan"], r["D"], d_start=r["D"])
        assert rec is not None and PRF.applies(r["plan"]), r["id"]
        if r["id"] in ZOOM_ROWS:
            assert rec["verdict"].startswith("unproven"), r["id"]
            assert D == r["D"]
            continue
        assert rec["transfer"] == "proven", (r["id"], rec["verdict"])
        assert D <= r["D"] + 1e-12
        assert abs(D - min(r["D"], rec["D_cap"])) < 1e-12


def _moved(plan, how):
    p = copy.deepcopy(plan)
    if how == "child_step":
        p["stages"][1]["bank"]["step"][0] *= 1.5
    elif how == "threshold":
        p["stages"][0]["select"]["x"] *= 0.98
    elif how == "window":
        w0, w1 = p["data"]["window_gps"]
        d = 0.5 * (w1 - w0) - 0.25 * p["data"]["T_read"]      # the read span meets the window edge: other segments
        p["data"]["window_gps"] = [w0 + d, w1 + d]
    return p


@pytest.mark.parametrize("how", ["child_step", "threshold", "window"])
def test_other_executed_key_flagged_and_refused(how, monkeypatch):
    r = next(x for x in _rows() if x["id"] == "unify-0360")
    p = _moved(r["plan"], how)
    assert PRF.exec_key(p) != PRF.exec_key(r["plan"]), how
    D, rec = N2F.certificate_adjust(p, r["D"], d_start=r["D"])
    assert rec["transfer"].startswith("unproven"), rec
    e = [x for x in PRF._rows_by_row()["unify-0360"]][0]
    assert D <= e["D_cap"] + 1e-12
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        N2F.certificate_adjust(p, r["D"], d_start=r["D"])


def test_no_entry_unproven_and_refused(monkeypatch):
    r = next(x for x in _rows() if x["id"] == "unify-0295")
    D, rec = N2F.certificate_adjust(r["plan"], r["D"])
    assert D == r["D"] and rec["verdict"].startswith("unproven")
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        N2F.certificate_adjust(r["plan"], r["D"])


def test_pick_rows_values():
    """the two sweep picks (core_s_fig h-3.5 / h-0.5) run plans with the atlas rows' executed keys."""
    e = {x["row"]: x for x in PRF._rows().values()}
    assert abs(e["unify-0296"]["D_cap_base"] - 1.4473077) < 1e-6
    assert abs(e["unify-0360"]["D_cap_base"] - 14.4590159) < 1e-6


def test_n2_plans_keep_s0fdd2_path():
    for line in open(ATLAS):
        r = json.loads(line)
        if r.get("family") == "N2" and r.get("certified"):
            assert not PRF.applies(r["plan"])
            break


def test_proven_rows_not_flagged_at_stages_ge1(monkeypatch):
    """the N2-family 'unproven at stages >= 1' verdict does not apply to R15 / R9_FDMT plans: their
    entries certify the executed child stages too; a proven row is accepted in enforce mode."""
    r = next(x for x in _rows() if x["id"] == "unify-0360")
    D, rec = N2F.certificate_adjust(r["plan"], r["D"], d_start=r["D"])
    assert rec["transfer"] == "proven" and "stages_ge1" not in rec
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    D2, rec2 = N2F.certificate_adjust(r["plan"], r["D"], d_start=r["D"])
    assert D2 == D and rec2["transfer"] == "proven"
