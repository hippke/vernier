# SPDX-License-Identifier: GPL-3.0-or-later
"""The plan the planner builds for an mtf atlas row (atlas path, reference box) must carry an
executed-geometry certificate of ITS OWN exec_signature (data/mtf_exec_cert.jsonl: plan-level entry, or the row-level
entry of the plan the row certificate certified). Fails when a planner change makes the atlas-path plan differ from the
certified one (the certificate would then only be a best-effort, 'unproven' transfer)."""
import json
import os
import sys

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))

ROWS = ["n3-cert-006",            # option-1 row (planner plan certified directly)
        "n3-cert-027-f",          # pf_hp40 source row, antenna 'f'
        "unify-0683"]             # row whose planner plan equals the certified row plan


def _row(rid):
    for f in ("frontier.jsonl", "frontier_scafix.jsonl"):
        for line in open(os.path.join(ROOT, "python", "vernier", "data", f)):
            r = json.loads(line)
            if r.get("id") == rid:
                return r
    pytest.skip(f"row {rid} not in the atlas")


@pytest.mark.parametrize("rid", ROWS)
def test_atlas_path_mtf_plan_is_certified(rid, monkeypatch):
    from vernier import planner_adapters as PA, planner_shapes as S, prices as P, mtf_fidelity as MF, retained
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    r = _row(rid)
    row = {k: v for k, v in r.items() if k != "cert"}
    with retained.use((r.get("recert") or {}).get("law") or "linear/1"):
        ev = PA.AtlasShapeAdapter("mtf").evaluate({"atlas_row": row}, 1e40, S.ATLAS_BOX, S.REF_DATA_LAYOUT,
                                                  P.resolve_table("paper-V2"), objective="b_incl",
                                                  max_ram_bytes=int(59 * (1 << 30)))
    plan = ev["plan"]
    plan.setdefault("meta", {})["atlas_id"] = rid
    sig = MF.exec_signature(plan)
    geom = ((plan.get("meta") or {}).get("mtffid") or {}).get("geom") or "plan"
    assert (rid, sig) in MF._exec_certs() or MF._row_cert_signature(rid, geom) == sig \
        or MF._transfer_entry(rid, plan)[0] is not None, \
        f"atlas-path plan of {rid} (sig {sig}) has no executed-geometry certificate of its own signature"
    D, rec = MF.certificate_adjust(plan, 100.0, win=1.0, d_start=100.0)   # enforce: raises on an unproven transfer
    assert rec is None or rec.get("verdict") == "covered" or str(rec.get("transfer", "")).startswith("proven")
