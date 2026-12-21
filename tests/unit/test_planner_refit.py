# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests for re-fitting after tile fitting (re-sizing caps & final threshold after RAM tile fitting) and
full planner-certificate checking in tools/atlas_recert.py."""
import copy
import importlib.util
import json
from pathlib import Path

import pytest

from vernier import lean_record as LR, plan as P, planner_adapters as pa, planner_shapes as ps, prices

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "python" / "vernier" / "data" / "frontier.jsonl"
REF_RAM = 59 * (1 << 30)


def _atlas_by_id():
    with open(ATLAS) as f:
        return {r["id"]: r for r in (json.loads(l) for l in f if l.strip())}


@pytest.mark.parametrize("rid", [
    "unify-0393",                  # cap Markov (ss_chain)
    "u2-phase2-0235",              # cap Markov (mtf)
    "unify-0116",                  # final-stage size bound (h, was 0.01704 > alpha)
    "sj-n4-e1900-r1-n4_k5_k0_0",   # cap Markov (sc_bcc)
])
def test_fitted_plan_resizes_caps_and_final_threshold_and_certifies(rid):
    """After RAM tile fitting, caps and final threshold are re-sized so the fitted plan certifies
    with size <= alpha and a valid supported Lean record."""
    rows = _atlas_by_id()
    row = copy.deepcopy(rows[rid])
    row["certified"] = True
    tab = prices.resolve_table("paper-V2")
    ad = pa.AtlasShapeAdapter(row["shape"])
    ev = ad.evaluate({"atlas_row": row}, 1e40, ps.REF_BOX, ps.REF_DATA_LAYOUT, tab,
                     objective="b_incl", alpha=0.01, p_det=0.9, max_ram_bytes=REF_RAM)
    assert ev and ev["feas"] and ev["ram_ok"]
    D, c, cd = ad.certify({"atlas_row": row}, ev["plan"], ps.REF_BOX, ps.REF_DATA_LAYOUT, tab, objective="b_incl")
    assert float(cd["size"]["total"]["hi"]) <= 0.01
    li = cd["meta"]["lean_inputs"]
    assert "unsupported" not in li, li
    x = LR.size_terms_exact(li, cd["alpha"])
    assert x["ok"], (rid, float(x["total"]))


def test_unfitted_plan_untouched_by_fit_tile_to_ram():
    """Plans that already fit max_ram_bytes must stay bit-identical (plan SHA-256 unchanged)."""
    rows = _atlas_by_id()
    row = copy.deepcopy(rows["unify-0249"])
    pl = copy.deepcopy(row["plan"])
    ps.conform_columns(pl)
    ram0 = ps.estimate_ram_bytes(pl)
    assert ram0 < REF_RAM
    sha0 = P.sha256(pl)
    ram1 = ps.fit_tile_to_ram(pl, REF_RAM)
    assert ram1 == ram0
    assert P.sha256(pl) == sha0


def test_atlas_recert_refuses_rows_without_planner_cert_or_lean_record():
    """tools/atlas_recert.recert_row must run the full planner certificate + Lean record check
    (not only evaluate() feasibility), refusing F2 rows like ss-cohpref-e2200."""
    ar_path = ROOT / "tools" / "atlas_recert.py"
    if not ar_path.is_file():
        pytest.skip("tools/atlas_recert.py not in this tree")
    spec = importlib.util.spec_from_file_location("atlas_recert", ar_path)
    ar = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ar)
    rows = _atlas_by_id()
    row = copy.deepcopy(rows["ss-cohpref-e2200"])
    row["certified"] = True
    row.pop("uncertified_reason", None)
    res = ar.recert_row(row, REF_RAM)
    assert res.get("fail"), "expected atlas_recert to refuse F2 row ss-cohpref-e2200"
    assert "Lean" in res["fail"] or "bank" in res["fail"] or "certify" in res["fail"]
