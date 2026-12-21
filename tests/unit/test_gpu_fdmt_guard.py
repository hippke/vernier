# SPDX-License-Identifier: GPL-3.0-or-later
"""Verify that GPU eligibility is enabled for panel plans with INCOH_TREE or multi-segment
INCOH_DIRECT stages are eligible for the whole-tile GPU executor on GPU=1 builds, and ineligible on GPU=0 builds."""
import json
from pathlib import Path

import pytest

from vernier import lowlevel

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
PLANS = sorted((ROOT / "tests/data/plans").glob("*.plan.json"))


def _has_tree_or_multiseg_incoh(doc):
    for st in doc["stages"]:
        kind = st["combine"]["kind"] if isinstance(st.get("combine"), dict) else st.get("combine")
        n = int(st.get("N", 1) or 1)
        if kind == "INCOH_TREE" or (kind == "INCOH_DIRECT" and n > 1):
            return True
    return False


def test_panel_has_tree_and_multiseg_incoh_plans():
    docs = {p.name: json.loads(p.read_text()) for p in PLANS}
    assert any(_has_tree_or_multiseg_incoh(d) for d in docs.values()), "panel must contain tree / multi-segment designs"


@pytest.mark.parametrize("plan_path", PLANS, ids=lambda p: p.name.split(".")[0])
def test_whole_tile_gpu_accepts_fdmtfix_panel_plans(plan_path):
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_plan_eligible"):
        pytest.skip("library without the GPU executor entry points")
    doc = json.loads(plan_path.read_text())
    cp = lowlevel.Plan(ll, json.dumps(doc).encode() if not isinstance(doc, bytes) else doc)
    elig = int(ll.lib.vn_gpu_plan_eligible(cp.ptr))
    has_gpu = bool(hasattr(ll.lib, "vn_gpu_available") and ll.lib.vn_gpu_available())
    if not has_gpu:
        assert elig == 0   # GPU=0 build or no device: never eligible
    elif _has_tree_or_multiseg_incoh(doc):
        assert elig == 1, f"expected GPU eligibility for {plan_path.name}"
