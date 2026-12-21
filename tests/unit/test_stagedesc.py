# SPDX-License-Identifier: GPL-3.0-or-later
"""vernier.stagedesc: derived read-only stage description (STRUCT-PHI). No plan is modified."""
import copy
import glob
import json
from pathlib import Path

from vernier import stagedesc as sd
import pytest

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
PLANS = sorted(glob.glob(str(ROOT / "tests" / "data" / "plans" / "*.plan.json")))


def test_classification_table():
    assert sd.evaluation("INCOH_TREE", "fdmt") == "shared"
    assert sd.evaluation("INCOH_DIRECT", "child_batch") == "per_template"
    assert sd.evaluation("COH_SEGCOMB", "xfft") == "shared"
    assert sd.evaluation("COH_SEGCOMB", "rec") == "per_template"
    assert sd.evaluation("COH_DIRECT", "dft") == "per_template"
    assert sd.evaluation("COH_DIRECT", "zoom") == "shared"
    assert sd.evaluation("INCOH_DIRECT", "auto") == "auto"


def test_panel_plans_read_only_and_complete():
    assert PLANS
    for p in PLANS:
        plan = json.load(open(p))
        before = copy.deepcopy(plan)
        desc = sd.describe(plan)
        assert plan == before                       # read-only
        assert len(desc) == len(plan["stages"])
        for k, d in enumerate(desc):
            assert d["merge"] in ("coherent", "incoherent", "tolerant")
            assert d["scope"] == ("full" if k == 0 else d["scope"])
            assert d["T_to"] >= d["T_from"] * (1 - 1e-12)
            assert d["cells_per_tile"] and d["cells_per_tile"] >= 1.0
            assert d["phi"] is None                 # no counters given
        assert sd.format_table(desc)


def test_phi_from_counters():
    plan = json.load(open(PLANS[0]))
    desc0 = sd.describe(plan)
    ev = [d["cells_per_tile"] * 0.5 for d in desc0]
    desc = sd.describe(plan, counters=ev)
    for d in desc:
        assert abs(d["phi"] - 0.5) < 1e-12
    t = sd.share_table(desc, [1.0] * len(desc))
    assert abs(sum(t.values()) - 1.0) < 1e-12
