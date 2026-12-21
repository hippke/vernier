# SPDX-License-Identifier: GPL-3.0-or-later
"""Cost-model counts (price_counts): the planner's survivor model and the certificate inputs are not touched,
the legacy count path is reproduced by count_mode="pricewm", and the count laws stay inside their bounds."""
import copy
import json
from pathlib import Path

import pytest

from vernier import planner_shapes as S, price_counts as PC, price_rows as PR, prices as P, twins_survivor as TS

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
PLANS = sorted((ROOT / "tests/data/plans").glob("*.plan.json"))[:6]
ROWS_PATH = ROOT / "python/vernier/data/prices/rows-ref-r20.json"


@pytest.fixture(scope="module")
def rows():
    return json.loads(ROWS_PATH.read_text())


@pytest.mark.parametrize("path", PLANS, ids=[p.name.split(".")[0] for p in PLANS])
def test_planner_model_and_cert_inputs_untouched(path, rows):
    """plan_counts must not change the plan, estimate_plan_units, survivor_bounds or the global RHO2_SCALE."""
    plan = json.loads(path.read_text())
    ref_plan = copy.deepcopy(plan)
    est0 = S.estimate_plan_units(plan)
    sb0 = S.survivor_bounds(plan, mode="correlated")
    g0 = dict(TS.RHO2_SCALE)
    PC.plan_counts(plan, rows=rows["rows"])
    assert plan == ref_plan
    assert S.estimate_plan_units(plan) == est0
    assert S.survivor_bounds(plan, mode="correlated") == sb0
    assert TS.RHO2_SCALE == g0


@pytest.mark.parametrize("path", PLANS, ids=[p.name.split(".")[0] for p in PLANS])
def test_counts_within_bounds(path, rows):
    plan = json.loads(path.read_text())
    out = PC.plan_counts(plan, rows=rows["rows"])
    assert len(out) == len(plan["stages"])
    for c in out:
        assert c["templates"] >= 0.0 and c["children"] >= 0.0
        assert 0.0 <= c["survivors"] <= c["templates"] + 1e-9
    for k in range(1, len(out)):
        assert out[k]["survivors"] <= out[k]["K_grid"] * 1.0 + 1e-9


@pytest.mark.parametrize("path", PLANS[:3], ids=[p.name.split(".")[0] for p in PLANS[:3]])
def test_pricewm_mode_is_the_legacy_path(path, rows):
    """count_mode='pricewm' = children from estimate_plan_units, templates x de-dup row, q x templates."""
    plan = json.loads(path.read_text())
    est = S.estimate_plan_units(plan)
    out = PC.plan_counts(plan, est, rows["rows"], mode="pricewm")
    tpl = []
    for k, ps in enumerate(est["per_stage"]):
        ch = float(ps["units"].get("child", 0.0)) if k else 0.0
        merge = "coherent" if plan["stages"][k]["combine"]["kind"].startswith("COH") else "incoherent"
        n = float(ps["evaluated"]) if k == 0 else ch * PR.dedup(rows["rows"], merge, ch / max(1.0, tpl[k - 1]))
        tpl.append(n)
        q = float(ps["expected_survivors"]) / max(1.0, float(ps["evaluated"]))
        assert out[k]["templates"] == pytest.approx(n) and out[k]["survivors"] == pytest.approx(q * n)


def test_pass_samples_formula():
    plan = json.loads(PLANS[0].read_text())
    tc = S._tile_band_components(plan)
    assert PC.pass_samples(plan) == pytest.approx(2.0 * float(plan["data"]["T_read"]) * tc["read_bw"] * tc["n_tiles"])


def test_effective_plan_gap_free_is_identity():
    plan = json.loads(PLANS[0].read_text())
    assert PC.effective_plan(plan, None) is plan


def test_effective_plan_lowers_dof_on_gaps_only_for_power_without_adapt():
    """A layout with one detector missing for half the window: power stages without adapt_dof get dof < 4N and
    q = Q_dof(x) < planned q; nothing else changes and the input plan is not modified."""
    import numpy as np
    plan = next((json.loads(p.read_text()) for p in sorted((ROOT / "tests/data/plans").glob("*.plan.json"))
                 if any({s["id"]: s for s in json.loads(p.read_text())["spectra"]}[st["spectra"]]["kind"] in ("fft_seg", "sc_a")
                        and not st["select"].get("adapt_dof") and "x" in st["select"]
                        for st in json.loads(p.read_text())["stages"])), None)
    if plan is None:
        pytest.skip("no panel plan with a power-provider stage")
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    dets = list(plan["data"]["detectors"])
    ts = np.arange(w0, w1 - 1800.0, 1800.0)
    lay = {"detectors": dets, "T_sft": 1800.0,
           "t_start": {X: (ts if i == 0 else ts[: len(ts) // 2]) for i, X in enumerate(dets)}}
    ref = copy.deepcopy(plan)
    pe = PC.effective_plan(plan, lay)
    assert plan == ref
    specs = {s["id"]: s for s in plan["spectra"]}
    changed = 0
    for st, se in zip(plan["stages"], pe["stages"]):
        sp = specs[st["spectra"]]
        if sp["kind"] in PC.POWER_KINDS and not st["select"].get("adapt_dof") and "x" in st["select"] \
                and se["select"]["dof"] != st["select"].get("dof"):
            changed += 1
            assert se["select"]["dof"] < st["select"]["dof"]
            assert se["select"]["q"] <= st["select"].get("q", 1.0) + 1e-15
            assert se["select"]["x"] == st["select"]["x"]
    if len(dets) > 1:
        assert changed >= 1


def test_plan_cost_count_modes(rows):
    plan = json.loads(PLANS[0].read_text())
    tab = P.resolve_table(str(ROOT / "tests/data/prices/bench_baseline_ref.json"))
    a = PR.plan_cost(plan, tab, rows, count_mode="pricewm")
    b = PR.plan_cost(plan, tab, rows)
    assert a["core_s_raw"] > 0 and b["core_s_raw"] > 0
    assert b["counts"] == "planner"


def test_rho2_calibration_is_local():
    sc = PC.load_rho2()
    assert all(0.1 < v < 2.0 for v in sc.values())
    plan = json.loads(PLANS[0].read_text())
    g0 = dict(TS.RHO2_SCALE)
    if len(plan["stages"]) > 1:
        PC._cond(plan, 1, 1e6, 1e3, {TS.transition_class(plan, 1): 0.5})
    assert TS.RHO2_SCALE == g0


def test_attach_price_rows_layout_and_mode(rows):
    tab = P.resolve_table(str(ROOT / "tests/data/prices/bench_baseline_ref.json"))
    plan = json.loads(PLANS[0].read_text())
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    import numpy as np
    lay = {"detectors": list(plan["data"]["detectors"]), "T_sft": 1800.0,
           "t_start": {X: np.arange(w0, w1 - 1800.0, 3600.0) for X in plan["data"]["detectors"]}}
    t1 = P.attach_price_rows(tab, rows)
    t2 = P.attach_price_rows(tab, rows, data_layout=lay)
    t3 = P.attach_price_rows(tab, rows, count_mode="pricewm")
    assert len({t1["name"], t2["name"], t3["name"]}) == 3
    for t in (t1, t2, t3):
        assert P.plan_wall_cost(plan, t)["core_s_raw"] > 0
