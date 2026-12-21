# SPDX-License-Identifier: GPL-3.0-or-later
"""Tier 1: reference Monte Carlo outcomes through the shared efficiency library
reproduce their published D90 / D95; the T1 plan files decode (Python + C) with the intended certifiability; the
campaign driver, outcome extraction and M1 comparison work end to end with a synthetic engine and with the executor's
mock primitives. Full bootstraps (tens of seconds) run with VERNIER_SLOW=1 (`vernier test t1`)."""
import json
import os
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, efficiency as eff, lowlevel, plan as planmod, report
from vernier.run import run

HERE = Path(__file__).parent
slow = pytest.mark.slow
G = Path(os.environ.get("VERNIER_T1_REF", "benchmark/T1"))


# ---- the leads' numbers through the shared library ------------------------------------------------------------------
@pytest.mark.parametrize("lead,tol", [("i10", 1e-9), ("i40k", 1e-6), ("i100", 0.005)])
def test_reanalysis_point_estimates(lead, tol):
    exp = accept.load_lead(lead)["expected"]
    res = accept.t1_reanalyse(lead, nboot=0)
    ref = exp["reference"]
    assert abs(res["D90"] - ref["D90"]) <= tol * (1 if tol < 1e-3 else ref["D90"]) + 1e-9
    assert abs(res["D95"] - ref["D95"]) <= max(tol * ref["D95"], 1e-6) + (0.005 if lead == "i100" else 0)
    if "threshold" in ref and lead != "i100":
        assert res["threshold"] == ref["threshold"]
    # published values (rounded) agree within their last digit
    assert abs(res["D90"] - exp["published"]["D90"]) <= 0.05
    assert abs(res["D95"] - exp["published"]["D95"]) <= 0.05


def test_i10_tables_and_variants():
    L = accept.load_lead("i10")
    R = L["reference"]
    res = accept.t1_reanalyse("i10", nboot=0)
    # detection table of NOTES.md 2.2 (LF128 row)
    want = {6: (14, 14), 7.5: (14, 14), 9: (14, 14), 11: (14, 14), 12: (25, 25), 13: (14, 14), 15: (32, 39),
            18: (28, 38), 21: (19, 39), 25: (11, 26), 30: (7, 26), 36: (3, 26)}
    assert {d: (k, n) for d, k, n, _ in res["table"]} == want
    m = R["inj_wander"] == 0
    D = R["inj_D"][m]
    # logistic check column (analyse.py eff_fit, same model in another parametrisation)
    assert abs(eff.fit(D, R["inj_S2_near"][m] > res["threshold"], "logistic").Dq(0.9)
               - L["expected"]["reference"]["D90_logistic"]) < 1e-4
    # certified (full-box union-bound) thresholds: D90 12.38
    det = R["inj_S2_near_t1ub"][m] > L["expected"]["reference"]["certified_thresholds"]["t2"]
    assert abs(eff.fit(D, det, "mixture").Dq(0.9) - 12.376873205201463) < 1e-9
    # SHV Gumbel threshold (per-region exceedance over 22.15 regions): 30168.6 +- 10.3 as I10's analyse.json
    g = eff.gumbel_threshold(R["shv_noise_region_max"], eff.per_region_fa(0.01, 22.15), nboot=200, seed=1)
    assert abs(g["thr"] - 30168.598648367733) < 1e-6 and abs(g["sd"] - 10.325535200340266) < 1e-6


def test_i100_paired_difference():
    R = accept.load_lead("i100")["reference"]
    d = eff.paired_difference(R["inj_D"], R["final_max_x1_90"] >= 75, R["weave_max_mean2F"] >= R["weave_thr_rule"],
                              nboot=16)
    assert abs(d["diff"] - (-0.149)) < 0.01


def test_bootstrap_small():
    res = accept.t1_reanalyse("i40k", nboot=10)
    assert 0.25 < res["D90_sd"] < 1.0 and len(res["D90_ci68"]) == 2


@slow
@pytest.mark.parametrize("lead,rel", [("i10", 1e-9), ("i100", 2e-4), ("i40k", 0.15)])
def test_reanalysis_bootstrap(lead, rel):
    """Bootstrap sd: I10 and I100 use the leads' streams (identical); I40K's lead shared one stream over all its
    methods, so only the size of the error is comparable."""
    ref = accept.load_lead(lead)["expected"]["reference"]
    res = accept.t1_reanalyse(lead)
    assert abs(res["D90_sd"] - ref["D90_sd"]) <= rel * ref["D90_sd"]


@pytest.mark.external_data
@pytest.mark.skipif(not (G / "i40k/data/an_all.json").exists(), reason="external T1 reference data not available")
def test_expected_matches_lead_files():
    a = json.loads((G / "i40k/data/an_all.json").read_text())["methods"]["P6_h9216_M135_M050_k4000_Rx0"]
    e = accept.load_lead("i40k")["expected"]["reference"]
    assert (a["D90"], a["D90_sd"], a["thr"]) == (e["D90"], e["D90_sd"], e["threshold"])
    i10 = json.loads((G / "i10/data/analyse.json").read_text())
    e = accept.load_lead("i10")["expected"]["reference"]
    assert (i10["eff"]["LF128_w0"]["D90"], i10["LF128"]["t2_emp"]) == (e["D90"], e["threshold"])
    p = json.loads((G / "i100/data/paired_D90.json").read_text())["all"]["S24_A"]
    e = accept.load_lead("i100")["expected"]["reference"]
    assert (p["D90"], p["sd"]) == (e["D90"], e["D90_sd"])


# ---- plans -----------------------------------------------------------------------------------------------------------
PLAN_CASES = [("i10", "like_for_like", ["stage 2: empirical selector"]), ("i10", "certified", []),
              ("i40k", "like_for_like", ["stage 0: empirical selector", "stage 1: empirical selector"]),
              ("i40k", "certified", []), ("i100", "certified", [])]


@pytest.mark.parametrize("lead,which,reasons", PLAN_CASES)
def test_t1_plans(vernier_lib, lead, which, reasons):
    L = accept.load_lead(lead)
    p = planmod.validate(json.loads(L["plans"][which].read_text()))
    assert planmod.uncertifiable_reasons(p) == reasons
    c = lowlevel.Plan(vernier_lib, planmod.canonical_bytes(p))
    assert c.sha256 == planmod.sha256(p) and c.n_tiles() >= 1
    a = L["expected"]["analysis"]
    final = p["stages"][-1]["select"]
    if a["kind"] == "fixed":
        assert final["x"] == a["x"]
    elif which == "like_for_like":
        assert final["x"] == L["expected"]["reference"]["threshold"]


def test_i100_plan_is_the_example():
    a = json.loads((HERE / "i100/s24a.plan.json").read_text())
    b = json.loads((HERE.parents[1] / "examples/plans/i100_s24a.plan.json").read_text())
    assert planmod.sha256(a) == planmod.sha256(b)


# ---- campaign driver with a synthetic engine --------------------------------------------------------------------------
class ToyEngine:
    """Statistic of a box: max over n templates of noise (chi2_dof) plus, at the injected frequency, a signal of
    SNR^2 = A / D^2 scaled by the orientation factor. Returns (candidates, run report stub)."""

    def __init__(self, dof=4, n=200, A=4000.0, seed=0):
        self.dof, self.n, self.A = dof, n, A
        self.rng = np.random.default_rng(seed)
        self.calls = 0

    def __call__(self, plan_path, spec):
        self.calls += 1
        p = json.loads(Path(plan_path).read_text())
        flo, fhi = p["box"]["f"]
        f = np.sort(self.rng.uniform(flo, fhi, self.n))
        stat = self.rng.chisquare(self.dof, self.n)
        if spec["kind"] == "inj":
            inj = spec["inj"]
            fi = float(inj.get("Freq", inj.get("f")))
            ci = float(inj.get("cosi", 0.0))
            g = ((1 + ci * ci) ** 2 / 4 + ci * ci) / 0.8
            f = np.append(f, fi)
            stat = np.append(stat, self.rng.noncentral_chisquare(self.dof, self.A * g / spec["D"] ** 2))
        rep = {"status": "measured only", "cost": {"price_set": "toy", "b_incl": 2.0e8, "b_excl": 1.0e8,
                                                   "pass_b": 1.0e8, "wall_s": 0.01, "cpu_s": 0.01,
                                                   "peak_rss_bytes": 10 ** 8, "tiling_overhead": 1.0}}
        return {"f": f, "fd": np.zeros(f.size), "fdd": np.zeros(f.size), "stat": stat}, rep


@pytest.mark.parametrize("lead", ["i40k", "i10", "i100"])
def test_campaign_toy_engine(lead, tmp_path):
    eng = ToyEngine(A={"i40k": 6000.0, "i10": 2000.0, "i100": 30000.0}[lead], n=50)
    c = accept.Campaign(lead, eng)
    O = c.run(n_noise=200, n_inj=120, out=tmp_path / "o.npz")
    ref = accept.load_lead(lead)["reference"]
    a = accept.load_lead(lead)["expected"]["analysis"]
    shared = set(O) & set(ref)
    assert shared and all(np.asarray(O[k]).dtype.kind == np.asarray(ref[k]).dtype.kind for k in shared)
    res = accept.t1_analyse(a, tmp_path / "o.npz", nboot=0)
    assert np.isfinite(res["D90"]) and res["D95"] < res["D90"]
    cost = accept.t1_cost_summary(c.reports, data_band_hz=1.0)
    assert cost["n_boxes"] == eng.calls and cost["b_incl_per_box"] == 2.0e8
    cmp_ = accept.t1_compare(lead, res, cost)
    assert set(cmp_) >= {"ok", "depth", "cost"} and cmp_["cost"]["checks"]


def test_compare_rule():
    ref = accept.load_lead("i40k")["expected"]["reference"]
    ok = accept.t1_compare("i40k", {"D90": ref["D90"] + 0.5, "D90_sd": 0.49})
    assert ok["ok"] and abs(ok["depth"]["z"] - 0.5 / np.hypot(0.49, ref["D90_sd"])) < 1e-12
    bad = accept.t1_compare("i40k", {"D90": ref["D90"] - 1.0, "D90_sd": 0.3},
                            cost={"b_incl_per_box": 6.0e8, "wall_s_per_box": 0.05})
    assert not bad["depth"]["ok"] and [c["ok"] for c in bad["cost"]["checks"]] == [True, False]


# ---- with the executor (mock primitives): run reports -> cost summary -> calibration file --------------------------------
def test_mock_runs_cost_and_calibration(tmp_path):
    import sys
    sys.path.insert(0, str(HERE.parents[0] / "unit"))
    from test_exec_run import mock_plan
    p = mock_plan("t1-mock")
    table = {"schema": "vernier-prices/1", "name": "paper-toy", "kind": "paper", "source": "test", "units": {"pass_sample": {"b": 202.0},
             "sum_term": {"b": 1.0}, "child_term": {"b": 2.0}, "zoom_sample": {"b": 1.0}}}
    reps = []
    for i in range(2):
        r = run(p, uncertified=True, mock=True, out_dir=tmp_path / f"r{i}", price_table=table, tiles=[i])
        reps.append(r.report)
        assert r.report["status"] == "measured only" and accept.box_max(r.candidates) > 0
    cost = accept.t1_cost_summary([tmp_path / "r0/run.report.json", reps[1]])
    assert cost["n_boxes"] == 2 and cost["b_incl_per_box"] >= cost["b_excl_per_box"] > 0
    assert cost["pass_b_per_box"] > 0 and cost["status"] == ["measured only"]
    assert cost["pass_s_per_box"] == 0 and cost["search_s_per_box"] > 0   # the mock prep is not timed
    # a calibration file (vernier-calibration/1) from the lead's re-analysis
    res = accept.t1_reanalyse("i40k", nboot=10)
    cal = report.validate_calibration({"schema": "vernier-calibration/1", "plan_sha256": planmod.sha256(
        json.loads((HERE / "i40k/p6.plan.json").read_text())), "kind": "injection_efficiency",
        "data": {"description": "I40K reference outcomes", "realisations": res["n_noise"]},
        "entries": eff.calibration_entries(res)})
    assert {e["quantity"] for e in cal["entries"]} == {"D90", "D95", "efficiency_curve", "threshold"}


def test_cli_t1_reanalysis(capsys):
    assert accept.cli_test(["t1", "i10", "i100", "--nboot", "0"]) == 0
    out = capsys.readouterr().out
    assert out.count("PASS") == 2 and "D90 14.44" in out and "D90 55.25" in out


def test_cli_t1_engine_outcomes(tmp_path, capsys):
    R = accept.load_lead("i100")["reference"]
    np.savez(tmp_path / "o.npz", inj_D=R["inj_D"], final_max_x1_90=R["final_max_x1_90"])
    assert accept.cli_test(["t1", "i100", "--outcomes", str(tmp_path / "o.npz"), "--nboot", "20",
                            "--json", str(tmp_path / "r.json")]) == 0
    assert json.loads((tmp_path / "r.json").read_text())["i100"]["compare"]["depth"]["ok"]


# ---- pass / data reuse (no full-span pass per injection window) ----------------------------------------------------------
def test_campaign_order_reuses_noise_realisation():
    seen = []

    def engine(plan, spec):
        seen.append((spec["kind"], spec.get("r"), spec.get("D")))
        return {"f": np.array([500.1]), "fd": np.zeros(1), "fdd": np.zeros(1),
                "stat": np.array([500.0 if spec["kind"] == "inj" and spec["D"] < 20 else 1.0])}, {}
    c = accept.Campaign("i40k", engine)
    O = c.run(n_noise=40, n_inj=3)
    first = [i for i, x in enumerate(seen) if x[0] == "noise"]
    for a, b in zip(first, first[1:] + [len(seen)]):     # every injection follows its own realisation's noise box
        assert all(x[1] == seen[a][1] for x in seen[a + 1:b])
    assert O["has_inj"].sum() == 3 and np.isfinite(O["inj_stat"][O["has_inj"]]).sum() == len(seen) - 40


def test_lead_data_generates_each_realisation_once(monkeypatch):
    calls = []
    ld = accept.LeadData.__new__(accept.LeadData)
    ld.lead, ld.cfg, ld.workdir, ld.timing = "i40k", accept.LEAD_DATA["i40k"], Path("/nonexistent"), None
    ld._noise = ld._sig = (None, None)
    ld.t_gen = 0.0
    ld.mod = type("M", (), {"TREF": 1.0, "ALPHA": 1.0, "DELTA": 0.5})

    def mfd(outdir, seed=None, src=None):
        calls.append("noise" if src is None else "signal")
        return ["n" if src is None else "s"]

    def bins(paths):
        v = 1.0 if paths == ["n"] else 10.0
        return {X: (np.array([0.0]), 500.0, np.full((1, 4), v, np.complex64)) for X in ("H1", "L1")}
    monkeypatch.setattr(ld, "_mfd", mfd)
    monkeypatch.setattr(ld, "_bins", bins)
    inj = {"f": 500.1, "fd": -1e-9, "fdd": 0.0, "cosi": 0.1, "psi": 0.2, "phi0": 0.3}
    d0 = ld({"kind": "noise", "noise_seed": 1000})
    outs = [ld({"kind": "inj", "noise_seed": 1000, "inj": inj, "D": D}) for D in (10.0, 20.0)]
    assert calls == ["noise", "signal"]
    assert d0["arrays"][0]["bins"][0, 0] == 1 and outs[1]["arrays"][1]["bins"][0, 0] == np.complex64(1.5)
    ld({"kind": "noise", "noise_seed": 1001})
    assert calls == ["noise", "signal", "noise"]


def test_window_plan(vernier_lib):
    L = accept.load_lead("i100")
    row = L["injections"]["rows"][0]
    p = accept.window_plan(L["plans"]["certified"], row, 0.002)
    planmod.validate(p)
    lowlevel.Plan(vernier_lib, planmod.canonical_bytes(p))
    lo, hi = p["box"]["f"]
    assert hi - lo <= 0.004 + 1e-12 and lo <= row["f"] <= hi
    assert planmod.sha256(p) != planmod.sha256(json.loads(L["plans"]["certified"].read_text()))
