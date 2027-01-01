# SPDX-License-Identifier: GPL-3.0-or-later
"""Schemas, validators, plan hash, unit catalogue, and price arithmetic."""
import copy
import json
from pathlib import Path

import pytest

from vernier import cert, plan, prices, report
from vernier.schema import FILES, SchemaError, load_schema

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
S24A = ROOT / "examples/plans/i100_s24a.plan.json"


@pytest.fixture
def s24a():
    return plan.load(S24A)


def test_all_schemas_are_valid_draft2020():
    for name in FILES:
        assert load_schema(name, check=True)["$id"] == name


def test_example_plan_validates(s24a):
    plan.validate(s24a)
    assert plan.uncertifiable_reasons(s24a) == []
    assert [st["N"] for st in s24a["stages"]] == [24, 8, 1]


def test_hash_is_canonical(s24a, tmp_path):
    h = plan.sha256(s24a)
    p = tmp_path / "x.json"
    plan.dump(s24a, p, pretty=False)
    assert p.read_bytes() == plan.canonical_bytes(s24a)
    assert plan.sha256(plan.load(p)) == h
    shuffled = json.loads(json.dumps(s24a, sort_keys=True))
    assert plan.sha256(shuffled) == h
    s2 = copy.deepcopy(s24a)
    s2["stages"][1]["select"]["x"] = 90.5
    assert plan.sha256(s2) != h


BAD = [
    ("schema", lambda p: p.update(schema="vernier-plan/2")),
    ("unknown field", lambda p: p["stages"][0].update(foo=1)),
    ("combiner name", lambda p: p["stages"][0]["combine"].update(kind="sums_bcc")),
    ("variant of other combiner", lambda p: p["stages"][0]["combine"].update(variant="cs_fdmt")),
    ("N T != L", lambda p: p["stages"][0].update(N=25)),
    ("T not monotone", lambda p: p["stages"][1].update(T=1000.0, N=5184)),
    ("G T_seg != T", lambda p: p["stages"][1]["combine"].update(G=91)),
    ("delta without maxplus", lambda p: p["stages"][0].update(wander={"delta": [1, 1], "J": 0})),
    ("children at stage 0", lambda p: p["stages"][0]["bank"].update(kind="children")),
    ("full bank at stage 1", lambda p: p["stages"][1]["bank"].update(kind="a3star")),
    ("union_final early", lambda p: p["stages"][1]["select"].update(kind="union_final", alpha=0.01)),
    ("final not union", lambda p: p["stages"][2]["select"].update(kind="fixed")),
    ("unknown spectra", lambda p: p["stages"][0].update(spectra="nope")),
    ("power for coherent combine", lambda p: p["spectra"][1].update(emit="power")),
    ("L beyond T_read", lambda p: p["data"].update(T_read=3e6, window_gps=[1368975618.0, 1371975618.0])),
    ("bad seed", lambda p: p["rng"].update(seed=-1)),
    ("bad P", lambda p: p["spectra"][0].update(P=7)),   # 3 is a valid 5-smooth P
]


@pytest.mark.parametrize("what,mutate", BAD, ids=[b[0] for b in BAD])
def test_bad_plans_are_rejected(s24a, what, mutate):
    p = copy.deepcopy(s24a)
    mutate(p)
    with pytest.raises(SchemaError):
        plan.validate(p)


def test_empirical_is_uncertifiable(s24a):
    p = copy.deepcopy(s24a)
    p["stages"][2]["select"] = {"kind": "empirical", "x": 40.0}
    plan.validate(p)
    assert plan.uncertifiable_reasons(p)


def _cert_fixture(p):
    """Schema fixture: illustrative numbers, not a certificate of the plan."""
    return {
        "schema": "vernier-cert/1", "plan_sha256": plan.sha256(p), "data_layout_sha256": "0" * 64,
        "meta": {"note": "test fixture; numbers are illustrative, not certified"},
        "software": {"version": "0.1.0", "abi": 1},
        "model": {"noise": "gaussian_stationary_known_floors", "timing": "exact_timing_tables",
                  "population": {"cos_iota": "uniform[-1,1]", "psi": "uniform", "phi0": "uniform"},
                  "guarantee": "per_source"},
        "alpha": 0.01, "p_det": 0.9,
        "size": {"terms": [{"kind": "final_union", "stage": 2, "K": "4.0e9", "q": "2.4e-12",
                            "value": {"lo": "0.0096", "hi": "0.0097"}, "lemma": "Q14.size_every_shift"},
                           {"kind": "cap_markov", "stage": 0, "E_surv": "20", "cap": 200000,
                            "value": {"lo": "0.0001", "hi": "0.0001"}, "lemma": "Markov"}],
                 "total": {"lo": "0.0097", "hi": "0.0098"}},
        "power": {"D_P": 45.3, "P_det_lower": "0.9000", "c_average": {"rule": "left_riemann", "n": 400},
                  "miss": [{"k": k, "law": "ncx2", "offset_law": "Q14.3a", "capture_lemma": "N4.SC-BCC"}
                           for k in range(3)]},
        "cost": {"price_set": "paper-M2", "E0_b_incl": "3.5e11", "E0_b_excl": "2.0e11", "pass_b_per_sample": 202,
                 "tiling_overhead": 1.0, "per_stage": [{"k": 0, "units": {"sum_term": "1.0e10"}, "b": "1.1e10"}]},
        "q14": {"bank": ["1.0e9", "1.0e6", "1.0e4"], "child": ["4096", "4096"],
                "tails": ["1.0e-6", "1.0e-5", "2.4e-12"], "thresholds": [176.77757, 90.0, 75.0],
                "lineage": ["Minkowski", "Minkowski", "Minkowski"]},
        "numerics": {"engine": "arb (python-flint 0.9.0)", "prec_bits": 160},
        "lean": None,
    }


def test_cert_fixture_validates_and_matches_plan(s24a):
    c = _cert_fixture(s24a)
    cert.validate(c)
    assert cert.check_against_plan(c, s24a) == []
    bad = copy.deepcopy(c)
    bad["size"]["total"]["hi"] = "0.011"
    with pytest.raises(SchemaError):
        cert.validate(bad)
    bad = copy.deepcopy(c)
    bad["q14"]["thresholds"][1] = 91.0
    assert cert.check_against_plan(bad, s24a)
    bad = copy.deepcopy(c)
    bad["power"]["P_det_lower"] = "0.89"
    with pytest.raises(SchemaError):
        cert.validate(bad)


def test_run_report_status_rule():
    conf = {"plan_hash_ok": True, "data_hash_ok": True, "counts_ok": True, "thresholds_ok": True,
            "per_stage": [{"k": 0, "evaluated": 10, "survivors": 1}]}
    r = {"schema": "vernier-run-report/1", "status": "certified", "plan_sha256": "a" * 64, "cert_sha256": "b" * 64,
         "software": {"version": "0.1.0", "abi": 1, "build": {}}, "host": {"cpu": "test", "threads": 4},
         "conformance": conf,
         "cost": {"price_set": "paper-M2", "b_incl": 2.0, "b_excl": 1.0, "pass_b": 1.0,
                  "per_stage": [{"k": -1, "units": {"pass_sample": 1}}], "wall_s": 1.0, "cpu_s": 1.0,
                  "peak_rss_bytes": 1},
         "candidates": {"path": "c.npz", "n": 0}}
    report.validate(r)
    r2 = copy.deepcopy(r)
    r2["conformance"]["counts_ok"] = False
    with pytest.raises(SchemaError):
        report.validate(r2)
    r2["status"] = "measured only"
    report.validate(r2)
    assert report.status(conf, used_calibration=True) == "measured only"


def test_unit_catalogue_and_prices():
    names = prices.unit_names()
    assert len(names) == len(set(names)) == 19
    table = {"schema": "vernier-prices/1", "name": "paper-test", "kind": "paper", "source": "test",
             "units": {"pass_sample": {"b": 202.0}, "sum_term": {"b": 1.1}},
             "fft": [{"radix": 1, "m_lo": 0, "m_hi": 18, "b_per_nlog2n": 5.0},
                     {"radix": 1, "m_lo": 19, "m_hi": 39, "b_per_nlog2n": 8.0}]}
    prices.check_table(table)
    counted = {"units": {"pass_sample": 10, "resample_out": 10, "sum_term": 100, "template": 5, "fft_call": 2},
               "fft_calls": {"10": 2}}
    c = prices.cost(counted, table)
    assert c["pass"] == pytest.approx(2020.0)
    assert c["excl"] == pytest.approx(110.0 + 2 * 5.0 * 1024 * 10)
    assert c["incl"] == pytest.approx(c["excl"] + 2020.0)
    assert c["missing"] == []
    both = copy.deepcopy(table)
    both["units"]["resample_out"] = {"b": 70.0}
    with pytest.raises(SchemaError):
        prices.check_table(both)
    counted["units"]["tree_node"] = 3
    assert prices.cost(counted, table)["missing"] == ["tree_node"]


def test_calibration_schema():
    cal = {"schema": "vernier-calibration/1", "plan_sha256": "c" * 64, "kind": "empirical_threshold",
           "data": {"description": "4 noise realisations", "realisations": 4, "seeds": [4711, 101, 102, 103]},
           "entries": [{"quantity": "threshold", "stage": 2, "value": 63.0, "method": "max over realisations", "n": 4}]}
    report.validate_calibration(cal)
