# SPDX-License-Identifier: GPL-3.0-or-later
"""One epoch per stage: bank.t_centre of the C decoder, its Python twin, the certificate's segment model
(gap_law.stage_segments) and the segments the executor resolves (vn_x_plan_segments) agree for every stage type and for odd
and even block counts. An earlier rule centred a stage on the blocks of a partition of the whole WINDOW into lengths T:
T / 2 away from the data for a single block and an even block count, a lattice that does not cover its cell."""
import copy
import json
import math
from pathlib import Path

import numpy as np
import pytest

import vernier
from vernier import cross_law, gap_law, lowlevel
from vernier import plan as planmod
from vernier import twins_bank as tb

from test_bank_geom_agreement import PLANS

REPRO = Path(__file__).resolve().parents[2] / "reproduction" / "plans"
# the executed band series starts on an SFT edge (T_sft = 1800 s) in SSB time (Roemer delay <= 500 s), the planned one at
# the window's GPS edge: the two partitions are offset by at most half an SFT plus the delay plus the sample rounding
GRID_OFFSET_S = 1500.0


@pytest.fixture(scope="module")
def ll():
    try:
        return lowlevel.load()
    except Exception as e:  # pragma: no cover
        pytest.skip(f"libvernier not available: {e}")


def _segs_centre(p, k):
    s = gap_law.stage_segments(p, k)
    return 0.5 * (s[0][0] + s[-1][1]) - p["box"]["ref_time_gps"], s[-1][1] - s[0][0]


def _check(ll, p, tag):
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    for k, st in enumerate(p["stages"]):
        tc = cp.stage(k).bank.t_centre
        assert tc == tb.plan_bank_geom(p, k)["t_centre"], (tag, k, "C decoder / Python twin")
        if gap_law.list_selection_reasons(p):          # refused by the certifier: no segment model to compare with
            continue
        c, span = _segs_centre(p, k)
        assert abs(tc - c) <= 1e-9 * st["L"] + 2e-6, (tag, k, "lattice epoch / certificate segments", tc, c)
        assert span == pytest.approx(st["L"], rel=1e-6), (tag, k, "certificate segments span L")
    return cp


def _variants(p, rng):
    """Window / reference placements: floor(W / T) odd and even for every stage, off-centre reference times."""
    w0, w1 = p["data"]["window_gps"]
    ref, T_read = 0.5 * (w0 + w1), p["data"]["T_read"]
    for r in (1.0, 1.37, 2.0, 2.02, 2.5, 3.0, 3.1, 4.9):
        for off in (0.0, rng.uniform(-0.5, 0.5)):
            q = copy.deepcopy(p)
            W = max(T_read * r, w1 - w0)
            q["data"]["window_gps"] = [ref - 0.5 * W, ref + 0.5 * W]
            q["box"]["ref_time_gps"] = ref + off * W
            yield r, off, q


@pytest.mark.parametrize("name", list(PLANS))
def test_all_stage_types_and_parities(ll, name):
    """Every provider / combiner / bank kind of the geometry-agreement plans, windows with odd and even block counts."""
    rng = np.random.default_rng(len(name))
    par = set()
    for r, off, q in _variants(PLANS[name], rng):
        _check(ll, q, (name, r, off))
        W = q["data"]["window_gps"][1] - q["data"]["window_gps"][0]
        par |= {int(W / st["T"] + 1e-9) % 2 for st in q["stages"]}
    assert par == {0, 1}


def _ladder(n_prov, N, G, T_seg, T_read, W, off):
    """One COH_SEGCOMB A3* stage of N blocks of G segments on a provider that selects n_prov segments."""
    ref = 1.37e9
    return {
        "data": {"window_gps": [ref - 0.5 * W, ref + 0.5 * W], "T_read": T_read},
        "box": {"ref_time_gps": ref + off},
        "spectra": [{"id": "s", "T_seg": T_seg, "segments": {"select": "central", "count": n_prov}}],
        "stages": [{"T": G * T_seg, "N": N, "L": N * G * T_seg, "spectra": "s"}],
    }


def test_centre_equals_segments_over_many_layouts():
    """gap_law.stage_centre (O(1)) is the centre of gap_law.stage_segments for random partitions, sub-selections, odd and
    even remainders, ties and off-centre references."""
    rng = np.random.default_rng(5)
    for it in range(4000):
        T_seg = float(rng.choice([1800.0, 5667.978378378379, 90490.64808314726]))
        n_tot = int(rng.integers(1, 40))
        n_prov = int(rng.integers(1, n_tot + 1))
        G = int(rng.integers(1, n_prov + 1))
        N = int(rng.integers(1, n_prov // G + 1))
        T_read = (n_tot + float(rng.choice([0.0, rng.uniform(0, 0.9)]))) * T_seg
        W = T_read * float(rng.choice([1.0, 2.0, rng.uniform(1, 6)]))
        off = float(rng.choice([0.0, rng.uniform(-0.6, 0.6) * W, 0.5 * T_seg]))
        p = _ladder(n_prov, N, G, T_seg, T_read, W, off)
        c, span = _segs_centre(p, 0)
        assert span == pytest.approx(p["stages"][0]["L"] if n_tot > 1 or T_read > 1.25 * T_seg else T_read, rel=1e-9)
        assert gap_law.stage_centre(p, p["stages"][0]) == pytest.approx(c, abs=2e-6), it


def _data(ll, p, cache={}):
    d, sky = p["data"], p["box"]["sky"]
    w0, w1 = d["window_gps"]
    key = (w0, w1, tuple(d["detectors"]), sky["ra"], sky["dec"])
    if key not in cache:
        n = int((w1 - w0) // 1800.0)
        v = vernier.Data.from_arrays(
            [{"detector": X, "T_sft": 1800.0, "k0": 0, "t_start": w0 + 1800.0 * np.arange(n),
              "bins": np.zeros((n, 1), np.complex64)} for X in d["detectors"]],
            noise="known", sqrt_sn=1.0, timing="analytic", window_gps=(w0, w1))
        cache[key] = (v, lowlevel.Data(ll, v._to_lowlevel_desc((sky["ra"], sky["dec"]))))
    return cache[key][1]


def _figure_plans():
    if not (REPRO / "index.json").is_file():
        return []
    return [(e["design_id"], REPRO / e["plan"]) for e in json.loads((REPRO / "index.json").read_text())["plans"]]


@pytest.mark.parametrize("name,path", _figure_plans(), ids=[e[0] for e in _figure_plans()])
def test_figure_plans_executed_segments(ll, name, path):
    """The published plans on data that cover their window: the segments the executor resolves and the combiners take sit at
    the epoch of the stage lattice (up to the band-series grid offset), and every A3* lattice covers its cell (centre_alpha = 1)."""
    p = json.loads(path.read_text())
    cp = _check(ll, p, name)
    dd = _data(ll, p)
    ref = p["box"]["ref_time_gps"]
    sid = [s["id"] for s in p["spectra"]]
    for k, st in enumerate(p["stages"]):
        s = lowlevel.plan_segments(ll, cp, dd, 0, sid.index(st["spectra"]))
        if s is None:                     # lazy providers re-prepare their own span
            continue
        T_seg = p["spectra"][sid.index(st["spectra"])]["T_seg"]
        M = 1 if len(s) == 1 else st["N"] * int(round(st["T"] / T_seg))
        u = s[(len(s) - M) // 2:][:M]
        c = 0.5 * (u[0][0] + u[-1][1]) - ref
        assert abs(c - cp.stage(k).bank.t_centre) <= GRID_OFFSET_S, (name, k)
        assert cross_law.centre_alpha(p, k) == 1.0, (name, k)


def test_single_block_even_count_regression(ll):
    """fr_pt_hp30: final stage T = T_read = 125.7 d in a 365 d window (two blocks): epoch 0, not -T / 2."""
    path = dict(_figure_plans()).get("fr_pt_hp30")
    if path is None:
        pytest.skip("reproduction/plans not in this tree")
    p = json.loads(path.read_text())
    K = len(p["stages"]) - 1
    w0, w1 = p["data"]["window_gps"]
    assert math.floor((w1 - w0) / p["stages"][K]["T"]) == 2
    assert lowlevel.Plan(ll, planmod.canonical_bytes(p)).stage(K).bank.t_centre == 0.0


def test_off_centre_lattice_is_charged(monkeypatch):
    """The certificate charges a lattice built about another epoch than its segments (the twin is read, not assumed)."""
    path = dict(_figure_plans()).get("fr_pt_hp30")
    if path is None:
        pytest.skip("reproduction/plans not in this tree")
    p = json.loads(path.read_text())
    K = len(p["stages"]) - 1
    assert cross_law.centre_alpha(p, K) == 1.0
    monkeypatch.setattr(tb, "_stage_centre", lambda plan, st: -0.5 * st["T"])
    assert cross_law.centre_alpha(p, K) > 100.0


def test_stage_list_fails_closed():
    """A stage 'list' that is not the central selection is refused by the certifier; its epoch is the listed blocks'."""
    p = _ladder(8, 2, 2, 1800.0, 8 * 1800.0, 8 * 1800.0, 0.0)
    p["stages"][0]["segments"] = {"select": "list", "list": [1, 2]}
    assert gap_law.list_selection_reasons(p) == [] and gap_law.stage_centre(p, p["stages"][0]) == 0.0
    p["stages"][0]["segments"]["list"] = [2, 3]
    assert gap_law.list_selection_reasons(p) and gap_law.stage_centre(p, p["stages"][0]) == 3600.0
