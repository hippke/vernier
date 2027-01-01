# SPDX-License-Identifier: GPL-3.0-or-later
"""Certifier unit tests: arb numerics, Theorem F, offset law, twin composition, certificate writer, MC verify."""
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest
from scipy import special, stats

from vernier import cert as C
from vernier import mcverify as MC
from vernier import twins as T
from vernier.schema import SchemaError


@pytest.fixture(autouse=True)
def _offbin_audit_mode(monkeypatch):
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery."""
    monkeypatch.setenv("VERNIER_OFFBIN", "off")


DATA = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"


@pytest.fixture(scope="module")
def designs(stored_designs):
    return stored_designs


@pytest.fixture(scope="module")
def n4_cert(n4_cert_shared):
    return n4_cert_shared


def _compact_cert_plan(n_stages=2, with_cap=False):
    T_seg = 3600.0
    L = 16 * T_seg
    K0, K1 = 1e6, 1e8
    x0 = C.final_threshold(K0, 16, 1e-2)
    alpha_base = 0.009 if with_cap else 0.01
    x1 = C.final_threshold(K1, 4, alpha_base)
    sel0 = {"kind": "chi2_tail", "q": 1e-2, "dof": 16, "x": x0}
    if with_cap:
        sel0["cap"] = {"per_tile": 10 ** 15, "overflow": "declare"}
    p = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": "compact-n4-unit",
            "model": {
                "stages": [
                    {"K": K0, "m": 100.0, "law": {"kind": "point", "r": 0.9}},
                    {"K": K1, "law": {"kind": "point", "r": 0.9}},
                ],
                "fixed": {"units": {"pass_sample": 1e6}},
            },
        },
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 1371567618.0, "f": [20.0, 21.0],
                "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "pad": "R2"},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1368975618.0, 1368975618.0 + L], "T_read": L,
                 "T_sft": 1800.0, "layout_sha256": None, "noise": "known", "line_mask_sha256": None},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": False, "tile": {"df_hz": 1.0, "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fft_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": 16}, "P": 2}],
        "stages": [
            {"k": 0, "T": T_seg, "L": 4 * T_seg, "N": 4, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": sel0},
            {"k": 1, "T": L, "L": L, "N": 1, "spectra": "s0",
             "combine": {"kind": "COH_DIRECT", "variant": "span_fft"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [1, 1], "m_max": 100, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": x1}},
        ],
        "rng": {"seed": 20261217, "generator": "philox4x32-10"},
    }
    tab = {"schema": "vernier-prices/1", "name": "paper-compact", "kind": "paper", "source": "unit test",
           "units": {"pass_sample": {"b": 1.0}, "sum_term": {"b": 1.0}, "child_term": {"b": 1.0}}}
    return p, tab


# ------------------------------------------------------------------------------------------------ arb statistics
@pytest.mark.parametrize("dof,x", [(4, 26.0), (64, 111.9), (96, 176.77757), (376, 470.0), (4, 81.55)])
def test_chi2_sf_matches_mpmath(dof, x):
    mp.mp.dps = 50
    ref = mp.gammainc(mp.mpf(dof) / 2, mp.mpf(x) / 2, mp.inf, regularized=True)
    a = C.arb_chi2_sf(x, dof)
    assert C.arb_lo(a) <= float(ref) <= C.arb_hi(a)
    assert C.chi2_tail_upper(x, dof) >= float(ref)                 # guarded threshold: larger tail


@pytest.mark.parametrize("dof,x", [(4, 26.0), (64, 90.97), (376, 300.0), (8, 31.8)])
def test_ncx2_table_upper_bounds(dof, x):
    lam = np.geomspace(0.01, 600.0, 60)
    tab = C.ncx2_cdf_table(x, dof, lam)
    ref = special.chndtr(x, dof, lam)
    assert np.all(tab >= ref - 1e-13)
    assert np.all(tab <= ref + 1e-12)
    mp.mp.dps = 40
    for i in (0, 25, 50):                                         # Poisson mixture in mpmath at a few points
        m = mp.mpf(lam[i]) / 2
        v = mp.nsum(lambda j: mp.exp(-m) * m ** j / mp.factorial(j) *
                    mp.gammainc(dof / 2 + j, 0, mp.mpf(x) / 2, regularized=True), [0, mp.inf])
        assert tab[i] >= float(v) - 1e-15


def test_final_threshold_is_minimal_and_certified():
    K, dof = 3.2847816886e15, 4
    x = C.final_threshold(K, dof, 0.01)
    assert K * C.chi2_tail_upper(x, dof) <= 0.01
    assert K * stats.chi2.sf(x * (1 - 2e-6) * (1 - 1e-6), dof) > 0.01   # just below x fails
    assert x == pytest.approx(stats.chi2.isf(0.01 / K, dof), rel=3e-6)


# ------------------------------------------------------------------------------------------------ Theorem F
def test_theoremF_float_and_arb_agree_and_bound_mc():
    M, s, t = 6, 40.0, 15.0
    rng = np.random.default_rng(3)
    n = 2_000_000
    X = rng.chisquare(4, n)
    W = rng.chisquare(4 * M - 4, n)
    emp = np.mean((X + W >= s) & (X >= t))
    pf = math.exp(T.theoremF_logP(M, s, t))
    assert pf >= emp - 4 * math.sqrt(emp / n)                     # Lemma F0 is an upper bound ...
    assert pf == pytest.approx(emp, rel=0.03)                    # ... and tight
    a = C.theoremF_upper(1.0, 1.0, M, s, t)
    assert C.arb_hi(a) >= pf * (1 - 1e-12)
    assert C.arb_hi(a) <= max(pf, stats.chi2.sf(s, 4 * M)) * 1.001


def test_theoremF_final_threshold():
    Kp, desc, M, s = 1.0e12, 512.0, 12, 120.0
    t = C.theoremF_final_threshold(Kp, desc, M, s, 0.01)
    assert C.arb_hi(C.theoremF_upper(Kp, desc, M, s, t)) <= 0.01
    assert C.arb_hi(C.theoremF_upper(Kp, desc, M, s, t * (1 - 1e-4))) > 0.01
    # When Theorem F's pair bound is looser than final_union, size_terms falls back to final_union
    p, _ = _compact_cert_plan()
    p["stages"][0]["select"]["x"] = 1.0
    p["meta"]["model"]["final"] = {"rule": "theoremF", "stage": 0, "desc": 1e6, "M": 4}
    terms, _ = C.size_terms(T.ladder_model(p), p, 0.01)
    assert terms[0]["kind"] == "final_union"


# ------------------------------------------------------------------------------------------------ laws
def test_offset_law_dominates_mc():
    rng = np.random.default_rng(7)
    t = MC.bcc_offsets(250_000, rng)
    assert t.max() <= 1.0 + 1e-12
    tq, wq = T.offset_law("a3star", 400)
    F_atoms = np.cumsum(wq)
    for tt in (0.05, 0.2, 0.4, 0.6, 0.8, 0.95):
        emp = np.mean(t <= tt)
        F_cert = F_atoms[np.searchsorted(tq, tt, side="right") - 1] if tt >= tq[0] else 0.0
        assert F_cert <= emp + 5 * math.sqrt(emp * (1 - emp) / t.size)     # atoms are stochastically larger
    # E|delta|^2 / R^2 = 3 G V^(2/3) / R^2 with G = 0.0785432 (BCC normalised second moment), V = 1/2, R^2 = 5/16
    assert abs(np.mean(t) - 3 * 0.0785432 * 0.5 ** (2 / 3) / (5 / 16)) < 2e-3


def test_law_from_spec_and_errors():
    st = {"bank": {"mu": 0.3}}
    lw = T.law_from_spec({"kind": "lattice", "sigma": 0.05}, st)
    assert lw.r.max() <= 1.0 and lw.r.min() >= 0.0
    assert abs(lw.w.sum() - 1.0) < 1e-12
    with pytest.raises(ValueError):
        T.law_atoms([0.9, 0.8], [0.7, 0.7])
    with pytest.raises(NotImplementedError):
        T.law_from_spec({"kind": "nope"}, st)


def test_float_and_certified_power_agree():
    stages = [T.StageModel(k=0, K=1e12, dof=96, x=176.8, L=3.1e6, law=T.law_lattice(0.3), m=100.0),
              T.StageModel(k=1, K=1e15, dof=4, x=80.0, L=5.2e6, law=T.law_lattice(0.4, 0.05))]
    m = T.LadderModel(stages=stages)
    D = m.depth()
    pc = C.PowerCertifier(m, D * 0.95, D * 1.01)
    p_cert, _ = pc.power(D * 0.999)
    assert m.power(D * 0.999) >= 0.9
    assert p_cert <= m.power(D * 0.999) + 1e-9            # rigorous <= float (up to table rounding)
    assert p_cert >= m.power(D * 0.999) - 2e-3


def test_expected_counts_q14_recursion():
    st = [T.StageModel(k=0, K=1e6, dof=4, x=20.0, L=1.0, law=T.law_atoms([1.0], [1.0]), m=10.0, m_exp=4.0),
          T.StageModel(k=1, K=1e8, dof=4, x=30.0, L=1.0, law=T.law_atoms([1.0], [1.0]), m=5.0),
          T.StageModel(k=2, K=1e9, dof=4, x=60.0, L=1.0, law=T.law_atoms([1.0], [1.0]))]
    m = T.LadderModel(stages=st)
    q = [1e-3, 1e-2, 1e-12]
    E, Sv = m.expected_counts(q)
    assert E[0] == 1e6 and Sv[0] == 1e3
    assert E[1] == 4.0e3 and Sv[1] == min(1e8 * 1e-2, 4.0e3)
    assert E[2] == 5.0 * Sv[1]
    m.surv_rule = "tail"
    E2, Sv2 = m.expected_counts(q)
    assert Sv2[1] == 1e6


# ------------------------------------------------------------------------------------------------ certificate
def test_certificate_validates_and_matches_plan(n4_cert):
    d, c = n4_cert
    C.validate(c)
    assert C.check_against_plan(c, d["plan"]) == []
    # PASS-1: the stored D_floor predates the resampler term; the certified depth scales by sqrt(1 - pass_mismatch)
    # (lambda ~ snr_rate / D^2), plus one step of the 0.01 floor
    pm = c["model"].get("pass_mismatch", 0.0)
    assert pm == T.pass_mismatch(d["plan"])
    assert c["power"]["D_P"] == pytest.approx(d["expected"]["D_floor"] * (1.0 - pm) ** 0.5, abs=0.021)
    assert float(c["cost"]["E0_b_incl"]) == pytest.approx(d["expected"]["cost"], rel=1e-3)
    assert float(c["size"]["total"]["hi"]) <= 0.01
    assert c["q14"]["thresholds"] == [st["select"]["x"] for st in d["plan"]["stages"]]
    sb = c["survivor_bounds"]                                   # B5 (ABI 2)
    assert [e["stage"] for e in sb] == list(range(len(d["plan"]["stages"])))
    assert [e["E0_surv_box"] for e in sb] == c["meta"]["Sv"]


def test_survivor_bounds_per_tile():
    p, tab = _compact_cert_plan()
    for blk in p["meta"]["model"]["stages"]:
        blk["K_tile"] = blk["K"] / 100.0
    c = C.certify(p, price_table=tab)
    for e, blk, q in zip(c["survivor_bounds"], p["meta"]["model"]["stages"], c["q14"]["tails"]):
        assert float(e["K_tile"]) >= blk["K_tile"]
        assert float(e["E0_surv_tile"]) <= float(e["E0_surv_box"]) * (1 + 1e-12)
        assert float(e["E0_surv_tile"]) >= min(blk["K_tile"] * float(q), float(e["E0_surv_box"])) * (1 - 1e-12)


def test_twins_imports_primitive_modules():
    assert {"a3star", "children", "chi2_tail", "union_final"} <= set(T.REGISTRY)   # bank/selector twins via twins.py
    lo, hi = T.box_bounds({"f": [20.0, 1500.0], "fd": {"rule": "age", "tau_s": 1e10},
                           "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": 5e9}})
    assert hi[2] == pytest.approx(5.0 * 1500.0 / 5e9 ** 2)                       # B3: fdd's own tau


def test_certificate_rejects_modified_plan(n4_cert):
    d, c = n4_cert
    p = json.loads(json.dumps(d["plan"]))
    p["stages"][0]["select"]["x"] *= 1.01
    errs = C.check_against_plan(c, p)
    assert any("plan_sha256" in e for e in errs) and any("threshold" in e for e in errs)
    bad = json.loads(json.dumps(c))
    bad["size"]["total"]["hi"] = "0.02"
    with pytest.raises(SchemaError):
        C.validate(bad)


def test_uncertifiable_and_too_large_size(designs):
    d = [x for x in designs if x["family"] == "N4"][0]
    p = json.loads(json.dumps(d["plan"]))
    p["stages"][0]["select"]["cap"] = {"per_tile": 10, "overflow": "drop_lowest"}
    with pytest.raises(SchemaError):
        C.certify(p, price_table=d["price_table"])
    p = json.loads(json.dumps(d["plan"]))
    p["stages"][-1]["select"]["x"] *= 0.9          # final threshold too low: size > alpha
    with pytest.raises(ValueError, match="size bound"):
        C.certify(p, price_table=d["price_table"])


def test_cap_markov_term():
    p, tab = _compact_cert_plan(with_cap=True)
    c = C.certify(p, price_table=tab)
    kinds = [t["kind"] for t in c["size"]["terms"]]
    assert kinds == ["final_union", "cap_markov"]
    cap = c["size"]["terms"][1]
    assert float(cap["value"]["hi"]) == pytest.approx(float(cap["E_surv"]) / 1e15, rel=1e-9)


def test_mc_verify_zero_violations(n4_cert, designs):
    d, c = n4_cert
    m = T.ladder_model(d["plan"])
    res = MC.verify(m, c, n_null=200_000, n_sig=20_000, n_off=200_000)
    assert res["violations"] == []
    assert res["p_det_mc"] >= 0.9 - 4 * math.sqrt(0.09 / 20_000)


def test_ladder_model_needs_twins_without_meta(designs):
    """Without meta.model every stage comes from the registered primitive twins (the bank twin gets the
    plan's tiles and R1 geometry; narrowed box to keep the bank count fast)."""
    from vernier import twins_bank as TB
    d = [x for x in designs if x["family"] == "R2"][0]
    p = json.loads(json.dumps(d["plan"]))
    p["meta"].pop("model")
    p["box"]["f"] = [100.0, 100.5]
    m = T.ladder_model(p)
    assert m.sources == ["twins"] * len(p["stages"])
    st0, g0 = p["stages"][0], TB.plan_bank_geom(p, 0)
    K0 = sum(TB.BankTile(st0, p["box"], t, seed=p["rng"]["seed"], **g0).count() for t in TB.plan_tiles(p))
    assert m.stages[0].K == K0 > 0


def test_bernstein_and_tail_bound_law_and_mc_verify():
    # Synthetic StackSlide stage with M = 320, Bernstein + Chernoff lower-tail envelope
    M = 320
    mu = np.linspace(210.0, 260.0, 16)
    V = np.linspace(12.0, 18.0, 16)
    rc = np.outer(mu / M, np.linspace(0.75, 0.96, 8))
    pc = np.broadcast_to(np.array([0.9999, 0.999, 0.995, 0.98, 0.95, 0.88, 0.72, 0.45]), rc.shape)
    lw = T.law_bernstein(mu, V, M=M, b=1.0, margin=True, chernoff={"r": rc, "p": pc})
    assert lw.mode == "tail_bound"
    r, p, cw = lw.tail_classes()
    assert r.shape == (1, 16, len(T.BERNSTEIN_DGRID) + 8)
    assert abs(cw.sum() - 1.0) < 1e-12
    x = C.final_threshold(1e12, 4 * M, 0.01)
    st = T.StageModel(k=0, K=1e12, dof=4 * M, x=x, L=M * 1e4, law=lw)
    m = T.LadderModel(stages=[st])
    D_fl = m.depth()
    D_P, P_lo, _ = C.certify_depth(m, 0.9, 400)
    assert D_P <= D_fl * (1 + 1e-9)
    assert P_lo >= 0.9
    res = MC.verify(m, D=D_P, n_null=50_000, n_sig=20_000, n_off=50_000)
    assert res["violations"] == []
    # Validation errors on bad inputs
    with pytest.raises(ValueError):
        T.law_tail_bound([[0.5]], [[1.2]])
    with pytest.raises(ValueError):
        T.law_tail_bound([[-0.1]], [[0.5]])


# ------------------------------------------------------------------------------------------------ PASS-1
def test_pass_mismatch_table():
    base = {"prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25}}
    assert T.pass_mismatch({"prep": {"resampler": {"kind": "sinc_ref", "taps": 12}, "fs_over_band": 1.0}}) == 0.0
    assert T.pass_mismatch(base) == 5.0e-4
    assert T.pass_mismatch({"prep": {"resampler": {"kind": "wls", "taps": 16}, "fs_over_band": 2.0}}) == 2.5e-4
    with pytest.raises(ValueError):
        T.pass_mismatch({"prep": {"resampler": {"kind": "wls", "taps": 8}, "fs_over_band": 1.25}})
    with pytest.raises(ValueError):
        T.pass_mismatch({"prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.1}})
    assert T.pass_mismatch(base, {"pass_mismatch": 1e-3}) == 1e-3          # explicit model value: only larger


@pytest.fixture(autouse=True)
def _certaudit_constant_rate_law(monkeypatch):
    # The fixtures compared here (tests/unit/test_cert_data/stored_designs.json, constant-depth adapter fixtures) are
    # historic certificates of the constant-rate stage law, not atlas rows: they reproduce under VERNIER_WINDOW_ANTENNA=off.
    # (The atlas itself was regenerated under C-4 + C-5; regenerating these fixtures is a follow-up.)
    monkeypatch.setenv("VERNIER_WINDOW_ANTENNA", "off")
