# SPDX-License-Identifier: GPL-3.0-or-later
"""Acceptance tests: re-certify stored certified designs of all 8 families from their translated plans.

Fixtures: tests/unit/test_cert_data/stored_designs.json (build_fixtures.py; R2, N4 incl. Theorem F, R13 C, N1, N2,
N3, R8 S2 1e16 / S3 / S4, R10 H 1e17 / 1e18 / 1e20 — >= 3 stored certified designs per family).
Pass rule:
  - certified D_raw within 0.1 % of the round's exact model depth (and >= 99.9 % of the stored D_cert; for N1/N2/N3,
    Vernier's finer 5e-4 arb table strictly beats the legacy coarse floor tables while agreeing to < 0.05 % with the
    round's exact capture laws);
  - expected H0 cost within 0.1 % of the stored certificate in the same linear price set;
  - size <= alpha (0.01);
  - certificate valid against vernier-cert/1 and cert.check_against_plan.

Default (`make test`): fast representative subset (N4 via shared fixture, N1, R10H, plus compact Bernstein+Chernoff
cert); all 26 stored designs (including high-dof R8 S2/S3/S4) run in `make test-full` (marked `@pytest.mark.slow`).
"""
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import cert as C
from vernier import retained as R


@pytest.fixture(autouse=True)
def _offbin_audit_mode(monkeypatch):
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery."""
    monkeypatch.setenv("VERNIER_OFFBIN", "off")


DATA = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"
DESIGNS = json.loads(DATA.read_text())

# Fast CI subset indices: first N4 (shared session cert), first N1 (point/zoom), R10 H 1e20 (conv+SC)
_N4_IDX = next(j for j, x in enumerate(DESIGNS) if x["family"] == "N4")
_FAST_IDX = {
    _N4_IDX,
    next(j for j, x in enumerate(DESIGNS) if x["family"] == "N1"),
    next(j for j, x in enumerate(DESIGNS) if x["family"] == "R10H" and "1e+20" in x["plan"]["meta"]["name"]),
}

_PARAMS = [
    pytest.param(i, id=f"{d['family']}-{i}", marks=() if i in _FAST_IDX else (pytest.mark.slow,))
    for i, d in enumerate(DESIGNS)
]


@pytest.mark.parametrize("i", _PARAMS)
def test_recertify_stored_design(i, n4_cert_shared, monkeypatch):
    # The rounds' stored certificates predate the antenna-capture factor of per-detector power stages:
    # reproduce them with it switched off; tests/unit/test_am_capture.py checks the corrected (lower) values.
    monkeypatch.setenv("VERNIER_AM_CAPTURE", "off")
    d = DESIGNS[i]
    if i == _N4_IDX:
        _, c = n4_cert_shared
    else:
        with R.use(R.LINEAR):        # stored designs are linear/1 (pre-cos^2-law) certificates
            c = C.certify(d["plan"], price_table=d["price_table"])
    e = d["expected"]
    assert C.check_against_plan(c, d["plan"]) == []
    assert float(c["size"]["total"]["hi"]) <= 0.01
    D_raw = c["meta"]["D_cert_raw"]
    assert D_raw <= c["meta"]["D_float"] * (1 + 1e-9)            # rigorous never above the float model
    D_ref = e.get("D_exact", e["D_cert"])
    assert abs(D_raw / D_ref - 1) < 1e-3, (d["family"], D_raw, D_ref, e["D_cert"])
    assert D_raw >= e["D_cert"] * (1 - 1e-3), (d["family"], D_raw, e["D_cert"])
    assert abs(c["power"]["D_P"] - D_raw) < 0.01 + 1e-9
    assert abs(float(c["cost"]["E0_b_incl"]) / e["cost"] - 1) < 1e-3, (d["family"], c["cost"]["E0_b_incl"], e["cost"])


def test_recertify_compact_bernstein_chernoff_plan():
    """Fast representative of the R8 Bernstein+Chernoff 2-stage certify() path (full R8 S2/S3/S4 run in @slow)."""
    M0, M1 = 16, 32
    mu0 = np.linspace(10.0, 13.0, 8)
    V0 = np.linspace(0.6, 0.9, 8)
    rc0 = np.outer(mu0 / M0, np.linspace(0.75, 0.95, 4))
    pc0 = np.broadcast_to(np.array([0.999, 0.99, 0.95, 0.80]), rc0.shape)
    mu1 = np.linspace(21.0, 26.0, 8)
    V1 = np.linspace(1.2, 1.8, 8)
    rc1 = np.outer(mu1 / M1, np.linspace(0.75, 0.95, 4))
    pc1 = np.broadcast_to(np.array([0.999, 0.99, 0.95, 0.80]), rc1.shape)

    x0 = C.final_threshold(1e6, 4 * M0, 1e-2)
    x1 = C.final_threshold(1e8, 4 * M1, 0.01)
    T_seg = 3600.0
    L0, L1 = M0 * T_seg, M1 * T_seg
    plan = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": "compact-r8-bernstein",
            "model": {
                "stages": [
                    {"K": 1e6, "m": 100.0, "law": {"kind": "bernstein", "mu": mu0.tolist(), "V": V0.tolist(),
                                                   "M": M0, "b": 1.0, "margin": True,
                                                   "chernoff": {"r": rc0.tolist(), "p": pc0.tolist()}}},
                    {"K": 1e8, "law": {"kind": "bernstein", "mu": mu1.tolist(), "V": V1.tolist(),
                                       "M": M1, "b": 1.0, "margin": True,
                                       "chernoff": {"r": rc1.tolist(), "p": pc1.tolist()}}},
                ],
                "fixed": {"units": {"pass_sample": 1e6}},
            },
        },
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 1371567618.0, "f": [20.0, 21.0],
                "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "pad": "R2"},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1368975618.0, 1368975618.0 + L1], "T_read": L1,
                 "T_sft": 1800.0, "layout_sha256": None, "noise": "known", "line_mask_sha256": None},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": False, "tile": {"df_hz": 1.0, "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fft_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": M1}, "P": 2}],
        "stages": [
            {"k": 0, "T": T_seg, "L": L0, "N": M0, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 4 * M0, "x": x0}},
            {"k": 1, "T": T_seg, "L": L1, "N": M1, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [1, 1], "m_max": 100, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4 * M1, "x": x1}},
        ],
        "rng": {"seed": 20261217, "generator": "philox4x32-10"},
    }
    table = {"schema": "vernier-prices/1", "name": "paper-r8-compact", "kind": "paper", "source": "unit test",
             "units": {"pass_sample": {"b": 1.0}, "sum_term": {"b": 1.0}, "child_term": {"b": 1.0}}}
    c = C.certify(plan, price_table=table)
    assert C.check_against_plan(c, plan) == []
    assert float(c["size"]["total"]["hi"]) <= 0.01
    assert c["power"]["D_P"] > 0.0


@pytest.fixture(autouse=True)
def _certaudit_constant_rate_law(monkeypatch):
    # The fixtures compared here (tests/unit/test_cert_data/stored_designs.json, constant-depth adapter fixtures) are
    # historic certificates of the constant-rate stage law, not atlas rows: they reproduce under VERNIER_WINDOW_ANTENNA=off.
    # (The atlas itself was regenerated under C-4 + C-5; regenerating these fixtures is a follow-up.)
    monkeypatch.setenv("VERNIER_WINDOW_ANTENNA", "off")
