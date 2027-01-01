# SPDX-License-Identifier: GPL-3.0-or-later
"""Lean emitter for all size mechanisms (final_union, theoremF_pairs, cap_markov, delta_tracks, jump_union).

Text and exact-rational checks always run. The tests marked `lean` compile the instances against the Lean project
lean/ (or $VERNIER_LEAN_PROJECT) with `lake env lean` and check `#print axioms` (~3 s per instance); they skip when no
Lean toolchain or no Mathlib build is present (set up once: cd lean && lake exe cache get && lake build).
"""
import json
import os
import re
from fractions import Fraction
from pathlib import Path

import pytest

from vernier import cert as C
from vernier import lean_emit as LE


@pytest.fixture(scope="module", autouse=True)
def _offbin_audit_mode():
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery.
    Module scope: the module-scoped certificate fixtures run in audit mode too."""
    mp = pytest.MonkeyPatch()
    mp.setenv("VERNIER_OFFBIN", "off")
    yield
    mp.undo()


DATA = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"


@pytest.fixture(scope="module")
def designs(stored_designs):
    return stored_designs


@pytest.fixture(scope="module")
def n4(n4_cert_shared):
    return n4_cert_shared


def _make_compact_cert(rule="union", cap=None):
    T_seg = 3600.0
    M = 6
    L = M * T_seg
    K0, K1 = 1e10, 1e12
    x0 = C.final_threshold(K0, 4 * M, 1e-1)
    alpha_base = 0.008 if cap else 0.01
    if rule == "theoremF":
        x1 = C.theoremF_final_threshold(K0, 100.0, M, x0, alpha_base)
        final_blk = {"rule": "theoremF", "stage": 0, "desc": 100.0, "M": M}
    else:
        x1 = C.final_threshold(K1, 4, alpha_base)
        final_blk = {"rule": "union"}
    sel0 = {"kind": "chi2_tail", "q": 1e-4, "dof": 4 * M, "x": x0}
    if cap is not None:
        sel0["cap"] = {"per_tile": cap, "overflow": "declare"}
    plan = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": f"compact-{rule}-cap{cap}",
            "model": {
                "stages": [
                    {"K": K0, "m": 100.0, "law": {"kind": "point", "r": 0.9}},
                    {"K": K1, "law": {"kind": "point", "r": 0.9}},
                ],
                "final": final_blk,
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
                     "segments": {"select": "all", "count": M}, "P": 2}],
        "stages": [
            {"k": 0, "T": T_seg, "L": L, "N": M, "spectra": "s0",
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
    table = {"schema": "vernier-prices/1", "name": "paper-lean-compact", "kind": "paper", "source": "unit test",
             "units": {"pass_sample": {"b": 1.0}, "sum_term": {"b": 1.0}, "child_term": {"b": 1.0}}}
    return {"plan": plan, "price_table": table}, C.certify(plan, price_table=table)


@pytest.fixture(scope="module")
def n4_tf():
    return _make_compact_cert(rule="theoremF", cap=None)


@pytest.fixture(scope="module")
def n4_cap():
    return _make_compact_cert(rule="union", cap=10 ** 12)


@pytest.fixture(scope="module")
def n4_tf_cap():
    return _make_compact_cert(rule="theoremF", cap=10 ** 12)


def _make_maxplus_cert(delta, J=0, Jc=0, cap=None):
    N, T_seg = 16, 3600.0
    L = N * T_seg
    K0 = 1024.0
    alpha = 0.01
    alpha_base = 0.008 if cap else alpha
    x = C.maxplus_final_threshold(K0, N, 4 * N, delta[0], delta[1], alpha_base, J=J, Jc=Jc)
    wnd = {"delta": list(delta), "J": J}
    if J > 0:
        wnd["J_cells"] = Jc
    sel = {"kind": "union_final", "x": x, "alpha": alpha}
    if cap is not None:
        sel["cap"] = {"per_tile": cap, "overflow": "declare"}
    plan = {
        "schema": "vernier-plan/1",
        "meta": {
            "name": f"maxplus-{delta}-J{J}",
            "model": {
                "stages": [{
                    "K": K0,
                    "law": {"kind": "point", "r": 0.9, "lemma": "maxplus synthetic capture"},
                    "units_eval": {"maxplus_cell": float((1 + J) * (N - 1))},
                }],
                "fixed": {"units": {"pass_sample": 2.0 * 1480.0 * L}},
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
                     "segments": {"select": "all", "count": N}, "P": 2}],
        "stages": [{
            "k": 0, "T": T_seg, "L": L, "N": N, "spectra": "s0",
            "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
            "wander": wnd,
            "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
            "select": sel,
        }],
        "rng": {"seed": 20261217, "generator": "philox4x32-10"},
    }
    table = {"schema": "vernier-prices/1", "name": "paper-maxplus-test", "kind": "paper", "source": "unit test",
             "units": {"pass_sample": {"b": 1.0}, "maxplus_cell": {"b": 1.0}}}
    return C.certify(plan, price_table=table)


@pytest.fixture(scope="module")
def mp_delta():
    return _make_maxplus_cert([1, 1], J=0)


@pytest.fixture(scope="module")
def mp_jump():
    return _make_maxplus_cert([1, 1], J=1, Jc=8)


@pytest.fixture(scope="module")
def mp_jump_cap():
    return _make_maxplus_cert([1, 1], J=1, Jc=8, cap=100)


def test_numbers_exact_recursion(n4):
    _, c = n4
    x = LE.numbers(c)
    K = len(x["NB"]) - 1
    assert x["NB"][K] * x["q"][K] <= x["alpha"]
    assert x["E"][0] == x["NB"][0]
    for k in range(K):
        assert x["E"][k + 1] == x["m"][k] * x["Sv"][k]
        assert x["Sv"][k] == min(x["NB"][k] * x["q"][k], x["E"][k])
    total = x["c0"] + sum(a * e + b * s for a, b, e, s in zip(x["a"], x["b"], x["E"], x["Sv"]))
    assert total <= x["C"]
    # Lean prices children with the worst-case m: never below the certificate's expected cost
    assert x["C"] >= Fraction(c["cost"]["E0_b_incl"]) * Fraction(999999, 1000000)


def test_emitted_text_final_union(n4):
    _, c = n4
    ns, text = LE.emit(c)
    assert ns == "I" + c["plan_sha256"][:8]
    assert "GwReach.design_guarantee" in text and "sorry" not in text and "native_decide" not in text
    assert text.count("lemma sv_") == len(c["q14"]["bank"])


def test_emitted_text_theoremF(n4_tf):
    _, c = n4_tf
    assert c["size"]["terms"][0]["kind"] == "theoremF_pairs"
    x = LE.numbers(c)
    assert x["size"]["primary"] == "theoremF_pairs"
    assert x["size"]["size_total"] <= x["alpha"]
    ns, text = LE.emit(c)
    assert "def IsDesc" in text and "lemma rsurv_ancestor" in text and "theorem guarantee" in text
    assert "sorry" not in text and "native_decide" not in text


def test_emitted_text_cap_markov(n4_cap, n4_tf_cap):
    for _, c in (n4_cap, n4_tf_cap):
        x = LE.numbers(c)
        assert len(x["size"]["caps"]) == 1
        assert x["size"]["size_total"] <= x["alpha"]
        _, text = LE.emit(c)
        assert "def ralarmCap" in text and "PruneTree.markov_cost" in text and "lemma exp_surv_bound" in text
        assert "sorry" not in text and "native_decide" not in text


def test_emitted_text_delta_and_jump(mp_delta, mp_jump, mp_jump_cap):
    for c, want_j, want_cap in ((mp_delta, False, False), (mp_jump, True, False), (mp_jump_cap, True, True)):
        x = LE.numbers(c)
        assert x["size"]["primary"] == "delta_tracks"
        assert (x["size"]["trJ"] is not None) == want_j
        assert bool(x["size"]["caps"]) == want_cap
        assert x["size"]["size_total"] <= x["alpha"]
        _, text = LE.emit(c)
        assert "tr0r" in text and "qtrr" in text and "lemma qK_bound" in text
        assert ("trJr" in text) == want_j
        assert ("ralarmCap" in text) == want_cap
        assert "sorry" not in text and "native_decide" not in text


_LEAN_STATUS = LE.project_status()
lean_ready = pytest.mark.skipif(_LEAN_STATUS not in ("ready", "unbuilt"),
                                reason=f"Lean toolchain / project not set up ({_LEAN_STATUS}): {LE.SETUP_HINT}")


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(900)
@pytest.mark.parametrize("kind", ["final_union", "theoremF_pairs", "cap_markov", "theoremF_cap",
                                  "delta_tracks", "delta_jump", "delta_jump_cap"])
def test_lean_instance_builds_and_clean_axioms(kind, n4, n4_tf, n4_cap, n4_tf_cap, mp_delta, mp_jump, mp_jump_cap):
    cert_map = {
        "final_union": n4[1],
        "theoremF_pairs": n4_tf[1],
        "cap_markov": n4_cap[1],
        "theoremF_cap": n4_tf_cap[1],
        "delta_tracks": mp_delta,
        "delta_jump": mp_jump,
        "delta_jump_cap": mp_jump_cap,
    }
    r = LE.check(cert_map[kind], name=f"Test_{kind}", timeout=600)
    assert r["ok"], f"Lean check failed for {kind}:\n{r['log']}"
    assert set(r["axioms"]) <= LE.STD_AXIOMS and "sorryAx" not in r["axioms"]


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(900)
def test_cli_certify_and_lean_emit_check(tmp_path, capsys):
    """End to end on a small plan: `vernier certify` -> `vernier lean-emit --check` (lake compiles the instance)."""
    from vernier import cli
    (doc, _) = _make_compact_cert()
    plan_path = tmp_path / "small.plan.json"
    plan_path.write_text(json.dumps(doc["plan"]))
    prices_path = tmp_path / "prices.json"
    prices_path.write_text(json.dumps(doc["price_table"]))
    cert_path = tmp_path / "small.cert.json"
    assert cli.main(["certify", str(plan_path), "--prices", str(prices_path), "-o", str(cert_path)]) == 0
    lean_path = tmp_path / "small.lean"
    assert cli.main(["lean-emit", str(cert_path), "-o", str(lean_path), "--check", "--name", "TestCli"]) == 0
    out = capsys.readouterr().out
    assert "Lean check OK" in out and "Vernier.TestCli.guarantee" in out
    assert "GwReach.design_guarantee" in lean_path.read_text()


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(900)
def test_lean_rejects_wrong_arithmetic(n4):
    """Lean really checks the numbers: the same instance with alpha lowered 1000x must fail to compile."""
    _, c = n4
    r = LE.check(c, name="TestNeg0", timeout=600)  # builds the project if needed
    assert r["ok"], r["log"]
    ns, text = LE.emit(c, name="TestNeg")
    m = re.search(r"noncomputable def alphar : ℝ≥0 := (.*)\n", text)
    assert m
    bad = text.replace(m.group(0), f"noncomputable def alphar : ℝ≥0 := ({m.group(1)}) / 1000\n")
    proj = LE.default_project()
    path = Path(proj) / "VernierInst" / "TestNeg.lean"
    path.write_text(bad)
    try:
        res = LE._lake(["env", "lean", os.path.relpath(path, proj)], proj, 600)
    finally:
        path.unlink(missing_ok=True)
    assert res.returncode != 0 and re.search(r":\d+:\d+: error", res.stdout + res.stderr)


def test_lean_emit_refuses_planner_certificates(n4):
    """Planner/atlas certificates without meta.lean_inputs lack the bank bounds and unit rates
    of the instance: refused, not mis-emitted."""
    _, c = n4
    bad = json.loads(json.dumps(c))
    bad["meta"]["certifier"] = "planner"
    with pytest.raises(ValueError, match="lean_inputs"):
        LE.emit(bad)
