# SPDX-License-Identifier: GPL-3.0-or-later
"""Lean instances of planner and atlas certificates (meta.lean_inputs, vernier.lean_record, docs/lean.md).

The exact-arithmetic tests always run. The tests marked `lean` compile instances with `lake env lean` (~4 s each) and
skip without a Lean toolchain / Mathlib build (set up once: cd lean && lake exe cache get && lake build)."""
import json
import os
import re
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import pytest

from vernier import lean_emit as LE
from vernier import lean_record as LR

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "python" / "vernier" / "data" / "frontier.jsonl"
ROW = "unify-0249"          # azf_zoom, 2 stages: ancestor-pair survivor bound (final) + cap Markov term at stage 0


def _rows():
    with open(ATLAS) as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


@pytest.fixture(scope="module")
def row_cert():
    return LE.load_cert(str(ATLAS), row=ROW)


def _cert_with_basis(basis):
    for r in _rows():
        li = (r.get("cert") or {}).get("meta", {}).get("lean_inputs") or {}
        if any(e.get("basis") == basis for e in li.get("surv", [])):
            return r["cert"]
    pytest.skip(f"no atlas row with a {basis} survivor bound")


@pytest.fixture(scope="module")
def triple_cert():
    return _cert_with_basis("triple")


@pytest.fixture(scope="module")
def chain_cert():
    return _cert_with_basis("chain")


def test_certified_atlas_rows_carry_a_lean_record():
    """Every certified row carries a planner certificate with a supported meta.lean_inputs whose exact size sum <= alpha."""
    n = 0
    for r in _rows():
        if not r.get("certified"):
            continue
        assert "cert" in r, f"certified row missing cert: {r['id']}"
        n += 1
        li = r["cert"]["meta"]["lean_inputs"]
        assert li["version"] == LR.VERSION
        assert "unsupported" not in li, (r["id"], li["unsupported"])
        x = LR.size_terms_exact(li, r["cert"]["alpha"])
        assert x["ok"], (r["id"], float(x["total"]))
    # 5 rows certify no depth under the executed-provider sigma (733 -> 728); the joint off-bin law withdrew 13 (-> 715);
    # the 50 'h' rows do not run the lattice they were certified with (-> 665)
    assert n >= 665


def test_stored_atlas_certificate_is_reproduced(row_cert):
    """The certificate stored in the atlas row is what the planner computes for it now (up to created_utc). Run in a
    fresh interpreter: planner certificate numbers can depend on earlier in-process kernel runs (see the MR notes)."""
    import subprocess
    import sys
    code = ("import json, sys; from vernier import lean_record as LR, lean_emit as LE; "
            f"row = [r for r in map(json.loads, open({str(ATLAS)!r})) if r['id'] == {ROW!r}][0]; "
            "json.dump(LR.atlas_row_certificate(row), sys.stdout)")
    from vernier import retained as R
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python") + os.pathsep + os.environ.get("PYTHONPATH", ""),
               VERNIER_RETAINED_LAW=R.of_cert(row_cert))     # reproduce under the certificate's own retained-power law
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, env=env, timeout=600)
    assert r.returncode == 0, r.stderr[-2000:]
    a, b = json.loads(r.stdout), json.loads(json.dumps(row_cert))
    a.pop("created_utc"), b.pop("created_utc")
    assert a == b


def test_numbers_planner_exact(row_cert):
    x = LE.numbers(row_cert)
    li = row_cert["meta"]["lean_inputs"]
    assert x["planner"] and len(x["NB"]) == len(row_cert["q14"]["bank"]) == 2
    assert x["NB"][1] == Fraction(li["bank"][1]) and x["m"] == [int(li["child"][0])]
    # survivor bounds: stage 0 tail, stage 1 ancestor pair; E_1 = m_0 Sv_0
    assert [w["basis"] for w in x["surv"]] == ["tail", "pair"]
    assert x["E"][1] == x["m"][0] * x["Sv"][0]
    assert x["Sv"][1] >= x["NB"][0] * Fraction(li["surv"][1]["desc"]) * LE.frac(li["surv"][1]["p"])
    assert x["final"] == "markov" and x["caps"] == [(0, li["caps"][0]["cap"])]
    assert x["size_total"] <= x["alpha"] == Fraction("0.01")
    assert x["C"] >= x["c0"] + x["a"][0] * x["E"][0]
    # the Lean size bound is no larger than the certificate's own size total
    assert x["size_total"] <= LE.frac(row_cert["size"]["total"]["hi"])


def test_perturbed_record_is_refused(row_cert):
    """A planner record whose numbers do not give size <= alpha is refused before Lean (and Lean would reject it)."""
    bad = json.loads(json.dumps(row_cert))
    bad["meta"]["lean_inputs"]["surv"][1]["p"] = str(Decimal(row_cert["meta"]["lean_inputs"]["surv"][1]["p"]) * 1000)
    with pytest.raises(ValueError, match="exceeds alpha"):
        LE.numbers(bad)
    old = json.loads(json.dumps(row_cert))
    del old["meta"]["lean_inputs"]
    with pytest.raises(ValueError, match="lean_inputs"):
        LE.emit(old)
    uns = json.loads(json.dumps(row_cert))
    uns["meta"]["lean_inputs"] = {"version": LR.VERSION, "unsupported": "stage 0: no finite bank bound"}
    with pytest.raises(ValueError, match="no finite bank bound"):
        LE.emit(uns)


def test_emitted_text_planner(row_cert, triple_cert, chain_cert):
    _, text = LE.emit(row_cert, name="TextRow")
    assert "import GwReach.Planner" in text and "surv_pair_u" in text and "capSet_0" in text
    assert "alarm_le_surv_u" in text and "sorry" not in text and "native_decide" not in text
    _, text = LE.emit(triple_cert, name="TextTriple")
    assert "surv_triple_u" in text and "Tset_" in text
    _, text = LE.emit(chain_cert, name="TextChain")
    assert "surv_chain_u" in text and "IsChainR" in text


_LEAN_STATUS = LE.project_status()
lean_ready = pytest.mark.skipif(_LEAN_STATUS not in ("ready", "unbuilt"),
                                reason=f"Lean toolchain / project not set up ({_LEAN_STATUS}): {LE.SETUP_HINT}")


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(900)
def test_atlas_row_round_trip_cli(capsys):
    """`vernier lean-emit --row ID --check` (packaged atlas): the stored atlas certificate compiles in Lean."""
    from vernier import cli
    assert cli.main(["lean-emit", "--row", ROW, "--check", "--name", "TestAtlasRow"]) == 0
    out = capsys.readouterr().out
    assert "Lean check OK" in out and "Vernier.TestAtlasRow.guarantee" in out


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(900)
@pytest.mark.parametrize("basis", ["triple", "chain"])
def test_triple_and_chain_instances_check(basis):
    r = LE.check(_cert_with_basis(basis), name=f"TestAtlas_{basis}", timeout=600)
    assert r["ok"], r["log"]
    assert set(r["axioms"]) <= LE.STD_AXIOMS


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(1200)
def test_planner_certificate_round_trip(tmp_path):
    """A fresh `vernier plan` certificate (reference box, 1e10 b) carries a Lean record; written to disk, read back
    and checked in Lean."""
    from vernier import planner, planner_shapes as ps
    _, cdoc, _ = planner.plan(ps.REF_BOX, ps.REF_DATA_LAYOUT, 1e10, prices="paper-V2", objective="b_incl",
                              time_limit_s=60)
    assert "unsupported" not in cdoc["meta"]["lean_inputs"]
    path = tmp_path / "planner.cert.json"
    path.write_text(json.dumps(cdoc))
    r = LE.check(LE.load_cert(str(path)), name="TestPlannerCert", timeout=600)
    assert r["ok"], r["log"]


@pytest.mark.lean
@lean_ready
@pytest.mark.timeout(900)
def test_lean_rejects_wrong_planner_arithmetic(row_cert):
    """Lean checks the planner numbers: the atlas instance with alpha lowered 1000x must fail to compile."""
    r = LE.check(row_cert, name="TestAtlasNeg0", timeout=600)
    assert r["ok"], r["log"]
    _, text = LE.emit(row_cert, name="TestAtlasNeg")
    m = re.search(r"noncomputable def alphar : ℝ≥0 := (.*)\n", text)
    assert m
    bad = text.replace(m.group(0), f"noncomputable def alphar : ℝ≥0 := ({m.group(1)}) / 1000\n")
    proj = LE.default_project()
    path = Path(proj) / "VernierInst" / "TestAtlasNeg.lean"
    path.write_text(bad)
    try:
        res = LE._lake(["env", "lean", os.path.relpath(path, proj)], proj, 600)
    finally:
        path.unlink(missing_ok=True)
    assert res.returncode != 0 and re.search(r":\d+:\d+: error", res.stdout + res.stderr)
