# SPDX-License-Identifier: GPL-3.0-or-later
"""Verification of all paper Lean 4 libraries in lean/ (GWCeiling, GwQ1..GwQ9, Hitting, GwReach, PruneTree).

Fast structural checks (library manifest, zero sorry/native_decide/custom axioms in source, Axioms.lean coverage)
always run in `make test`. The `@pytest.mark.lean` test builds any unbuilt library (when Mathlib is cached) and
runs `lake env lean Axioms.lean`, checking every printed theorem uses only Lean's three standard axioms.
"""
import os
import re
from pathlib import Path

import pytest

from vernier import lean_emit as LE

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"

LIBRARIES = (
    "PruneTree",
    "GwReach",
    "GwQ1",
    "GwQ2",
    "GwQ4",
    "GwQ5",
    "GwQ6",
    "GwQ7",
    "GwQ8",
    "GwQ9",
    "GWCeiling",
    "Hitting",
)

PAPER_THEOREMS = (
    "GwQ8.q1_gauss_kernel",
    "GwQ6.q2_D90_lt_dft",
    "GwQ1.law_norm_sq_add_eq_ncx2",
    "GwQ7.theoremA_iso",
    "GwQ9.impossible_lt_nine_tenths",
    "GWCeiling.Q11.theoremP_expected_cost",
    "GWCeiling.frame_capped_bound",
    "GWCeiling.Q13.ops_power_lt",
    "GWCeiling.Q12.power_lt_of_cert_region",
    "GWCeiling.Q11.theoremS2_expected_cost",
    "GWCeiling.Q13.opsS2_power_lt",
    "GWCeiling.Q13.SLProg.sl_with_dec_power_lt",
    "GWCeiling.Morgenstern.morgenstern_dft_real",
    "GWCeiling.Morgenstern.burgisser_lotz_approx_bank_real",
    "GwReach.design_guarantee",
    "GwReach.r8_S2_1e16_full",
    "PhaseCollapse.MTree.prefix_collapse",
    "Hitting.hitProbG_le_tail",
    "PruneTree.r_detection",
    "PruneTree.markov_cost",
)


def _strip_lean_comments(text: str) -> str:
    """Remove Lean block comments (/- ... -/, nested) and line comments (-- ...)."""
    out = []
    i, n = 0, len(text)
    while i < n:
        if text[i : i + 2] == "--":
            j = text.find("\n", i)
            i = n if j == -1 else j
        elif text[i : i + 2] == "/-":
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if text[j : j + 2] == "/-":
                    depth += 1
                    j += 2
                elif text[j : j + 2] == "-/":
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append(" ")
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def test_paper_libraries_present_and_declared():
    lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    for lib in LIBRARIES:
        assert f'name = "{lib}"' in lakefile, f"missing [[lean_lib]] {lib} in lean/lakefile.toml"
        assert (LEAN_DIR / f"{lib}.lean").is_file(), f"missing root file lean/{lib}.lean"
        assert (LEAN_DIR / lib).is_dir(), f"missing library directory lean/{lib}/"


def test_lean_no_sorry_or_native_decide_or_custom_axioms():
    forbidden = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", re.M)
    hits = []
    for dirpath, dirnames, filenames in os.walk(LEAN_DIR):
        dirnames[:] = [d for d in dirnames if d not in (".lake", "VernierInst")]
        for fn in sorted(filenames):
            if not fn.endswith(".lean"):
                continue
            fp = Path(dirpath) / fn
            cleaned = _strip_lean_comments(fp.read_text(encoding="utf-8"))
            for m in forbidden.finditer(cleaned):
                hits.append(f"{fp.relative_to(LEAN_DIR)}: {m.group(0).strip()}")
    assert not hits, f"forbidden Lean constructs found: {hits}"


def test_axioms_file_lists_all_paper_theorems():
    axioms_txt = (LEAN_DIR / "Axioms.lean").read_text(encoding="utf-8")
    for lib in LIBRARIES:
        if lib == "PruneTree":
            continue  # imported transitively via GwReach
        assert f"import {lib}" in axioms_txt, f"Axioms.lean missing `import {lib}`"
    for thm in PAPER_THEOREMS:
        assert f"#print axioms {thm}" in axioms_txt, f"Axioms.lean missing `#print axioms {thm}`"


def _lean_proj():
    return LE.default_project()


def _paper_lean_ready():
    proj = _lean_proj()
    if proj is None or LE.lake_path() is None:
        return "no-lake"
    lib = Path(proj) / ".lake" / "build" / "lib" / "lean"
    if all((lib / f"{name}.olean").is_file() for name in LIBRARIES):
        return "ready"
    ml = Path(proj) / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    return "unbuilt" if ml.is_file() else "no-mathlib"


_PAPER_STATUS = _paper_lean_ready()
paper_lean_ready = pytest.mark.skipif(
    _PAPER_STATUS not in ("ready", "unbuilt"),
    reason=f"Lean toolchain / Mathlib not set up ({_PAPER_STATUS}): {LE.SETUP_HINT}",
)


@pytest.mark.lean
@paper_lean_ready
@pytest.mark.timeout(7200)
def test_paper_libraries_build_and_standard_axioms_only():
    """All 12 paper Lean libraries build and every theorem in Axioms.lean uses only Lean's standard axioms."""
    proj = _lean_proj()
    assert proj is not None
    if _paper_lean_ready() == "unbuilt":
        res_build = LE._lake(["build"], proj, timeout=7000)
        assert res_build.returncode == 0, f"lake build failed:\n{(res_build.stdout + res_build.stderr)[-4000:]}"

    lib = Path(proj) / ".lake" / "build" / "lib" / "lean"
    for name in LIBRARIES:
        assert (lib / f"{name}.olean").is_file(), f"missing compiled {name}.olean after lake build"

    res = LE._lake(["env", "lean", "Axioms.lean"], proj, timeout=600)
    out = res.stdout + res.stderr
    assert res.returncode == 0, f"Axioms.lean failed:\n{out[-4000:]}"
    assert not re.search(r":\d+:\d+: error", out), f"Lean errors in Axioms.lean:\n{out[-4000:]}"

    seen = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        name = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        seen[name] = axs
        assert axs <= LE.STD_AXIOMS, f"{name} uses non-standard axioms: {sorted(axs - LE.STD_AXIOMS)}"
        assert "sorryAx" not in axs

    for thm in PAPER_THEOREMS:
        assert thm in seen, f"expected paper theorem {thm} not printed by Axioms.lean"
    assert len(seen) >= 100
