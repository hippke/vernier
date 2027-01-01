# SPDX-License-Identifier: GPL-3.0-or-later
"""Helpers and precomputed Lean 4 check outputs for examples/certificate_lean.ipynb."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import time
from typing import Any

import vernier
from vernier import lean_emit

DATA_DIR = Path(__file__).resolve().parent / "data"
CHECKS_PATH = DATA_DIR / "lean_checks.json"

DEFAULT_ATLAS_ROW_ID = "sj-n2-e1200-r0-n2_k5_ss1_sub4_z0"


def build_demo_design() -> vernier.Design:
    """Plan a small certified search used in the certificate walkthrough."""
    data = vernier.Data.synthetic((200.0, 200.5), duration_days=5.0, sqrt_sn=1.0, seed=42)
    target = vernier.Target(
        ra="23h23m27.9s",
        dec="+58d48m42s",
        f=(200.0, 200.5),
        age_yr=330.0,
        name="Synthetic Cas A",
    )
    return vernier.plan_search(target, data, budget="1 core-s", device="cpu", time_limit_s=10.0)


def tamper_alpha_in_cert(cert_doc: dict[str, Any], factor: float = 1e-3) -> dict[str, Any]:
    """Return a copy of ``cert_doc`` with ``alpha`` tightened by ``factor`` (invalidating the size bound)."""
    bad = copy.deepcopy(cert_doc)
    bad["alpha"] = float(bad["alpha"]) * float(factor)
    return bad


def tamper_alpha_in_lean(lean_src: str) -> tuple[str, str, str]:
    """Shrink ``def alpha`` in an emitted Lean file by 1000x so Lean itself must reject the proof."""
    lines = lean_src.splitlines()
    old_line = ""
    new_line = ""
    out_lines = []
    for ln in lines:
        if ln.startswith("noncomputable def alphar ") or ln.startswith("noncomputable def alpha ") or ln.startswith("def alpha "):
            old_line = ln
            # Replace e.g. ((1 : ℝ≥0) / 100) with ((1 : ℝ≥0) / 100000)
            new_line = ln.replace("/ 100)", "/ 100000)")
            if new_line == old_line:
                lhs = ln.split(":=", 1)[0]
                new_line = f"{lhs}:= ((1 : ℝ≥0) / 100000)"
            out_lines.append(new_line)
        else:
            out_lines.append(ln)
    if not old_line:
        raise RuntimeError("could not find 'def alpha' line in emitted Lean source")
    return "\n".join(out_lines) + "\n", old_line, new_line


def _clean_lean_log(raw_log: str) -> str:
    clean_lines = []
    for ln in raw_log.splitlines():
        for marker in ("VernierInst/", "GwReach/", "PruneTree/"):
            idx = ln.find(marker)
            if idx >= 0:
                ln = ln[idx:]
                break
        clean_lines.append(ln)
    return "\n".join(clean_lines).strip()


def run_lean_checks(*, save_path: Path | None = None) -> dict[str, Any]:
    """Emit and Lean-check a freshly planned certificate, an atlas row, and a tampered Lean file."""
    import os
    import subprocess

    design = build_demo_design()
    assert design.certificate is not None
    cert_plan = design.certificate.raw

    atlas = vernier.atlas()
    atlas_entry = atlas.best(max_cost=1e12)
    cert_atlas = atlas_entry.raw["cert"]

    results: dict[str, Any] = {
        "vernier_version": vernier.__version__,
        "hardware": "Intel desktop CPU, 1 E-core (Lean 4 v4.37.0-rc1)",
        "atlas_row_id": atlas_entry.id,
        "cases": {},
    }

    for label, cdoc in [
        ("planned_valid", cert_plan),
        ("atlas_valid", cert_atlas),
    ]:
        ns, lean_src = lean_emit.emit(cdoc)
        t0 = time.monotonic()
        chk = lean_emit.check(cdoc)
        wall = time.monotonic() - t0
        results["cases"][label] = {
            "ok": bool(chk["ok"]),
            "namespace": str(ns),
            "alpha": float(cdoc["alpha"]),
            "false_alarm_bound": float(cdoc["size"]["total"]["hi"]),
            "depth": float(cdoc["power"]["D_P"]),
            "plan_sha256": str(cdoc["plan_sha256"]),
            "axioms": list(chk.get("axioms", [])),
            "wall_s": round(wall, 2),
            "lean_line_count": len(lean_src.splitlines()),
            "lean_excerpt": "\n".join(lean_src.splitlines()[:45]),
            "log": _clean_lean_log(str(chk.get("log", ""))),
        }

    # Layer 1: Python emitter refuses tampered JSON certificate
    bad_cert = tamper_alpha_in_cert(cert_plan, factor=1e-3)
    emitter_err = ""
    try:
        lean_emit.emit(bad_cert)
    except ValueError as exc:
        emitter_err = str(exc)

    # Layer 2: Directly tamper def alpha in the emitted .lean source and run `lake env lean`
    ns_valid, valid_lean = lean_emit.emit(cert_plan)
    tampered_lean, old_ln, new_ln = tamper_alpha_in_lean(valid_lean)
    proj_dir = Path(os.environ.get("VERNIER_LEAN_PROJECT", lean_emit.default_project()))
    inst_dir = proj_dir / "VernierInst"
    inst_dir.mkdir(parents=True, exist_ok=True)
    bad_file = inst_dir / f"{ns_valid}_tampered.lean"
    t0 = time.monotonic()
    try:
        bad_file.write_text(tampered_lean, encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", str(bad_file.relative_to(proj_dir))],
            cwd=str(proj_dir),
            capture_output=True,
            text=True,
            timeout=120,
        )
        wall = time.monotonic() - t0
        raw_log = (proc.stdout or "") + (proc.stderr or "")
        ok_bad = proc.returncode == 0
    finally:
        if bad_file.exists():
            bad_file.unlink()

    results["cases"]["planned_tampered_alpha"] = {
        "ok": bool(ok_bad),
        "namespace": str(ns_valid),
        "alpha": float(bad_cert["alpha"]),
        "false_alarm_bound": float(cert_plan["size"]["total"]["hi"]),
        "depth": float(cert_plan["power"]["D_P"]),
        "plan_sha256": str(cert_plan["plan_sha256"]),
        "emitter_error": emitter_err,
        "old_alpha_line": old_ln,
        "new_alpha_line": new_ln,
        "axioms": [],
        "wall_s": round(wall, 2),
        "log": _clean_lean_log(raw_log),
    }

    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    return results


def load_saved_checks() -> dict[str, Any]:
    """Load the precomputed Lean 4 verification outputs."""
    return json.loads(CHECKS_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    out = run_lean_checks(save_path=CHECKS_PATH)
    for name, info in out["cases"].items():
        print(f"  {name:24s}: ok={info['ok']}  alpha={info['alpha']:g}  P_FA<={info['false_alarm_bound']:.4g}  wall={info['wall_s']:.2f}s  axioms={info['axioms']}")
