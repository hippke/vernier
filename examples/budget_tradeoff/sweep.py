# SPDX-License-Identifier: GPL-3.0-or-later
"""Budget-tradeoff sweep helper for examples/budget_tradeoff.ipynb."""
from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Any

import vernier
from vernier import planner, planner_shapes, prices
from vernier._design import DEFAULT_GPU_CORE_EQUIV

DATA_DIR = Path(__file__).resolve().parent / "data"
SWEEP_PATH = DATA_DIR / "tradeoff_sweep.json"

# One-year directed search for Cas A on the full 20-1500 Hz box (H1+L1, 75% duty)
DEFAULT_CPU_BUDGETS: tuple[tuple[str, float], ...] = (
    ("30 core-s", 30.0),
    ("5 core-min", 300.0),
    ("1 core-hour", 3600.0),
    ("10 core-hours", 3.6e4),
    ("100 core-hours", 3.6e5),
    ("1000 core-hours", 3.6e6),
    ("1e4 core-hours", 3.6e7),
    ("1e5 core-hours", 3.6e8),
    ("1e6 core-hours", 3.6e9),
    ("1e7 core-hours", 3.6e10),
    ("1e8 core-hours", 3.6e11),
    ("1e9 core-hours", 3.6e12),
)

DEFAULT_GPU_BUDGETS: tuple[tuple[str, float], ...] = (
    ("1 gpu-s", 1.0),
    ("10 gpu-s", 10.0),
    ("1 gpu-min", 60.0),
    ("10 gpu-min", 600.0),
    ("1 gpu-hour", 3600.0),
    ("10 gpu-hours", 3.6e4),
    ("100 gpu-hours", 3.6e5),
    ("1000 gpu-hours", 3.6e6),
    ("1e4 gpu-hours", 3.6e7),
    ("1e5 gpu-hours", 3.6e8),
)

# Measured reference points from docs/performance.md (one-year Cas A 20-1500 Hz box:
# NVIDIA A100 40 GiB vs 1 core of an AMD EPYC 4565P at 4.3 GHz)
MEASURED_CPU_GPU_POINTS: list[dict[str, Any]] = [
    {"label": "D90=17", "depth_meas": 17.0, "cpu_core_s": 43.0, "a100_s": 5.0},
    {"label": "D90=37.2", "depth_meas": 37.2, "cpu_core_s": 3.9 * 3600.0, "a100_s": 15.0 * 60.0},
    {"label": "D90=49.1", "depth_meas": 49.1, "cpu_core_s": 92.0 * 3600.0, "a100_s": 3.0 * 3600.0},
    {"label": "D90=81.2", "depth_meas": 81.2, "cpu_core_s": 7700.0 * 3600.0, "a100_s": 130.0 * 3600.0},
    {"label": "D90=135.5", "depth_meas": 135.5, "cpu_core_s": 8.3e6 * 3600.0, "a100_s": 2.0e5 * 3600.0},
]


def stage_short_code(stage: dict[str, Any]) -> str:
    """Return the compact paper stage symbol (Is, It, Cs, Ct, Vt)."""
    kind = stage["combine"]
    if kind == "INCOH_TREE":
        return "Is"
    if kind == "INCOH_DIRECT":
        return "It"
    if kind == "COH_DIRECT":
        return "Cs"
    if kind == "COH_SEGCOMB":
        return "Ct"
    if kind == "MAXPLUS_TRACK":
        return "Vt"
    return kind[:2]


def extract_design_record(
    budget_str: str,
    design: vernier.Design,
    plan_wall_s: float,
    *,
    gpu_core_equiv: float | None = None,
) -> dict[str, Any]:
    """Serialise the key fields of a planned Design for plotting and tables."""
    stages_out = []
    for st in design.stages:
        stages_out.append(
            {
                "k": int(st["k"]),
                "code": stage_short_code(st),
                "combine": str(st["combine"]),
                "variant": str(st["variant"]),
                "lattice": str(st["lattice"]),
                "N": int(st["N"]),
                "T_s": float(st["T_s"]),
                "L_s": float(st["L_s"]),
                "threshold": float(st["threshold"]),
            }
        )
    cost = design.cost
    core_s = float(cost.get("core_s", 0.0))
    gpu_s_est = float(cost["gpu_s_est"]) if "gpu_s_est" in cost else (
        core_s / gpu_core_equiv if gpu_core_equiv else None
    )
    return {
        "budget": budget_str,
        "device": design.device,
        "shape": design.shape,
        "depth_cert": float(design.depth) if design.depth is not None else None,
        "false_alarm_bound": float(design.certificate.false_alarm_bound) if design.certificate else None,
        "cost_core_s": core_s,
        "gpu_s_est": gpu_s_est,
        "cost_b_incl": float(cost.get("b_incl", 0.0)),
        "ram_gib": float(design.ram_bytes) / float(1 << 30),
        "n_tiles": int(design.n_tiles),
        "n_stages": int(design.n_stages),
        "ladder_codes": " ".join(s["code"] for s in stages_out),
        "stages": stages_out,
        "plan_wall_s": round(float(plan_wall_s), 3),
    }


def compute_tradeoff_sweep(
    *,
    cpu_budgets: tuple[tuple[str, float], ...] = DEFAULT_CPU_BUDGETS,
    gpu_budgets: tuple[tuple[str, float], ...] = DEFAULT_GPU_BUDGETS,
    time_limit_s: float = 5.0,
    save_path: Path | None = None,
) -> dict[str, Any]:
    """Plan certified designs across CPU and GPU budgets for the 1-year Cas A box."""
    tbl = prices.resolve_table("paper-M2")
    box = planner_shapes.REF_BOX
    layout = planner_shapes.REF_DATA_LAYOUT
    max_ram = planner.default_max_ram_bytes()

    cpu_rows: list[dict[str, Any]] = []
    for label, bud_s in cpu_budgets:
        t0 = time.monotonic()
        pdoc, cdoc, rdoc = planner.plan(
            box,
            layout,
            bud_s,
            prices=tbl,
            objective="core_s",
            max_ram_bytes=max_ram,
            time_limit_s=time_limit_s,
        )
        d = vernier.Design(pdoc, vernier.Certificate(cdoc), rdoc, device="cpu", validate=False)
        rec = extract_design_record(label, d, time.monotonic() - t0)
        cpu_rows.append(rec)
        print(
            f"  [CPU] {label:>16s} -> {rec['shape']:18s} "
            f"D90={rec['depth_cert']:6.2f}  [{rec['ladder_codes']}]  ({rec['plan_wall_s']:.2f}s)",
            flush=True,
        )

    gpu_rows: list[dict[str, Any]] = []
    for label, bud_gpu_s in gpu_budgets:
        t0 = time.monotonic()
        pdoc, cdoc, rdoc = planner.plan(
            box,
            layout,
            bud_gpu_s * DEFAULT_GPU_CORE_EQUIV,
            prices=tbl,
            objective="core_s",
            max_ram_bytes=max_ram,
            time_limit_s=time_limit_s,
        )
        rdoc = dict(rdoc)
        rdoc["gpu_core_equiv"] = DEFAULT_GPU_CORE_EQUIV
        d = vernier.Design(pdoc, vernier.Certificate(cdoc), rdoc, device="gpu", validate=False)
        rec = extract_design_record(label, d, time.monotonic() - t0, gpu_core_equiv=DEFAULT_GPU_CORE_EQUIV)
        gpu_rows.append(rec)
        print(
            f"  [GPU] {label:>16s} -> {rec['shape']:18s} "
            f"D90={rec['depth_cert']:6.2f}  [{rec['ladder_codes']}]  ({rec['plan_wall_s']:.2f}s)",
            flush=True,
        )

    w0, w1 = layout["window_gps"]
    result = {
        "target": {
            "name": "Cas A (reference 1-year box)",
            "band_hz": [float(box["f"][0]), float(box["f"][1])],
            "duration_days": round((float(w1) - float(w0)) / 86400.0, 2),
            "duty": float(layout.get("duty", 0.75)),
            "age_yr": 330.0,
            "detectors": list(layout["detectors"]),
            "price_set": tbl["name"],
            "gpu_core_equiv": float(DEFAULT_GPU_CORE_EQUIV),
        },
        "vernier_version": vernier.__version__,
        "cpu": cpu_rows,
        "gpu": gpu_rows,
        "measured_cpu_gpu_ref": MEASURED_CPU_GPU_POINTS,
    }
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def load_saved_sweep() -> dict[str, Any]:
    """Load the precomputed budget-tradeoff sweep JSON."""
    return json.loads(SWEEP_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    res = compute_tradeoff_sweep(save_path=SWEEP_PATH)
    print(f"Saved {len(res['cpu'])} CPU and {len(res['gpu'])} GPU designs to {SWEEP_PATH}")
