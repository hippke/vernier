# SPDX-License-Identifier: GPL-3.0-or-later
"""CPU vs. GPU parity and speed-up benchmark helper for examples/gpu.ipynb."""
from __future__ import annotations

import json
import os
from pathlib import Path
import time
from typing import Any

import vernier

DATA_DIR = Path(__file__).resolve().parent / "data"
BENCH_PATH = DATA_DIR / "gpu_bench.json"

# Reference benchmark of the published speed figure (one-year directed search, Cas A sky position, 20-1500 Hz,
# Gaussian noise with O3 gaps): injection-measured D90 vs. whole-search time of the same final plan set on one
# AMD EPYC 4565P core (4.3 GHz), one NVIDIA A100 40 GB and one RTX 5060 (3.4 GB VRAM budget); Vernier 0.2.0.
# Envelope points (deeper than every faster point). See docs/gpu.md and docs/performance.md.
DOC_REFERENCE_POINTS: dict[str, list[dict[str, float]]] = {
    "epyc_1core_s": [
        {"depth": 3.17, "time_s": 0.1818},
        {"depth": 5.39, "time_s": 0.9839},
        {"depth": 8.34, "time_s": 2.178},
        {"depth": 13.8, "time_s": 6.404},
        {"depth": 16.5, "time_s": 21.16},
        {"depth": 19.6, "time_s": 49.72},
        {"depth": 23.93, "time_s": 165.0},
        {"depth": 33.51, "time_s": 1241.0},
        {"depth": 37.95, "time_s": 4273.0},
        {"depth": 45.76, "time_s": 15450.0},
        {"depth": 55.33, "time_s": 132600.0},
        {"depth": 67.7, "time_s": 961500.0},
        {"depth": 74.91, "time_s": 2313000.0},
        {"depth": 84.86, "time_s": 11640000.0},
        {"depth": 94.99, "time_s": 51860000.0},
        {"depth": 113.24, "time_s": 466000000.0},
        {"depth": 113.56, "time_s": 473200000.0},
        {"depth": 127.87, "time_s": 2191000000.0},
        {"depth": 133.55, "time_s": 4144000000.0},
        {"depth": 135.56, "time_s": 9110000000.0},
        {"depth": 135.76, "time_s": 11360000000.0},
        {"depth": 137.56, "time_s": 84290000000.0},
    ],
    "a100_40gb_s": [
        {"depth": 3.17, "time_s": 0.1425},
        {"depth": 5.39, "time_s": 0.4031},
        {"depth": 8.34, "time_s": 0.902},
        {"depth": 13.8, "time_s": 2.473},
        {"depth": 16.5, "time_s": 5.734},
        {"depth": 19.6, "time_s": 12.66},
        {"depth": 23.93, "time_s": 26.34},
        {"depth": 33.51, "time_s": 127.6},
        {"depth": 37.95, "time_s": 402.2},
        {"depth": 45.76, "time_s": 2531.0},
        {"depth": 55.33, "time_s": 18790.0},
        {"depth": 67.7, "time_s": 28180.0},
        {"depth": 74.91, "time_s": 62890.0},
        {"depth": 84.86, "time_s": 187100.0},
        {"depth": 94.99, "time_s": 1722000.0},
        {"depth": 113.24, "time_s": 14690000.0},
        {"depth": 113.56, "time_s": 16080000.0},
        {"depth": 127.87, "time_s": 37050000.0},
        {"depth": 133.55, "time_s": 86190000.0},
        {"depth": 135.56, "time_s": 265900000.0},
        {"depth": 135.76, "time_s": 302400000.0},
        {"depth": 137.56, "time_s": 3092000000.0},
    ],
    "rtx5060_s": [
        {"depth": 3.17, "time_s": 0.1647},
        {"depth": 5.39, "time_s": 0.4464},
        {"depth": 8.34, "time_s": 1.274},
        {"depth": 13.8, "time_s": 3.798},
        {"depth": 16.5, "time_s": 12.74},
        {"depth": 19.6, "time_s": 24.66},
        {"depth": 23.93, "time_s": 51.61},
        {"depth": 33.51, "time_s": 256.2},
        {"depth": 37.95, "time_s": 1250.0},
        {"depth": 45.76, "time_s": 5044.0},
        {"depth": 55.33, "time_s": 41470.0},
        {"depth": 67.7, "time_s": 97010.0},
        {"depth": 74.91, "time_s": 232400.0},
        {"depth": 84.86, "time_s": 799400.0},
        {"depth": 94.99, "time_s": 4192000.0},
        {"depth": 113.24, "time_s": 53000000.0},
        {"depth": 113.56, "time_s": 74000000.0},
        {"depth": 127.87, "time_s": 145200000.0},
        {"depth": 133.55, "time_s": 249000000.0},
        {"depth": 135.76, "time_s": 653400000.0},
        {"depth": 137.56, "time_s": 7590000000.0},
    ],
}


def gpu_runtime_info() -> dict[str, Any]:
    """Return current Vernier CUDA availability and device metadata."""
    from vernier import _design

    avail = bool(_design._gpu_available())
    info: dict[str, Any] = {
        "cuda_available": avail,
        "gpu_budget_mb": os.environ.get("VERNIER_GPU_BUDGET_MB"),
        "gpu_exec_mode": os.environ.get("VERNIER_GPU_EXEC", "2"),
    }
    if avail:
        import subprocess

        try:
            out = subprocess.check_output(
                ["nvidia-smi", "--query-gpu=name,memory.total,compute_cap", "--format=csv,noheader"],
                text=True,
                timeout=5,
            ).strip()
            parts = [p.strip() for p in out.splitlines()[0].split(",")]
            info["gpu_name"] = parts[0]
            info["vram_total"] = parts[1]
            info["compute_cap"] = parts[2]
        except Exception:
            info["gpu_name"] = "CUDA GPU"
    return info


def run_gpu_benchmark(
    *,
    vram_budget_mb: int = 3000,
    save_path: Path | None = None,
) -> dict[str, Any]:
    """Run CPU vs. GPU parity, VRAM-budget, and timing benchmarks on the attached CUDA GPU."""
    os.environ["VERNIER_GPU_BUDGET_MB"] = str(int(vram_budget_mb))
    os.environ.setdefault("VERNIER_GPU_EXEC", "2")
    rt = gpu_runtime_info()
    if not rt["cuda_available"]:
        raise RuntimeError("No CUDA-enabled libvernier.so or GPU device available")

    # 1. CPU vs. GPU parity on a synthetic 5-day search with an injected CW signal
    data_par = vernier.Data.synthetic(
        (200.0, 200.5),
        duration_days=5.0,
        detectors=("H1", "L1"),
        T_sft=1800.0,
        sqrt_sn=1.0,
        duty=0.75,
        seed=42,
    )
    target_par = vernier.Target(
        ra="23h23m27.9s",
        dec="+58d48m42s",
        f=(200.0, 200.5),
        age_yr=330.0,
        name="Cas A (5 d parity)",
    )
    des_par = vernier.plan_search(target_par, data_par, budget="2 core-s", device="cpu", time_limit_s=10.0)
    tref = float(des_par.raw_plan["box"]["ref_time_gps"])
    inj = vernier.Injection.from_depth(
        depth=8.0,
        sqrt_sn=1.0,
        f=200.25,
        fd=-2.0e-10,
        cosi=0.6,
        psi=0.3,
        phi0=1.1,
        ref_time=tref,
    )
    ir_cpu = vernier.inject(des_par, data_par, [inj], device="cpu", threads=1)
    # Warm up CUDA context once before timed runs
    ir_gpu = vernier.inject(des_par, data_par, [inj], device="gpu", threads=1)

    c_cpu = ir_cpu.search_result.candidates.top(1)[0]
    c_gpu = ir_gpu.search_result.candidates.top(1)[0]
    parity = {
        "shape": des_par.shape,
        "n_stages": int(des_par.n_stages),
        "depth_cert": float(des_par.depth),
        "injected_f_hz": float(inj.f),
        "injected_depth": 8.0,
        "cpu_detected": bool(ir_cpu.detected[0]),
        "gpu_detected": bool(ir_gpu.detected[0]),
        "cpu_n_candidates": int(len(ir_cpu.search_result.candidates)),
        "gpu_n_candidates": int(len(ir_gpu.search_result.candidates)),
        "cpu_top_stat": float(c_cpu["stat"]),
        "gpu_top_stat": float(c_gpu["stat"]),
        "rel_stat_diff": abs(float(c_cpu["stat"]) - float(c_gpu["stat"])) / max(1.0, abs(float(c_cpu["stat"]))),
        "cpu_top_f_hz": float(c_cpu["f"]),
        "gpu_top_f_hz": float(c_gpu["f"]),
        "df_cpu_gpu_hz": abs(float(c_cpu["f"]) - float(c_gpu["f"])),
    }

    # 2. Measured CPU (1 core) vs. GPU wall-clock speed-up across 4 problem sizes
    # Span from small launch-overhead-limited runs to multi-second compute-bound runs
    cases = [
        ("5 d, 0.5 Hz (small)", (200.0, 200.5), 5.0, "2 core-s"),
        ("10 d, 2.0 Hz (medium)", (200.0, 202.0), 10.0, "10 core-s"),
        ("15 d, 3.0 Hz (medium-lg)", (200.0, 203.0), 15.0, "20 core-s"),
        ("20 d, 4.0 Hz (large)", (200.0, 204.0), 20.0, "30 core-s"),
    ]
    timing_rows: list[dict[str, Any]] = []
    for label, band, days, bud in cases:
        dat = vernier.Data.synthetic(
            band,
            duration_days=days,
            detectors=("H1", "L1"),
            T_sft=1800.0,
            sqrt_sn=1.0,
            duty=0.75,
            seed=101,
        )
        tgt = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=band, age_yr=330.0)
        des = vernier.plan_search(
            tgt,
            dat,
            budget=bud,
            device="cpu",
            shapes=["mtf", "fdmt_subcoh_zoom"],
            max_ram_gb=2.0,
            time_limit_s=10.0,
        )

        t0 = time.monotonic()
        r_cpu = des.run(dat, device="cpu", threads=1)
        t_cpu = time.monotonic() - t0

        t1 = time.monotonic()
        r_gpu = des.run(dat, device="gpu", threads=1)
        t_gpu = time.monotonic() - t1

        timing_rows.append(
            {
                "label": label,
                "band_hz": list(band),
                "duration_days": float(days),
                "budget": bud,
                "shape": des.shape,
                "n_stages": int(des.n_stages),
                "n_tiles": int(des.n_tiles),
                "depth_cert": float(des.depth),
                "ram_mib": round(float(des.ram_bytes) / float(1 << 20), 1),
                "cpu_1core_s": round(t_cpu, 4),
                "gpu_s": round(t_gpu, 4),
                "speedup": round(t_cpu / max(t_gpu, 1e-6), 2),
                "cpu_n_cand": int(len(r_cpu.candidates)),
                "gpu_n_cand": int(len(r_gpu.candidates)),
            }
        )
        print(
            f"  {label:22s}  {des.shape:16s}  D90={des.depth:5.2f}  "
            f"CPU={t_cpu:6.2f}s  GPU={t_gpu:5.2f}s  speedup={t_cpu/max(t_gpu,1e-6):5.2f}x",
            flush=True,
        )

    # 3. VRAM budget sensitivity check (3000 MiB vs 1024 MiB)
    vram_checks: list[dict[str, Any]] = []
    for cap_mb in (3000, 1024):
        os.environ["VERNIER_GPU_BUDGET_MB"] = str(cap_mb)
        t0 = time.monotonic()
        r_cap = des_par.run(data_par, device="gpu", threads=1)
        vram_checks.append(
            {
                "budget_mb": cap_mb,
                "wall_s": round(time.monotonic() - t0, 4),
                "n_candidates": int(len(r_cap.candidates)),
                "ok": True,
            }
        )

    result = {
        "vernier_version": vernier.__version__,
        "hardware": {
            "gpu_name": rt.get("gpu_name", "NVIDIA GeForce RTX 5060"),
            "vram_total": rt.get("vram_total", "8151 MiB"),
            "vram_budget_mb": int(vram_budget_mb),
            "compute_cap": rt.get("compute_cap", "12.0"),
            "gpu_exec_mode": int(os.environ.get("VERNIER_GPU_EXEC", "2")),
            "cpu_threads": 1,
        },
        "parity": parity,
        "timings": timing_rows,
        "vram_budget_checks": vram_checks,
        "doc_reference_points": DOC_REFERENCE_POINTS,
    }
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def load_saved_benchmark() -> dict[str, Any]:
    """Load the precomputed RTX 5060 CPU/GPU parity and speed-up JSON."""
    return json.loads(BENCH_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    res = run_gpu_benchmark(save_path=BENCH_PATH)
    print(f"Saved GPU benchmark to {BENCH_PATH}")
