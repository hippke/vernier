# SPDX-License-Identifier: GPL-3.0-or-later
"""Performance tuning & host calibration benchmark helper for examples/tuning.ipynb."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Any

import vernier
from vernier import prices

DATA_DIR = Path(__file__).resolve().parent / "data"
TUNING_PATH = DATA_DIR / "tuning_bench.json"


def _run_timed_subproc(
    env_extra: dict[str, str],
    *,
    duration_days: float = 10.0,
    band: tuple[float, float] = (200.0, 202.0),
    threads: int = 1,
    processes: int = 1,
    n_repeats: int = 2,
    plan_path: str,
) -> list[float]:
    """Run a saved design in a fresh subprocess so env vars (AVX-512, FFTW mode/wisdom) take effect cleanly."""
    code = f"""
import json, time, vernier
data = vernier.Data.synthetic({band!r}, duration_days={duration_days!r}, detectors=("H1","L1"), T_sft=1800.0, sqrt_sn=1.0, duty=0.75, seed=42)
des = vernier.Design.load({plan_path!r})
times = []
for _ in range({n_repeats}):
    t0 = time.monotonic()
    des.run(data, threads={threads}, processes={processes})
    times.append(round(time.monotonic() - t0, 4))
print(json.dumps(times))
"""
    env = os.environ.copy()
    env.update(env_extra)
    out = subprocess.check_output([sys.executable, "-c", code], env=env, text=True).strip()
    return json.loads(out.splitlines()[-1])


def run_tuning_benchmarks(
    *,
    host_label: str = "AMD EPYC 4565P (AVX-512)",
    max_cores: int = 8,
    save_path: Path | None = None,
) -> dict[str, Any]:
    """Measure FFTW wisdom, OpenMP threads vs. processes, AVX-512, and host calibration impact."""
    data = vernier.Data.synthetic(
        (200.0, 204.0),
        duration_days=15.0,
        detectors=("H1", "L1"),
        T_sft=1800.0,
        sqrt_sn=1.0,
        duty=0.75,
        seed=42,
    )
    target = vernier.Target(ra="23h23m27.9s", dec="+58d48m42s", f=(200.0, 204.0), age_yr=330.0)
    des = vernier.plan_search(
        target,
        data,
        budget="20 core-s",
        device="cpu",
        shapes=["mtf", "fdmt_subcoh_zoom"],
        max_ram_gb=1.0,
        time_limit_s=10.0,
    )

    with tempfile.TemporaryDirectory(prefix="vernier_tune_") as tmp:
        tmp_p = Path(tmp)
        plan_file = tmp_p / "bench.plan.json"
        des.save(plan_file)
        wisdom_file = tmp_p / "fftw.wisdom"

        # 1. Host calibration (`vernier calibrate --quick --host epyc --out ... --wisdom ...`)
        cal_file = tmp_p / "host_prices.json"
        t0_cal = time.monotonic()
        prices.cli_calibrate(["--quick", "--host", "epyc4565p", "--out", str(cal_file), "--wisdom", str(wisdom_file)])
        cal_wall_s = round(time.monotonic() - t0_cal, 2)
        cal_tbl = json.loads(cal_file.read_text(encoding="utf-8"))
        if isinstance(cal_tbl.get("host"), dict):
            cal_tbl["host"]["hostname"] = "epyc4565p"
        cal_tbl["name"] = "local-epyc4565p-cal"
        ref_tbl = prices.resolve_table("paper-M2")

        # 2. FFTW wisdom: estimate vs cold measure vs pre-collected wisdom
        t_est = _run_timed_subproc(
            {"VERNIER_FFTW_MODE": "estimate"},
            duration_days=15.0,
            band=(200.0, 204.0),
            threads=1,
            n_repeats=2,
            plan_path=str(plan_file),
        )
        t_meas_cold = _run_timed_subproc(
            {"VERNIER_FFTW_MODE": "measure"},
            duration_days=15.0,
            band=(200.0, 204.0),
            threads=1,
            n_repeats=2,
            plan_path=str(plan_file),
        )
        t_meas_warm = _run_timed_subproc(
            {"VERNIER_FFTW_MODE": "measure", "VERNIER_FFTW_WISDOM": str(wisdom_file)},
            duration_days=15.0,
            band=(200.0, 204.0),
            threads=1,
            n_repeats=2,
            plan_path=str(plan_file),
        )
        fftw_bench = {
            "estimate_run1_s": t_est[0],
            "estimate_run2_s": t_est[1],
            "measure_cold_run1_s": t_meas_cold[0],
            "measure_cold_run2_s": t_meas_cold[1],
            "measure_wisdom_run1_s": t_meas_warm[0],
            "measure_wisdom_run2_s": t_meas_warm[1],
            "wisdom_bytes": wisdom_file.stat().st_size if wisdom_file.is_file() else 0,
        }
        print("FFTW wisdom:", fftw_bench, flush=True)

        # 3. SIMD dispatch: AVX2 (VERNIER_AVX512=0) vs AVX-512 (VERNIER_AVX512=1)
        t_avx2 = _run_timed_subproc(
            {"VERNIER_AVX512": "0", "VERNIER_FFTW_MODE": "estimate"},
            duration_days=15.0,
            band=(200.0, 204.0),
            threads=1,
            n_repeats=2,
            plan_path=str(plan_file),
        )
        t_avx512 = _run_timed_subproc(
            {"VERNIER_AVX512": "1", "VERNIER_FFTW_MODE": "estimate"},
            duration_days=15.0,
            band=(200.0, 204.0),
            threads=1,
            n_repeats=2,
            plan_path=str(plan_file),
        )
        simd_bench = {
            "avx2_s": min(t_avx2),
            "avx512_s": min(t_avx512),
            "speedup_avx512_vs_avx2": round(min(t_avx2) / max(min(t_avx512), 1e-6), 3),
        }
        print("SIMD:", simd_bench, flush=True)

        # 4. OpenMP threads vs. independent tile processes (1, 2, 4, 8 cores)
        cores_list = [c for c in (1, 2, 4, 8) if c <= max_cores]
        scaling_rows = []
        for n_c in cores_list:
            t_thr = _run_timed_subproc(
                {"VERNIER_FFTW_MODE": "estimate"},
                duration_days=15.0,
                band=(200.0, 204.0),
                threads=n_c,
                processes=1,
                n_repeats=2,
                plan_path=str(plan_file),
            )
            t_proc = _run_timed_subproc(
                {"VERNIER_FFTW_MODE": "estimate"},
                duration_days=15.0,
                band=(200.0, 204.0),
                threads=1,
                processes=n_c,
                n_repeats=2,
                plan_path=str(plan_file),
            )
            scaling_rows.append(
                {
                    "cores": n_c,
                    "threads_s": min(t_thr),
                    "processes_s": min(t_proc),
                }
            )
            print(f"  cores={n_c}: threads={min(t_thr):.3f}s, processes={min(t_proc):.3f}s", flush=True)

        # 5. Planner comparison on the 1-year Cas A reference box across 4 budgets
        from vernier import planner, planner_shapes

        max_ram = planner.default_max_ram_bytes()
        plan_compare = []
        for lbl, bud_s in [("1 core-hour", 3600.0), ("100 core-hours", 3.6e5), ("1e4 core-hours", 3.6e7), ("1e6 core-hours", 3.6e9)]:
            p_ref, c_ref, r_ref = planner.plan(
                planner_shapes.REF_BOX,
                planner_shapes.REF_DATA_LAYOUT,
                bud_s,
                prices=ref_tbl,
                objective="core_s",
                max_ram_bytes=max_ram,
                time_limit_s=5.0,
            )
            p_cal, c_cal, r_cal = planner.plan(
                planner_shapes.REF_BOX,
                planner_shapes.REF_DATA_LAYOUT,
                bud_s,
                prices=cal_tbl,
                objective="core_s",
                max_ram_bytes=max_ram,
                time_limit_s=5.0,
            )
            d_ref = vernier.Design(p_ref, vernier.Certificate(c_ref), r_ref, validate=False)
            d_cal = vernier.Design(p_cal, vernier.Certificate(c_cal), r_cal, validate=False)
            plan_compare.append(
                {
                    "budget": lbl,
                    "ref_shape": d_ref.shape,
                    "ref_depth": float(d_ref.depth),
                    "ref_cost_s": float(d_ref.cost.get("core_s", 0.0)),
                    "cal_shape": d_cal.shape,
                    "cal_depth": float(d_cal.depth),
                    "cal_cost_s": float(d_cal.cost.get("core_s", 0.0)),
                }
            )
            print(
                f"  {lbl:15s}: paper-M2 -> {d_ref.shape:16s} D90={d_ref.depth:5.2f} | "
                f"calibrated -> {d_cal.shape:16s} D90={d_cal.depth:5.2f}",
                flush=True,
            )

    # Extract key kernel unit prices for side-by-side table
    def _extract_prices(tbl: dict[str, Any]) -> dict[str, float]:
        out: dict[str, float] = {}
        for k, v in (tbl.get("prices") or {}).items():
            if isinstance(v, (int, float)):
                out[str(k)] = float(v)
            elif isinstance(v, dict) and "ns_per_unit" in v:
                out[str(k)] = float(v["ns_per_unit"])
        return out

    result = {
        "vernier_version": vernier.__version__,
        "host_label": host_label,
        "workload": {
            "band_hz": [200.0, 204.0],
            "duration_days": 15.0,
            "shape": des.shape,
            "n_tiles": int(des.n_tiles),
            "n_stages": int(des.n_stages),
            "depth_cert": float(des.depth),
        },
        "fftw_wisdom": fftw_bench,
        "simd": simd_bench,
        "thread_vs_process": scaling_rows,
        "calibration": {
            "wall_s": cal_wall_s,
            "ref_table_name": ref_tbl["name"],
            "cal_table_name": cal_tbl["name"],
            "ref_prices": _extract_prices(ref_tbl),
            "cal_prices": _extract_prices(cal_tbl),
            "planner_comparison": plan_compare,
        },
    }
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def load_saved_tuning() -> dict[str, Any]:
    """Load the precomputed tuning & calibration benchmark JSON."""
    return json.loads(TUNING_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    res = run_tuning_benchmarks(save_path=TUNING_PATH)
    print(f"Saved tuning benchmarks to {TUNING_PATH}")
