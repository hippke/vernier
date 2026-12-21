#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Monte Carlo driver reproducing Fig. 3 and Fig. 4 of Sun, Melatos & Lasky (2019).

Runs Vernier's ``MAXPLUS_TRACK`` (tracking ``f*``, ``2f*``, and both harmonics
jointly) across:
  - 1,000 full-band noise realisations (0.5 Hz, 864,000 states) to determine
    the 1 % false-alarm thresholds,
  - 7 x 5 x 200 = 7,000 narrow-band signal injections at ``h0 = 1e-25`` over
    wobble angle ``theta`` and inclination ``|cos iota|``,
  - one full-band Fig. 3 example (``h0 = 8e-26``, ``theta = 30 deg``,
    ``cos iota = 0.75``).

Outputs are written to ``examples/sun2019/data/fig4_results.json`` and
``examples/sun2019/data/example_track.json`` so the tutorial notebook loads the
precomputed results by default without re-running the Monte Carlo.
"""
from __future__ import annotations

import argparse
import json
import math
import multiprocessing as mp
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

# Allow running both as `python -m examples.sun2019.run_mc` and as a script.
if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from sun2019.injector import (
        COSIS,
        DATA_DIR,
        DF_STAR,
        EXAMPLE_PARAMS,
        F_STAR_0,
        FULL_BAND,
        H0_GRID,
        N_SEG,
        NARROW_BAND,
        SQRT_SN,
        SUN2019_PUBLISHED,
        T_COH,
        THETAS_DEG,
        DualHarmonicInjector,
        load_timing_tables,
        wander_path,
    )
    from sun2019.tracker import DualHarmonicTracker
else:
    from .injector import (
        COSIS,
        DATA_DIR,
        DF_STAR,
        EXAMPLE_PARAMS,
        F_STAR_0,
        FULL_BAND,
        H0_GRID,
        N_SEG,
        NARROW_BAND,
        SQRT_SN,
        SUN2019_PUBLISHED,
        T_COH,
        THETAS_DEG,
        DualHarmonicInjector,
        load_timing_tables,
        wander_path,
    )
    from .tracker import DualHarmonicTracker

import vernier

MODES: tuple[str, ...] = ("f", "2f", "dual")
NOISE_SEED_TAG = 7
INJ_SEED_TAG = 11
BOOTSTRAP_SEED = 1
BOOTSTRAP_SAMPLES = 2000

# Per-worker cached state (initialised lazily inside each worker process).
_W_STATE: dict[str, Any] = {}


def _parse_cpu_list(spec: str) -> list[int]:
    cpus: list[int] = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-", 1)
            cpus.extend(range(int(a), int(b) + 1))
        else:
            cpus.append(int(part))
    return cpus


def _worker_init(timing_path: str | None, cpu_queue: Any) -> None:
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    if cpu_queue is not None:
        cpu = cpu_queue.get()
        try:
            os.sched_setaffinity(0, {int(cpu)})
        except (AttributeError, OSError):
            pass
    tables = load_timing_tables(timing_path)
    _W_STATE["tables"] = tables
    _W_STATE["inj"] = DualHarmonicInjector(tables)
    _W_STATE["trackers"] = {}


def _get_tracker(band: tuple[float, float], *, example: bool = False) -> DualHarmonicTracker:
    key = (band, example)
    tr_map = _W_STATE["trackers"]
    if key not in tr_map:
        if example:
            tr_map[key] = DualHarmonicTracker(
                band[0], band[1], tables=_W_STATE["tables"], x_f=40.0, x_2f=40.0, x_dual=80.0
            )
        else:
            tr_map[key] = DualHarmonicTracker(
                band[0], band[1], tables=_W_STATE["tables"], x_f=90.0, x_2f=115.0, x_dual=180.0
            )
    return tr_map[key]


def _run_task(task: tuple[Any, ...]) -> dict[str, Any]:
    kind = task[0]
    inj: DualHarmonicInjector = _W_STATE["inj"]

    if kind == "noise":
        _, idx = task
        rng = np.random.default_rng([NOISE_SEED_TAG, int(idx)])
        b1, k1, b2, k2 = inj.make_dual_bands(rng, FULL_BAND, signal=None, noise=True)
        tr = _get_tracker(FULL_BAND)
        res = tr.track_all(b1, k1, b2, k2, threads=1)
        return {
            "kind": "noise",
            "idx": int(idx),
            "stats": {m: res[m]["stat"] for m in MODES},
            "wall_s": {m: res[m]["wall_s"] for m in MODES},
        }

    if kind == "inj":
        _, it, ic, j = task
        rng = np.random.default_rng([INJ_SEED_TAG, int(it), int(ic), int(j)])
        fpath = wander_path(rng)
        sig = {
            "fpath": fpath,
            "phi0": float(rng.uniform(0.0, 2.0 * math.pi)),
            "psi": float(rng.uniform(0.0, 2.0 * math.pi)),
            "h0": H0_GRID,
            "theta_rad": math.radians(THETAS_DEG[int(it)]),
            "cosi": float(COSIS[int(ic)]),
        }
        b1, k1, b2, k2 = inj.make_dual_bands(rng, NARROW_BAND, signal=sig, noise=True)
        tr = _get_tracker(NARROW_BAND)
        res = tr.track_all(b1, k1, b2, k2, threads=1)
        rmse_df: dict[str, float | None] = {}
        for m in MODES:
            if math.isfinite(res[m]["stat"]):
                rmse = float(np.sqrt(np.mean((res[m]["path_fstar"] - fpath) ** 2)))
                rmse_df[m] = rmse / DF_STAR
            else:
                rmse_df[m] = None
        return {
            "kind": "inj",
            "it": int(it),
            "ic": int(ic),
            "j": int(j),
            "stats": {m: res[m]["stat"] for m in MODES},
            "rmse_df": rmse_df,
        }

    raise ValueError(f"unknown task kind: {kind!r}")


def quantile_99_with_bootstrap(
    values: list[float] | np.ndarray,
    *,
    p_fa: float = 0.01,
    n_boot: int = BOOTSTRAP_SAMPLES,
    seed: int = BOOTSTRAP_SEED,
) -> tuple[float, float]:
    """Return ``(threshold, bootstrap_stderr)`` at false-alarm probability ``p_fa``."""
    arr = np.asarray(values, dtype=np.float64)
    arr = np.where(np.isfinite(arr), arr, -1.0e30)
    q = 1.0 - p_fa
    th = float(np.quantile(arr, q, method="higher"))
    rng = np.random.default_rng(seed)
    boot = [float(np.quantile(rng.choice(arr, arr.size), q, method="higher")) for _ in range(n_boot)]
    return th, float(np.std(boot))


def run_single_example(
    *,
    seed: int = int(EXAMPLE_PARAMS["seed"]),
    h0: float = float(EXAMPLE_PARAMS["h0"]),
    theta_deg: float = float(EXAMPLE_PARAMS["theta_deg"]),
    cosi: float = float(EXAMPLE_PARAMS["cosi"]),
    psi: float = float(EXAMPLE_PARAMS["psi"]),
    phi0: float = float(EXAMPLE_PARAMS["phi0"]),
    band: tuple[float, float] = FULL_BAND,
    noise: bool = True,
    timing: str | Path | None = None,
    threads: int = 1,
) -> dict[str, Any]:
    """Synthesise and track one Fig. 3 wandering-signal realisation with Vernier."""
    tables = load_timing_tables(timing)
    inj = DualHarmonicInjector(tables)
    rng_path = np.random.default_rng(int(seed))
    fpath = wander_path(rng_path)
    sig = {
        "fpath": fpath,
        "phi0": float(phi0),
        "psi": float(psi),
        "h0": float(h0),
        "theta_rad": math.radians(float(theta_deg)),
        "cosi": float(cosi),
    }
    t0 = time.perf_counter()
    rng_data = np.random.default_rng(10_000 + int(seed))
    b1, k1, b2, k2 = inj.make_dual_bands(rng_data, band, signal=sig, noise=noise)
    t_gen = time.perf_counter() - t0

    if noise:
        tr = DualHarmonicTracker(band[0], band[1], tables=tables, x_f=40.0, x_2f=40.0, x_dual=80.0)
    else:
        tr = DualHarmonicTracker(band[0], band[1], tables=tables, x_f=1.0, x_2f=1.0, x_dual=1.0)
    res = tr.track_all(b1, k1, b2, k2, threads=threads)

    tracks: dict[str, Any] = {}
    for m in MODES:
        pf = res[m]["path_fstar"]
        if res[m]["n_surv"] > 0:
            rmse_hz = float(np.sqrt(np.mean((pf - fpath) ** 2)))
            rmse_df = rmse_hz / DF_STAR
            pf_list: list[float] | None = pf.tolist()
        else:
            rmse_hz = math.nan
            rmse_df = math.nan
            pf_list = None
        tracks[m] = {
            "stat": res[m]["stat"],
            "f_end": res[m]["f_end"],
            "path_fstar": pf_list,
            "rmse_hz": rmse_hz,
            "rmse_df": rmse_df,
            "wall_s": res[m]["wall_s"],
            "phase_ms": [x * 1.0e-6 for x in res[m]["phase_ns"]],
        }

    return {
        "schema": "sun2019-example/1",
        "params": {
            "seed": int(seed),
            "noise_seed": 10_000 + int(seed),
            "h0": float(h0),
            "theta_deg": float(theta_deg),
            "cosi": float(cosi),
            "psi": float(psi),
            "phi0": float(phi0),
            "band_hz": list(band),
            "noise": bool(noise),
            "f_star_0_hz": F_STAR_0,
            "df_star_hz": DF_STAR,
            "t_coh_days": T_COH / 86400.0,
            "n_seg": N_SEG,
        },
        "injected_fstar": fpath.tolist(),
        "tracks": tracks,
        "gen_wall_s": t_gen,
        "vernier_version": vernier.__version__,
        "vernier_commit": _git_commit(),
    }


def _git_commit() -> str:
    try:
        repo = Path(__file__).resolve().parents[2]
        out = subprocess.check_output(
            ["git", "-C", str(repo), "rev-parse", "--short", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        )
        return out.strip()
    except Exception:
        return os.environ.get("VERNIER_COMMIT", "unknown")


def run_monte_carlo(
    *,
    n_noise: int = 1000,
    n_per_cell: int = 200,
    workers: int = 1,
    cpus: list[int] | None = None,
    timing: str | Path | None = None,
    host_description: str = "CPU",
    out_dir: Path = DATA_DIR,
    progress_interval_s: float = 15.0,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run the full Sun et al. (2019) Fig. 4 Monte Carlo and Fig. 3 example."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    timing_arg = None if timing is None else str(timing)

    noise_tasks = [("noise", r) for r in range(n_noise)]
    inj_tasks = [
        ("inj", it, ic, j)
        for it in range(len(THETAS_DEG))
        for ic in range(len(COSIS))
        for j in range(n_per_cell)
    ]
    all_tasks = noise_tasks + inj_tasks
    n_total = len(all_tasks)

    t_start = time.perf_counter()
    noise_stats: dict[str, list[float]] = {m: [] for m in MODES}
    noise_wall: dict[str, list[float]] = {m: [] for m in MODES}
    inj_stats: dict[str, list[list[list[float]]]] = {
        m: [[[] for _ in COSIS] for _ in THETAS_DEG] for m in MODES
    }
    inj_rmse: dict[str, list[list[list[float | None]]]] = {
        m: [[[] for _ in COSIS] for _ in THETAS_DEG] for m in MODES
    }

    def _consume(rec: dict[str, Any]) -> None:
        if rec["kind"] == "noise":
            for m in MODES:
                noise_stats[m].append(rec["stats"][m])
                noise_wall[m].append(rec["wall_s"][m])
        else:
            it, ic = rec["it"], rec["ic"]
            for m in MODES:
                inj_stats[m][it][ic].append(rec["stats"][m])
                inj_rmse[m][it][ic].append(rec["rmse_df"][m])

    done = 0
    last_log = t_start
    if workers <= 1:
        _worker_init(timing_arg, None)
        for task in all_tasks:
            _consume(_run_task(task))
            done += 1
            now = time.perf_counter()
            if now - last_log >= progress_interval_s or done == n_total:
                print(
                    f"[sun2019] {done}/{n_total} ({100.0 * done / n_total:.1f} %) "
                    f"elapsed={now - t_start:.1f} s",
                    flush=True,
                )
                last_log = now
    else:
        ctx = mp.get_context("spawn")
        cpu_q = None
        if cpus is not None:
            if len(cpus) < workers:
                raise ValueError(f"need at least {workers} CPUs, got {len(cpus)}")
            cpu_q = ctx.Queue()
            for c in cpus[:workers]:
                cpu_q.put(int(c))
        with ctx.Pool(
            processes=workers,
            initializer=_worker_init,
            initargs=(timing_arg, cpu_q),
        ) as pool:
            for rec in pool.imap_unordered(_run_task, all_tasks, chunksize=4):
                _consume(rec)
                done += 1
                now = time.perf_counter()
                if now - last_log >= progress_interval_s or done == n_total:
                    print(
                        f"[sun2019] {done}/{n_total} ({100.0 * done / n_total:.1f} %) "
                        f"elapsed={now - t_start:.1f} s",
                        flush=True,
                    )
                    last_log = now

    wall_total = time.perf_counter() - t_start

    thresholds: dict[str, dict[str, float]] = {}
    for m in MODES:
        th, err = quantile_99_with_bootstrap(noise_stats[m])
        thresholds[m] = {"value": th, "bootstrap_stderr": err}

    efficiencies: dict[str, list[list[float]]] = {}
    detected_counts: dict[str, list[list[int]]] = {}
    rmse_detected: dict[str, dict[str, Any]] = {}
    for m in MODES:
        th = thresholds[m]["value"]
        eff_grid: list[list[float]] = []
        cnt_grid: list[list[int]] = []
        rmses: list[float] = []
        for it in range(len(THETAS_DEG)):
            erow: list[float] = []
            crow: list[int] = []
            for ic in range(len(COSIS)):
                vals = np.asarray(inj_stats[m][it][ic], dtype=np.float64)
                det_mask = vals > th
                cnt = int(np.sum(det_mask))
                crow.append(cnt)
                erow.append(float(cnt / vals.size) if vals.size else math.nan)
                for is_det, rval in zip(det_mask, inj_rmse[m][it][ic]):
                    if is_det and rval is not None:
                        rmses.append(float(rval))
            eff_grid.append(erow)
            cnt_grid.append(crow)
        efficiencies[m] = eff_grid
        detected_counts[m] = cnt_grid
        if rmses:
            arr_r = np.asarray(rmses, dtype=np.float64)
            rmse_detected[m] = {
                "median_df": float(np.median(arr_r)),
                "frac_lt_1df": float(np.mean(arr_r < 1.0)),
                "n_detected": int(arr_r.size),
            }
        else:
            rmse_detected[m] = {"median_df": None, "frac_lt_1df": None, "n_detected": 0}

    example = run_single_example(timing=timing, threads=1)
    example_noiseless = run_single_example(timing=timing, noise=False, threads=1)
    example["noiseless_rmse_df"] = {m: example_noiseless["tracks"][m]["rmse_df"] for m in MODES}

    results: dict[str, Any] = {
        "schema": "sun2019-fig4/1",
        "benchmark": {
            "detectors": ["H1", "L1"],
            "sqrt_sn": SQRT_SN,
            "f_star_0_hz": F_STAR_0,
            "t_coh_days": T_COH / 86400.0,
            "n_seg": N_SEG,
            "t_obs_days": N_SEG * T_COH / 86400.0,
            "df_star_hz": DF_STAR,
            "h0": H0_GRID,
            "p_fa": 0.01,
            "full_band_hz": list(FULL_BAND),
            "narrow_band_hz": list(NARROW_BAND),
            "n_noise": int(n_noise),
            "n_per_cell": int(n_per_cell),
            "n_injections_total": int(len(THETAS_DEG) * len(COSIS) * n_per_cell),
        },
        "seeds": {
            "noise_tag": NOISE_SEED_TAG,
            "injection_tag": INJ_SEED_TAG,
            "bootstrap_seed": BOOTSTRAP_SEED,
            "bootstrap_samples": BOOTSTRAP_SAMPLES,
            "example_seed": int(EXAMPLE_PARAMS["seed"]),
        },
        "thetas_deg": list(THETAS_DEG),
        "cosis": list(COSIS),
        "thresholds": thresholds,
        "efficiencies": efficiencies,
        "detected_counts": detected_counts,
        "rmse_detected": rmse_detected,
        "median_fullband_wall_s": {
            m: float(np.median(noise_wall[m])) if noise_wall[m] else None for m in MODES
        },
        "published_sun2019": SUN2019_PUBLISHED,
        "provenance": {
            "vernier_version": vernier.__version__,
            "vernier_commit": _git_commit(),
            "host": host_description,
            "workers": int(workers),
            "wall_time_s": float(wall_total),
            "timing_source": "timing_casA.npz (DE405, dt=600 s)" if timing is None else str(timing),
        },
    }

    fig4_path = out_dir / "fig4_results.json"
    ex_path = out_dir / "example_track.json"
    fig4_tmp = fig4_path.with_suffix(".json.tmp")
    ex_tmp = ex_path.with_suffix(".json.tmp")
    fig4_tmp.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    fig4_tmp.replace(fig4_path)
    ex_tmp.write_text(json.dumps(example, indent=2) + "\n", encoding="utf-8")
    ex_tmp.replace(ex_path)

    print(f"Wrote {fig4_path} and {ex_path} (wall {wall_total:.1f} s)", flush=True)
    return results, example


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Run the Sun, Melatos & Lasky (2019) Fig. 4 Monte Carlo with Vernier."
    )
    ap.add_argument("--n-noise", type=int, default=1000, help="Full-band noise realisations (default: 1000)")
    ap.add_argument("--n-per-cell", type=int, default=200, help="Injections per (theta, |cos i|) cell (default: 200)")
    ap.add_argument("--workers", type=int, default=1, help="Parallel worker processes (default: 1)")
    ap.add_argument("--cpus", type=str, default=None, help="CPU list for worker affinity, e.g. '1-15'")
    ap.add_argument("--timing", type=str, default=None, help="Timing table path or 'lal' (default: bundled npz)")
    ap.add_argument("--host", type=str, default="16-core AMD EPYC 4565P", help="Host description recorded in JSON")
    ap.add_argument("--out-dir", type=Path, default=DATA_DIR, help="Output directory for JSON files")
    args = ap.parse_args()

    cpus = _parse_cpu_list(args.cpus) if args.cpus else None
    run_monte_carlo(
        n_noise=args.n_noise,
        n_per_cell=args.n_per_cell,
        workers=args.workers,
        cpus=cpus,
        timing=args.timing,
        host_description=args.host,
        out_dir=args.out_dir,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
