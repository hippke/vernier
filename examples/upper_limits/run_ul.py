# SPDX-License-Identifier: GPL-3.0-or-later
"""Sub-band injection upper-limit driver for examples/upper_limits.ipynb."""
from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Any

import numpy as np
import vernier

DATA_DIR = Path(__file__).resolve().parent / "data"
UL_RESULTS_PATH = DATA_DIR / "ul_results.json"


def run_subband_upper_limits(
    *,
    band: tuple[float, float] = (100.0, 102.0),
    band_width: float = 0.5,
    duration_days: float = 5.0,
    duty: float = 0.75,
    sqrt_sn: float = 5.0e-24,
    budget: str = "2 core-s",
    depths: tuple[float, ...] = (10.0, 13.0, 16.0, 19.0, 23.0, 28.0),
    n_per_depth: int = 32,
    batch_size: int = 4,
    nboot: int = 500,
    seed: int = 2026,
    threads: int = 1,
    save_path: Path | None = None,
) -> dict[str, Any]:
    """Plan a synthetic directed search and measure per-sub-band 90% upper limits."""
    t0 = time.monotonic()
    data = vernier.Data.synthetic(
        band,
        duration_days=duration_days,
        detectors=("H1", "L1"),
        T_sft=1800.0,
        sqrt_sn=sqrt_sn,
        duty=duty,
        seed=seed,
        timing="analytic",
    )
    target = vernier.Target(
        ra="23h23m27.9s",
        dec="+58d48m42s",
        f=band,
        age_yr=330.0,
        name="Cas A (5 d synthetic)",
    )
    design = vernier.plan_search(target, data, budget=budget, device="cpu", time_limit_s=15.0)
    d_cert = float(design.depth)

    # Bracket around the certified depth if depths not explicitly provided
    ul = vernier.upper_limit(
        design,
        data,
        level=0.90,
        depths=list(depths),
        n_per_depth=n_per_depth,
        batch_size=batch_size,
        band_width=band_width,
        model="logistic",
        nboot=nboot,
        seed=seed,
        threads=threads,
    )
    wall_s = time.monotonic() - t0

    from vernier import efficiency as _eff

    sub_records: list[dict[str, Any]] = []
    # Also pool all sub-band injections to build a combined high-statistics efficiency curve
    pooled_counts: dict[float, list[int]] = {float(d): [0, 0] for d in depths}
    for sub in ul.per_band:
        tbl_rows = []
        for d_val, n_det, n_tot, eff in sub.table:
            d_val = float(d_val)
            n_det = int(n_det)
            n_tot = int(n_tot)
            lo68, hi68 = _eff.wilson_interval(n_det, n_tot, z=1.0)
            if d_val in pooled_counts:
                pooled_counts[d_val][0] += n_det
                pooled_counts[d_val][1] += n_tot
            tbl_rows.append(
                {
                    "D": d_val,
                    "n": n_tot,
                    "k": n_det,
                    "eff": float(eff),
                    "lo68": float(lo68),
                    "hi68": float(hi68),
                }
            )
        sub_records.append(
            {
                "band_hz": [float(sub.band[0]), float(sub.band[1])],
                "f_mid_hz": 0.5 * (float(sub.band[0]) + float(sub.band[1])),
                "sqrt_sn": float(sub.sqrt_sn),
                "depth_meas": float(sub.depth),
                "depth_sd": float(sub.depth_sd),
                "depth_ci68": [float(sub.depth_ci[0]), float(sub.depth_ci[1])],
                "h0_90": float(sub.h0),
                "h0_ci68": [float(sub.h0_ci[0]), float(sub.h0_ci[1])],
                "n_injections": int(sub.n_injections),
                "table": tbl_rows,
            }
        )

    # Fit pooled logistic curve across all sub-bands
    d_all = []
    det_all = []
    for d_val in sorted(pooled_counts):
        k_det, n_tot = pooled_counts[d_val]
        d_all.extend([d_val] * n_tot)
        det_all.extend([True] * k_det + [False] * (n_tot - k_det))
    d_arr = np.asarray(d_all, dtype=np.float64)
    det_arr = np.asarray(det_all, dtype=bool)
    pooled_tbl = _eff.efficiency_table(d_arr, det_arr)
    pooled_fit = _eff.analyse(d_arr, det_arr, model="logistic", levels=(0.90,), nboot=nboot, seed=seed)

    pooled_rows = []
    for d_val, n_det, n_tot, eff in pooled_tbl:
        lo68, hi68 = _eff.wilson_interval(int(n_det), int(n_tot), z=1.0)
        pooled_rows.append(
            {
                "D": float(d_val),
                "n": int(n_tot),
                "k": int(n_det),
                "eff": float(eff),
                "lo68": float(lo68),
                "hi68": float(hi68),
            }
        )

    result = {
        "vernier_version": vernier.__version__,
        "target": {
            "name": "Cas A",
            "ra": "23h23m27.9s",
            "dec": "+58d48m42s",
            "distance_kpc": 3.4,
            "age_yr": 330.0,
            "band_hz": [float(band[0]), float(band[1])],
            "band_width_hz": float(band_width),
            "duration_days": float(duration_days),
            "duty": float(duty),
            "sqrt_sn_input": float(sqrt_sn),
            "timing": "analytic (JKS98)",
        },
        "design": {
            "shape": design.shape,
            "n_stages": int(design.n_stages),
            "depth_cert_d90": d_cert,
            "false_alarm_bound": float(design.certificate.false_alarm_bound),
            "cost_core_s": float(design.cost.get("core_s", 0.0)),
        },
        "pooled": {
            "n_injections": int(d_arr.size),
            "depth_meas": float(pooled_fit["D90"]),
            "depth_sd": float(pooled_fit["D90_sd"]),
            "depth_ci68": [float(pooled_fit["D90_ci68"][0]), float(pooled_fit["D90_ci68"][1])],
            "h0_90": float(sqrt_sn) / float(pooled_fit["D90"]),
            "fit_params": {str(k): float(v) for k, v in pooled_fit["params"].items()},
            "table": pooled_rows,
        },
        "per_band": sub_records,
        "wall_s": round(wall_s, 2),
    }

    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def load_saved_upper_limits() -> dict[str, Any]:
    """Load the precomputed sub-band upper-limit results JSON."""
    return json.loads(UL_RESULTS_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    import os

    n_thr = int(os.environ.get("UL_THREADS", "4"))
    res = run_subband_upper_limits(threads=n_thr, save_path=UL_RESULTS_PATH)
    print(
        f"Saved {len(res['per_band'])} sub-bands ({res['pooled']['n_injections']} injections) "
        f"in {res['wall_s']:.1f}s -> D90_cert={res['design']['depth_cert_d90']:.2f}, "
        f"D90_meas={res['pooled']['depth_meas']:.2f} +/- {res['pooled']['depth_sd']:.2f}"
    )
