# SPDX-License-Identifier: GPL-3.0-or-later
"""Single-harmonic spin-wandering Monte Carlo helper for examples/spin_wandering.ipynb."""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import json
import math
from pathlib import Path
import time
from typing import Any

import numpy as np
import vernier
from vernier import ephem, plan as planmod

DATA_DIR = Path(__file__).resolve().parent / "data"
MC_PATH = DATA_DIR / "wandering_mc.json"

# 10-day observation split into N = 10 segments of T_seg = 1 day (P = 2 -> df_bin = 1/(2 T_seg))
T_SFT = 1800.0
T_SEG = 86400.0
N_SEG = 10
T_OBS = N_SEG * T_SEG
BAND_DEMO = (200.0, 200.04)  # 40 mHz band -> ~6,912 frequency bins at P=2
DF_BIN = 1.0 / (2.0 * T_SEG)  # 5.787e-6 Hz
RA_CASA = (23.0 + 23.0 / 60.0 + 27.9 / 3600.0) * 15.0 * math.pi / 180.0
DEC_CASA = (58.0 + 48.0 / 60.0 + 42.0 / 3600.0) * math.pi / 180.0
START_GPS = 1368975618.0
DETS: tuple[str, ...] = ("H1", "L1")


def _build_wandering_sft_signal(
    ts_by_det: dict[str, np.ndarray],
    k0: int,
    n_bins: int,
    f_seg: np.ndarray,
    h0: float,
    cosi: float,
    psi: float,
    phi0: float,
    t0_obs: float,
    timing_tabs: dict[str, ephem.TimingTable],
) -> dict[str, np.ndarray]:
    """Synthesise a phase-continuous single-harmonic wandering CW signal in the SFT domain."""
    # Piecewise-constant frequency f_seg[n] on segment n in [0, N_SEG-1]
    # Phase continuity at segment boundaries: phi_start[n+1] = phi_start[n] + 2*pi*f_seg[n]*T_SEG
    phi_seg = np.zeros(N_SEG, dtype=np.float64)
    for n in range(1, N_SEG):
        phi_seg[n] = phi_seg[n - 1] + 2.0 * math.pi * f_seg[n - 1] * T_SEG

    ap = 0.5 * h0 * (1.0 + cosi * cosi)
    ax = h0 * cosi
    c2p, s2p = math.cos(2.0 * psi), math.sin(2.0 * psi)
    # Complex amplitude coefficients A_1..A_4 (JKS 1998)
    c_p0, s_p0 = math.cos(phi0), math.sin(phi0)
    a1 = ap * c_p0 * c2p - ax * s_p0 * s2p
    a2 = ap * c_p0 * s2p + ax * s_p0 * c2p
    a3 = -ap * s_p0 * c2p - ax * c_p0 * s2p
    a4 = -ap * s_p0 * s2p + ax * c_p0 * c2p

    freqs = (k0 + np.arange(n_bins, dtype=np.float64)) / T_SFT
    out: dict[str, np.ndarray] = {}
    for det, ts in ts_by_det.items():
        t_mid = ts + 0.5 * T_SFT
        delay, ddelay, a_t, b_t = ephem.evaluate(timing_tabs[det], t_mid)
        t_ssb = t_mid + delay
        seg_idx = np.clip(np.floor((t_ssb - t0_obs) / T_SEG).astype(np.int64), 0, N_SEG - 1)
        f_inst = f_seg[seg_idx]
        dt_in_seg = (t_ssb - t0_obs) - seg_idx * T_SEG
        phi_mid = phi_seg[seg_idx] + 2.0 * math.pi * f_inst * dt_in_seg
        f_det = f_inst * (1.0 + ddelay)

        # JKS complex envelope h(t) = Re[H * exp(i * phi(t))]
        # For positive-frequency SFT bin: X_k = (T_SFT / 2) * H_complex * exp(i * phi_mid) * sinc(T_SFT * (f_det - f_k))
        # Using real/imag components of H_complex = (a1*a + a2*b) - i*(a3*a + a4*b)
        re_h = a1 * a_t + a2 * b_t
        im_h = -(a3 * a_t + a4 * b_t)
        amp_c = 0.5 * T_SFT * (re_h + 1j * im_h) * np.exp(1j * phi_mid)

        # Evaluate Dirichlet / sinc kernel around local peak bins (exact within +-8 bins)
        sig = np.zeros((ts.size, n_bins), dtype=np.complex64)
        k_center = np.round(f_det * T_SFT).astype(np.int64) - k0
        offsets = np.arange(-8, 9, dtype=np.int64)
        for i in range(ts.size):
            ks = k_center[i] + offsets
            valid = (ks >= 0) & (ks < n_bins)
            kv = ks[valid]
            # LAL SFT bin kernel for a sinusoid with phase phi_mid at the SFT mid-time: sinc(x) (-1)^k with
            # x = (f_k - f_det) * T_SFT (the earlier exp(-i pi x) sinc(x) added a Doppler-drifting phase)
            x = (freqs[kv] - f_det[i]) * T_SFT
            kern = np.sinc(x) * (1.0 - 2.0 * ((k0 + kv) % 2))
            sig[i, kv] = (amp_c[i] * kern).astype(np.complex64)
        out[det] = sig
    return out


def _make_maxplus_plan(data: vernier.Data, delta: int, threshold: float) -> dict[str, Any]:
    w0, w1 = data.window_gps
    t_span = float(w1 - w0)
    tref = 0.5 * (w0 + w1)
    p = {
        "schema": "vernier-plan/1",
        "meta": {"name": f"single_harm_wander_d{delta}"},
        "box": {
            "sky": {"ra": RA_CASA, "dec": DEC_CASA},
            "ref_time_gps": tref,
            "f": [BAND_DEMO[0], BAND_DEMO[1]],
            "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "pad": "R2",
        },
        "data": {
            "detectors": list(data.detectors),
            "window_gps": [w0, w1],
            "T_read": t_span,
            "T_sft": T_SFT,
            "layout_sha256": data.layout_sha256,
            "noise": data.noise,
            "line_mask_sha256": data.layout["line_mask_sha256"],
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": True,
            "tile": {"df_hz": BAND_DEMO[1] - BAND_DEMO[0], "halo_hz": "auto"},
        },
        "spectra": [
            {
                "id": "s0",
                "kind": "fstat_seg",
                "emit": "power",
                "T_seg": T_SEG,
                "segments": {"select": "central", "count": N_SEG},
                "P": 2,
                "cols": {"fd": 1, "fdd": 1},
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": T_SEG,
                "L": N_SEG * T_SEG,
                "N": N_SEG,
                "spectra": "s0",
                "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                "wander": {"delta": [int(delta), int(delta)], "J": 0},
                "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                "select": {"kind": "union_final", "x": float(threshold), "alpha": 0.01},
            }
        ],
        "rng": {"seed": 2026, "generator": "philox4x32-10"},
    }
    planmod.validate(p)
    return p


def _max_stat_for_deltas(data: vernier.Data, deltas: tuple[int, ...]) -> dict[int, tuple[float, float]]:
    """Run MAXPLUS_TRACK for each delta on ``data`` and return ``{delta: (max_stat, best_f)}``."""
    out: dict[int, tuple[float, float]] = {}
    for d in deltas:
        # Low recording threshold so max statistic is always captured
        p = _make_maxplus_plan(data, d, threshold=30.0)
        res = vernier.Design.from_plan(p).run(data, threads=1)
        if len(res.candidates) > 0:
            top = res.candidates.top(1)[0]
            out[d] = (float(top["stat"]), float(top["f"]))
        else:
            out[d] = (0.0, 0.0)
    return out


def _run_noise_trial(seed: int) -> dict[int, float]:
    data = vernier.Data.synthetic(
        BAND_DEMO,
        duration_days=float(N_SEG),
        detectors=DETS,
        T_sft=T_SFT,
        sqrt_sn=1.0,
        start_gps=START_GPS,
        duty=1.0,
        seed=seed,
        timing="analytic",
    )
    res = _max_stat_for_deltas(data, (0, 1, 2))
    return {d: res[d][0] for d in (0, 1, 2)}


def _run_signal_trial(args: tuple[float, float, int]) -> dict[str, Any]:
    sigma_ind_bins, depth, seed = args
    from vernier._data import _analytic_timing_table

    # Common random numbers for noise and signal orientation so curves vs. sigma are smooth
    rng_base = np.random.default_rng(seed)
    rng_walk = np.random.default_rng(seed + 99991)
    data = vernier.Data.synthetic(
        BAND_DEMO,
        duration_days=float(N_SEG),
        detectors=DETS,
        T_sft=T_SFT,
        sqrt_sn=1.0,
        start_gps=START_GPS,
        duty=1.0,
        seed=seed,
        timing="analytic",
    )
    w0, w1 = data.window_gps
    tabs = {
        det: _analytic_timing_table(det, RA_CASA, DEC_CASA, w0 - 3600.0, w1 + 3600.0, dt=60.0)
        for det in DETS
    }
    # Random walk frequency trajectory with per-segment step sigma_ind_bins * (1 / T_SEG)
    df_ind = 1.0 / T_SEG  # 1 independent resolution bin = 2 oversampled P=2 bins
    f0 = float(rng_base.uniform(BAND_DEMO[0] + 0.008, BAND_DEMO[1] - 0.008))
    if sigma_ind_bins > 0.0:
        steps = rng_walk.normal(0.0, sigma_ind_bins * df_ind, size=N_SEG - 1)
        f_seg = f0 + np.concatenate([[0.0], np.cumsum(steps)])
    else:
        f_seg = np.full(N_SEG, f0, dtype=np.float64)

    # Moderate fixed inclination cosi = 0.5 isolates wandering loss from orientation scatter
    cosi = 0.5
    psi = float(rng_base.uniform(-0.25 * math.pi, 0.25 * math.pi))
    phi0 = float(rng_base.uniform(0.0, 2.0 * math.pi))
    h0 = 1.0 / float(depth)

    ts_by_det = {det: np.asarray(data._arrays_by_det[det]["t_start"], dtype=np.float64) for det in DETS}
    k0 = int(data._arrays_by_det["H1"]["k0"])
    n_bins = int(data._arrays_by_det["H1"]["bins"].shape[1])
    sig = _build_wandering_sft_signal(ts_by_det, k0, n_bins, f_seg, h0, cosi, psi, phi0, w0, tabs)

    blocks = []
    for det in DETS:
        arr = data._arrays_by_det[det]
        blocks.append(
            {
                "detector": det,
                "T_sft": T_SFT,
                "k0": int(arr["k0"]),
                "t_start": np.asarray(arr["t_start"], dtype=np.float64),
                "bins": np.asarray(arr["bins"], dtype=np.complex64) + sig[det],
            }
        )
    data_inj = vernier.Data.from_arrays(
        blocks,
        noise="known",
        sqrt_sn=(1.0, 1.0),
        timing="analytic",
        band=BAND_DEMO,
        window_gps=data.window_gps,
    )
    res = _max_stat_for_deltas(data_inj, (0, 1, 2))
    return {
        "sigma_bins": sigma_ind_bins,
        "stats": {d: res[d][0] for d in (0, 1, 2)},
        "f_end": {d: res[d][1] for d in (0, 1, 2)},
        "f_seg": f_seg.tolist(),
    }


def compute_wandering_mc(
    *,
    n_noise: int = 200,
    n_sig_per_sigma: int = 100,
    sigmas_bins: tuple[float, ...] = (0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.4, 1.8),
    depth: float = 48.0,
    workers: int = 1,
    save_path: Path | None = None,
) -> dict[str, Any]:
    """Run planner comparison + single-harmonic rigid vs. MAXPLUS_TRACK Monte Carlo."""
    t0 = time.monotonic()

    # 1. Planner comparison across wander = 0, 1, 2, 3 on 30-day Cas A box
    data_30d = vernier.Data.synthetic(
        (200.0, 200.5),
        duration_days=30.0,
        detectors=DETS,
        T_sft=T_SFT,
        sqrt_sn=1.0,
        duty=0.75,
        seed=42,
    )
    planner_rows = []
    for w in (0, 1, 2, 3):
        tgt = vernier.Target(
            ra="23h23m27.9s",
            dec="+58d48m42s",
            f=(200.0, 200.5),
            fd=(-1.0e-10, 0.0),
            fdd=(0.0, 0.0),
            wander=w,
        )
        des = vernier.plan_search(tgt, data_30d, budget="10 core-s", time_limit_s=10.0)
        planner_rows.append(
            {
                "wander": w,
                "shape": des.shape,
                "depth_cert": float(des.depth),
                "n_stages": int(des.n_stages),
                "cost_core_s": float(des.cost.get("core_s", 0.0)),
                "combine": [str(s["combine"]) for s in des.stages],
                "N_final": int(des.stages[-1]["N"]),
                "T_final_d": round(float(des.stages[-1]["T_s"]) / 86400.0, 2),
                "threshold_final": round(float(des.stages[-1]["threshold"]), 2),
            }
        )

    # 2. Noise calibration (1% empirical FAP threshold for delta = 0, 1, 2)
    noise_seeds = [10000 + i for i in range(n_noise)]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            noise_res = list(pool.map(_run_noise_trial, noise_seeds))
    else:
        noise_res = [_run_noise_trial(s) for s in noise_seeds]

    thresholds: dict[str, float] = {}
    noise_medians: dict[str, float] = {}
    for d in (0, 1, 2):
        vals = np.array([r[d] for r in noise_res], dtype=np.float64)
        thresholds[str(d)] = round(float(np.quantile(vals, 0.99)), 3)
        noise_medians[str(d)] = round(float(np.median(vals)), 3)

    print(f"Noise calibration ({n_noise} trials): 1% FAP thresholds = {thresholds}", flush=True)

    # 3. Signal detection efficiency vs. wandering rate (paired seeds across sigma_bins)
    sig_jobs = []
    for sig_b in sigmas_bins:
        for i in range(n_sig_per_sigma):
            sig_jobs.append((float(sig_b), float(depth), 20000 + i))

    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            sig_res = list(pool.map(_run_signal_trial, sig_jobs))
    else:
        sig_res = [_run_signal_trial(j) for j in sig_jobs]

    from vernier import efficiency as _eff

    curve_rows = []
    idx = 0
    for sig_b in sigmas_bins:
        chunk = sig_res[idx : idx + n_sig_per_sigma]
        idx += n_sig_per_sigma
        row: dict[str, Any] = {
            "sigma_bins": float(sig_b),
            "sigma_uhz": round(float(sig_b) * DF_BIN * 1e6, 3),
        }
        for d in (0, 1, 2):
            thr = thresholds[str(d)]
            stats = np.array([r["stats"][d] for r in chunk], dtype=np.float64)
            k_det = int(np.sum(stats >= thr))
            lo68, hi68 = _eff.wilson_interval(k_det, n_sig_per_sigma, z=1.0)
            row[f"d{d}"] = {
                "k": k_det,
                "n": n_sig_per_sigma,
                "p_det": round(k_det / n_sig_per_sigma, 4),
                "lo68": round(float(lo68), 4),
                "hi68": round(float(hi68), 4),
                "med_stat": round(float(np.median(stats)), 2),
            }
        curve_rows.append(row)
        print(
            f"  sigma={sig_b:4.2f} bins: p_det(d=0)={row['d0']['p_det']:.2f}, "
            f"p_det(d=1)={row['d1']['p_det']:.2f}, p_det(d=2)={row['d2']['p_det']:.2f}",
            flush=True,
        )

    # 4. Illustrative single wandering track at sigma = 1.0 bin/segment, D = 34.0
    ex = _run_signal_trial((1.0, 34.0, 77777))
    example_track = {
        "sigma_bins": 1.0,
        "depth": 34.0,
        "f_seg_hz": ex["f_seg"],
        "stats": {str(k): round(v, 2) for k, v in ex["stats"].items()},
        "f_end_hz": {str(k): v for k, v in ex["f_end"].items()},
    }

    result = {
        "vernier_version": vernier.__version__,
        "setup": {
            "n_segments": N_SEG,
            "T_seg_s": T_SEG,
            "df_bin_hz": DF_BIN,
            "band_hz": list(BAND_DEMO),
            "depth": float(depth),
            "n_noise": int(n_noise),
            "n_sig_per_sigma": int(n_sig_per_sigma),
        },
        "planner_comparison": planner_rows,
        "thresholds_1pct": thresholds,
        "noise_medians": noise_medians,
        "detection_curve": curve_rows,
        "example_track": example_track,
        "wall_s": round(time.monotonic() - t0, 2),
    }
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def load_saved_wandering_mc() -> dict[str, Any]:
    """Load the precomputed single-harmonic spin-wandering MC JSON."""
    return json.loads(MC_PATH.read_text(encoding="utf-8"))


if __name__ == "__main__":
    import os

    n_w = int(os.environ.get("SW_WORKERS", "1"))
    res = compute_wandering_mc(workers=n_w, save_path=MC_PATH)
    print(f"Saved wandering MC to {MC_PATH} in {res['wall_s']:.1f}s")
