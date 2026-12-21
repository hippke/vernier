# SPDX-License-Identifier: GPL-3.0-or-later
"""Hardware-injection recovery helper for examples/hardware_injection.ipynb."""
from __future__ import annotations

import json
import math
from pathlib import Path
import time
from typing import Any, Sequence

import numpy as np
import vernier
from vernier import _sft, ephem, plan as planmod

DATA_DIR = Path(__file__).resolve().parent / "data"
RECOVERY_PATH = DATA_DIR / "hw_recovery.json"

# Clean high-duty O4a stretches (May-June 2023)
DEFAULT_GPS_START = 1369180000


def build_barycentric_timing(
    detectors: Sequence[str],
    ra_rad: float,
    dec_rad: float,
    t0_gps: float,
    t1_gps: float,
    *,
    dt: float = 120.0,
    save_path: Path | None = None,
) -> Path | list[ephem.TimingTable]:
    """Build a DE405/ICRS ``vernier-timing/1`` table using lalpulsar if available, else astropy + JKS98."""
    import importlib.util

    if importlib.util.find_spec("lalpulsar") is not None:
        tabs = [
            ephem.lal_timing_table(det, ra_rad, dec_rad, t0_gps, t1_gps, dt=dt)
            for det in detectors
        ]
    else:
        from astropy.coordinates import EarthLocation, get_body_barycentric_posvel
        from astropy.time import Time
        import astropy.units as u
        from vernier._data import _ANALYTIC_DETECTORS, _analytic_timing_table

        margin = 4
        n = int(math.ceil((t1_gps - t0_gps) / dt)) + 1 + 2 * margin
        tstart = float(t0_gps) - margin * dt
        t = tstart + dt * np.arange(n, dtype=np.float64)
        times = Time(t, format="gps", scale="utc")
        ep_pos, ep_vel = get_body_barycentric_posvel("earth", times)
        n_hat = np.array(
            [
                math.cos(dec_rad) * math.cos(ra_rad),
                math.cos(dec_rad) * math.sin(ra_rad),
                math.sin(dec_rad),
            ],
            dtype=np.float64,
        )
        c_si = 299792458.0
        ein = (times.tdb - times.tt).to_value(u.s)
        ein = ein - float(ein[0])

        tabs = []
        for det in detectors:
            lat, lon, elev, *_ = _ANALYTIC_DETECTORS[det]
            loc = EarthLocation.from_geodetic(lon=lon * u.rad, lat=lat * u.rad, height=elev * u.m)
            loc_pos, loc_vel = loc.get_gcrs_posvel(times)
            r_m = (ep_pos.xyz + loc_pos.xyz).to_value(u.m)
            v_ms = (ep_vel.xyz + loc_vel.xyz).to_value(u.m / u.s)
            delay = (n_hat @ r_m) / c_si + ein
            ddelay = (n_hat @ v_ms) / c_si
            ana = _analytic_timing_table(det, ra_rad, dec_rad, t0_gps, t1_gps, dt=dt)
            _, _, a_jks, b_jks = ephem.evaluate(ana, t)
            tabs.append(
                ephem.TimingTable(
                    detector=det,
                    alpha=float(ra_rad),
                    delta=float(dec_rad),
                    t0_gps=tstart,
                    dt=float(dt),
                    delay=delay,
                    ddelay=ddelay,
                    a=a_jks,
                    b=b_jks,
                    meta={"source": "astropy_jks98", "ephem": "builtin_icrs"},
                )
            )
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        ephem.save(str(save_path), tabs)
        return save_path
    return tabs


def _load_sliced_sfts(
    sft_paths: Sequence[str | Path],
    gps_start: float,
    gps_end: float,
    band: tuple[float, float],
    timing_path: Path,
) -> vernier.Data:
    """Load a time- and frequency-sliced window from local LAL SFT files."""
    f_lo, f_hi = float(band[0]), float(band[1])
    by_det: dict[str, list[Any]] = {}
    for h in _sft.scan_sft_files([str(p) for p in sft_paths]):
        if gps_start - h.T_sft <= h.t_start <= gps_end:
            by_det.setdefault(h.detector, []).append(h)

    blocks = []
    for det in sorted(by_det):
        hdrs = sorted(by_det[det], key=lambda x: x.t_start)
        t_sft = hdrs[0].T_sft
        k0 = int(math.floor(f_lo * t_sft))
        k1 = int(math.ceil(f_hi * t_sft)) + 1
        nb = k1 - k0
        ts = np.array([h.t_start for h in hdrs], dtype=np.float64)
        bins = np.empty((len(hdrs), nb), dtype=np.complex64)
        # Group reads by source path
        by_path: dict[str, list[tuple[int, Any]]] = {}
        for i, h in enumerate(hdrs):
            by_path.setdefault(h.path, []).append((i, h))
        for pth, items in by_path.items():
            with open(pth, "rb") as fh:
                for i, h in items:
                    off = k0 - h.k0
                    fh.seek(h.data_offset + off * 8)
                    bins[i] = np.frombuffer(fh.read(nb * 8), dtype=np.complex64)
        blocks.append({"detector": det, "T_sft": t_sft, "k0": k0, "t_start": ts, "bins": bins})
    return vernier.Data.from_arrays(
        blocks,
        noise="running_median",
        timing=str(timing_path),
        band=(f_lo, f_hi),
    )


def recover_pulsar(
    pulsar_id: int,
    *,
    gps_start: float = DEFAULT_GPS_START,
    duration_days: float = 2.0,
    n_segments: int = 1,
    half_band_hz: float = 0.005,
    sft_paths: Sequence[str | Path] | None = None,
    timing_path: Path | None = None,
    threads: int = 1,
) -> dict[str, Any]:
    """Recover an O4a LIGO CW hardware-injected pulsar from public data."""
    t0_wall = time.monotonic()
    hw_list = vernier.gwosc.fetch_hardware_injections("O4a")
    inj = next((p for p in hw_list if int(p["id"]) == int(pulsar_id)), None)
    if inj is None:
        raise ValueError(f"Hardware injection Pulsar {pulsar_id} not found in O4a list")

    gps_end = float(gps_start) + float(duration_days) * 86400.0
    ra_rad = float(inj["ra"])
    dec_rad = float(inj["dec"])
    fd_inj = float(inj["fd"])
    f_mid = float(inj["f0_ref"]) + fd_inj * (0.5 * (gps_start + gps_end) - float(inj["ref_gps"]))
    fetch_band = (round(f_mid - 0.15, 3), round(f_mid + 0.15, 3))

    tpath = timing_path or (DATA_DIR / f"timing_p{pulsar_id}.npz")
    build_barycentric_timing(
        ("H1", "L1"),
        ra_rad,
        dec_rad,
        gps_start - 3600.0,
        gps_end + 3600.0,
        dt=180.0 if duration_days > 5.0 else 120.0,
        save_path=tpath,
    )

    if sft_paths is None:
        data = vernier.gwosc.fetch(
            detectors=("H1", "L1"),
            gps_start=int(gps_start),
            gps_end=int(gps_end),
            band=fetch_band,
            run="O4a",
            T_sft=1800.0,
            line_masks=True,
            timing=str(tpath),
        )
    else:
        data = _load_sliced_sfts(sft_paths, gps_start, gps_end, fetch_band, tpath)

    w0, w1 = data.window_gps
    t_span = float(w1 - w0)
    t_seg = (t_span - 3600.0) / float(n_segments)
    tref = 0.5 * (w0 + w1)
    f_inj_tref = float(inj["f0_ref"]) + fd_inj * (tref - float(inj["ref_gps"]))

    # Single-stage directed F-statistic search over [f_inj - half_band_hz, f_inj + half_band_hz]
    # Use a low recording threshold so we also capture the local noise background and peak shape.
    x_rec = max(4.0 * n_segments, 4.0 * n_segments + 1.0 * math.sqrt(8.0 * n_segments))
    plan_doc = {
        "schema": "vernier-plan/1",
        "meta": {"name": f"o4a_pulsar{pulsar_id}_directed"},
        "box": {
            "sky": {"ra": ra_rad, "dec": dec_rad},
            "ref_time_gps": tref,
            "f": [f_inj_tref - half_band_hz, f_inj_tref + half_band_hz],
            "fd": {"rule": "range", "lo": fd_inj - 1.0e-12, "hi": fd_inj + 1.0e-12},
            "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "pad": "R2",
        },
        "data": {
            "detectors": list(data.detectors),
            "window_gps": [w0, w1],
            "T_read": t_span,
            "T_sft": float(data.T_sft),
            "layout_sha256": data.layout_sha256,
            "noise": data.noise,
            "line_mask_sha256": data.layout["line_mask_sha256"],
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": True,
            "tile": {"df_hz": 2.0 * half_band_hz, "halo_hz": "auto"},
        },
        "spectra": [
            {
                "id": "s0",
                "kind": "fstat_seg",
                "emit": "power",
                "T_seg": t_seg,
                "segments": {"select": "central", "count": int(n_segments)},
                "P": 2,
                "cols": {"fd": 1, "fdd": 1},
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": t_seg,
                "L": float(n_segments) * t_seg,
                "N": int(n_segments),
                "spectra": "s0",
                "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                "wander": {"delta": [0, 0], "J": 0},
                "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                "select": {"kind": "union_final", "x": x_rec, "alpha": 0.01},
            }
        ],
        "rng": {"seed": 2026, "generator": "philox4x32-10"},
    }
    planmod.validate(plan_doc)
    design = vernier.Design.from_plan(plan_doc)
    res = design.run(data, threads=threads)

    # Local ASD
    asd_info = data.asd(band=(f_inj_tref - 0.1, f_inj_tref + 0.1), width_hz=0.2)
    sqrt_sn_harm = float(np.nanmedian(asd_info["sqrt_sn"]))
    per_det_asd = {d: float(np.nanmedian(v)) for d, v in asd_info["per_detector"].items()}

    # Background stats (chi2 with 4*N dof)
    dof = 4 * int(n_segments)
    chi2_mean = float(dof)
    chi2_std = math.sqrt(2.0 * dof)

    # Top candidates and zoom spectrum within +-0.4 mHz around f_inj_tref
    f_arr = np.asarray(res.candidates.f, dtype=np.float64)
    s_arr = np.asarray(res.candidates.stat, dtype=np.float64)
    fd_arr = np.asarray(res.candidates.fd, dtype=np.float64)

    order = np.argsort(-s_arr)
    top_cands = []
    for idx in order[:10]:
        st = float(s_arr[idx])
        fv = float(f_arr[idx])
        top_cands.append(
            {
                "f_hz": fv,
                "fd_hz_s": float(fd_arr[idx]),
                "stat": round(st, 3),
                "df_uhz": round((fv - f_inj_tref) * 1e6, 4),
                "chi2_sigma": round((st - chi2_mean) / chi2_std, 2),
            }
        )

    # Keep a compact spectrum over +-0.4 mHz (or full window top peaks) for plotting
    zoom_half = 0.0005 if n_segments == 1 else 0.00025
    zmask = np.abs(f_arr - f_inj_tref) <= zoom_half
    z_idx = np.argsort(f_arr[zmask])
    z_f = f_arr[zmask][z_idx]
    z_s = s_arr[zmask][z_idx]

    # Also keep full-band sparse envelope (binned into 200 frequency bins across search band)
    edges = np.linspace(f_inj_tref - half_band_hz, f_inj_tref + half_band_hz, 201)
    env_f = []
    env_s = []
    for b_i in range(len(edges) - 1):
        m = (f_arr >= edges[b_i]) & (f_arr < edges[b_i + 1])
        env_f.append(round(0.5 * (edges[b_i] + edges[b_i + 1]) - f_inj_tref, 7))
        env_s.append(round(float(np.max(s_arr[m])) if np.any(m) else chi2_mean, 3))

    df_bin_uhz = 1e6 / (2.0 * t_seg)  # P=2 oversampling bin width
    return {
        "injected": {
            "id": int(inj["id"]),
            "name": str(inj["name"]),
            "ra_rad": ra_rad,
            "dec_rad": dec_rad,
            "f_at_ref_hz": f_inj_tref,
            "fd_hz_s": fd_inj,
            "h0": float(inj["h0"]),
            "cosi": float(inj["cosi"]),
            "psi": float(inj["psi"]),
            "phi0": float(inj["phi0"]),
            "ref_gps_catalog": float(inj["ref_gps"]),
        },
        "observation": {
            "run": "O4a",
            "gps_start": float(gps_start),
            "gps_end": float(gps_end),
            "window_gps": [float(w0), float(w1)],
            "duration_days": float(duration_days),
            "ref_time_gps": tref,
            "n_sfts": {d: int(data.n_sfts[d]) for d in data.detectors},
            "asd_harm": sqrt_sn_harm,
            "asd_per_detector": per_det_asd,
        },
        "search": {
            "n_segments": int(n_segments),
            "T_seg_s": float(t_seg),
            "df_bin_uhz": round(df_bin_uhz, 4),
            "half_band_hz": float(half_band_hz),
            "threshold_record": round(x_rec, 2),
            "chi2_dof": dof,
            "chi2_mean": chi2_mean,
            "chi2_std": round(chi2_std, 3),
            "n_candidates": int(len(s_arr)),
            "best": top_cands[0] if top_cands else None,
            "top_candidates": top_cands,
            "wall_s": round(time.monotonic() - t0_wall, 2),
        },
        "spectrum_envelope": {
            "df_hz": env_f,
            "max_2F": env_s,
        },
        "spectrum_zoom": {
            "df_uhz": [round((float(fv) - f_inj_tref) * 1e6, 4) for fv in z_f],
            "stat": [round(float(sv), 3) for sv in z_s],
        },
    }


def run_all_recoveries(
    *,
    p3_sfts: Sequence[str | Path] | None = None,
    p5_sfts: Sequence[str | Path] | None = None,
    save_path: Path | None = RECOVERY_PATH,
    threads: int = 1,
) -> dict[str, Any]:
    """Run O4a hardware-injection recoveries for Pulsar 3 (108.857 Hz) and Pulsar 5 (52.808 Hz)."""
    p3 = recover_pulsar(
        3,
        gps_start=DEFAULT_GPS_START,
        duration_days=30.0,
        n_segments=6,
        half_band_hz=0.005,
        sft_paths=p3_sfts,
        timing_path=DATA_DIR / "timing_p3_tmp.npz",
        threads=threads,
    )
    p5 = recover_pulsar(
        5,
        gps_start=DEFAULT_GPS_START,
        duration_days=2.0,
        n_segments=1,
        half_band_hz=0.005,
        sft_paths=p5_sfts,
        timing_path=DATA_DIR / "timing_p5_tmp.npz",
        threads=threads,
    )
    # Remove temporary timing tables; keep only the compact recovery JSON
    for tmp in (DATA_DIR / "timing_p3_tmp.npz", DATA_DIR / "timing_p5_tmp.npz"):
        if tmp.exists():
            tmp.unlink()
    out = {
        "vernier_version": vernier.__version__,
        "pulsar3": p3,
        "pulsar5": p5,
    }
    if save_path is not None:
        save_path.parent.mkdir(parents=True, exist_ok=True)
        save_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def load_saved_recoveries() -> dict[str, Any]:
    """Load the precomputed O4a hardware-injection recovery JSON."""
    return json.loads(RECOVERY_PATH.read_text(encoding="utf-8"))
