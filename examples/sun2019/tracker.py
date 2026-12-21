# SPDX-License-Identifier: GPL-3.0-or-later
"""Vernier MAXPLUS_TRACK wrapper for single- and dual-harmonic spin-wandering searches.

Uses Vernier's C library entry point ``vn_x_track_harmonics`` (exposed via
``vernier.lowlevel``) to run one-stage ``MAXPLUS_TRACK`` (Van Herk max-plus
dynamic programming with transition tolerance ``delta = 1``) on:

- ``"f"``    : fundamental spin frequency ``f*`` (segment resolution ``1 / (4 T_coh)``),
- ``"2f"``   : second harmonic ``2 f*`` (segment resolution ``1 / (2 T_coh)``),
- ``"dual"`` : joint sum of ``2F(f*) + 2F(2 f*)`` mapped onto the ``f*`` grid.
"""
from __future__ import annotations

import json
import time
from typing import Any

import numpy as np

from vernier import ephem, lowlevel
from vernier import plan as planmod

from .injector import (
    ALPHA,
    DELTA,
    DETS,
    N_SEG,
    N_SFT,
    SFT_T0,
    T0_GPS,
    T_COH,
    T_OBS,
    T_SFT,
    load_timing_tables,
)

_LIB_CACHE = None


def _get_lib():
    global _LIB_CACHE
    if _LIB_CACHE is None:
        _LIB_CACHE = lowlevel.load()
    return _LIB_CACHE


def make_maxplus_plan(
    f_lo: float,
    f_hi: float,
    harmonic: int,
    threshold: float,
    p_over: int,
    *,
    resampler: str = "wls",
    fs_over_band: float = 1.25,
) -> dict[str, Any]:
    """Build a one-stage ``vernier-plan/1`` dictionary for ``MAXPLUS_TRACK``."""
    return {
        "schema": "vernier-plan/1",
        "meta": {
            "shape": "delta_tracked",
            "family": "MAXPLUS_TRACK",
            "delta": 1,
            "J": 0,
            "label": f"sun2019_h{harmonic}",
        },
        "box": {
            "sky": {"ra": ALPHA, "dec": DELTA},
            "ref_time_gps": T0_GPS,
            "f": [harmonic * float(f_lo), harmonic * float(f_hi)],
            "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "rect_at_fmax": True,
            "pad": "none",
        },
        "data": {
            "detectors": list(DETS),
            "window_gps": [SFT_T0, SFT_T0 + N_SFT * T_SFT],
            "T_read": N_SFT * T_SFT,
            "T_sft": T_SFT,
            "layout_sha256": None,
            "noise": "known",
            "line_mask_sha256": None,
        },
        "prep": {
            "resampler": {"kind": resampler, "taps": 12},
            "fs_over_band": fs_over_band,
            "dechirp": "tile_centre",
            "merge_detectors": True,
            "tile": {"df_hz": 10.0, "halo_hz": "auto"},
        },
        "spectra": [
            {
                "id": "seg",
                "kind": "fstat_seg",
                "emit": "power",
                "T_seg": T_COH,
                "segments": {"select": "all", "count": N_SEG},
                "P": int(p_over),
                "cols": {"fd": 1, "fdd": 1},
                "subbin_shift": "none",
                "storage": "f32",
            }
        ],
        "stages": [
            {
                "k": 0,
                "T": T_COH,
                "L": T_OBS,
                "N": N_SEG,
                "spectra": "seg",
                "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                "select": {
                    "kind": "empirical",
                    "x": float(threshold),
                    "cap": {"per_tile": 2_000_000, "overflow": "declare"},
                },
                "wander": {"delta": [1, 1], "J": 0},
            }
        ],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
    }


def _compile_plan(doc: dict[str, Any]) -> lowlevel.Plan:
    lib = _get_lib()
    try:
        raw = planmod.canonical_bytes(doc)
    except Exception:
        raw = json.dumps(doc, sort_keys=True).encode("utf-8")
    return lowlevel.Plan(lib, raw)


def build_lowlevel_data(
    bins: dict[str, np.ndarray],
    k_lo: int,
    tables: dict[str, ephem.TimingTable],
) -> lowlevel.Data:
    """Wrap in-memory SFT arrays and timing tables as a ``vernier.lowlevel.Data`` handle."""
    lib = _get_lib()
    t_start = SFT_T0 + T_SFT * np.arange(N_SFT, dtype=np.float64)
    timing_desc = [
        {
            "t0_gps": t.t0_gps,
            "dt": t.dt,
            "delay": t.delay,
            "ddelay": t.ddelay,
            "a": t.a,
            "b": t.b,
        }
        for t in (tables[det] for det in DETS)
    ]
    desc = {
        "source": "arrays",
        "noise": "known",
        "sqrt_sn_known": [1.0, 1.0],
        "timing": timing_desc,
        "arrays": [
            {
                "detector": det,
                "T_sft": T_SFT,
                "k0": int(k_lo),
                "t_start": t_start,
                "bins": bins[det],
            }
            for det in DETS
        ],
    }
    return lowlevel.Data(lib, desc)


class DualHarmonicTracker:
    """Compiled Vernier ``MAXPLUS_TRACK`` plans for ``f*``, ``2f*``, and joint tracking."""

    def __init__(
        self,
        f_lo: float,
        f_hi: float,
        *,
        tables: dict[str, ephem.TimingTable] | None = None,
        x_f: float = 90.0,
        x_2f: float = 115.0,
        x_dual: float = 180.0,
        resampler: str = "wls",
        fs_over_band: float = 1.25,
    ) -> None:
        self.band = (float(f_lo), float(f_hi))
        self.tables = load_timing_tables() if tables is None else tables
        kw = dict(resampler=resampler, fs_over_band=fs_over_band)
        self._p1 = _compile_plan(make_maxplus_plan(f_lo, f_hi, 1, x_f, 4, **kw))
        self._p2 = _compile_plan(make_maxplus_plan(f_lo, f_hi, 2, x_2f, 2, **kw))
        self._pd = _compile_plan(make_maxplus_plan(f_lo, f_hi, 1, x_dual, 4, **kw))

    def wrap_data(
        self,
        b1: dict[str, np.ndarray],
        k1: int,
        b2: dict[str, np.ndarray],
        k2: int,
    ) -> tuple[lowlevel.Data, lowlevel.Data]:
        """Convert SFT dictionaries for ``f*`` and ``2f*`` into low-level handles."""
        return (
            build_lowlevel_data(b1, k1, self.tables),
            build_lowlevel_data(b2, k2, self.tables),
        )

    def track(
        self,
        mode: str,
        d1: lowlevel.Data,
        d2: lowlevel.Data,
        *,
        threads: int = 1,
    ) -> dict[str, Any]:
        """Run ``MAXPLUS_TRACK`` for ``mode`` in ``{"f", "2f", "dual"}``.

        Returns a dict with ``stat`` (best-track sum of ``2F``), ``f_end``,
        ``path_fstar`` (recovered spin frequency ``f*(t)`` per 5-day segment),
        ``n_surv``, ``wall_s``, and ``phase_ns`` (prep, spectra, sum, combine).
        """
        lib = _get_lib()
        ffi, clib = lib.ffi, lib.lib
        if mode == "f":
            plans, datas, harm = [self._p1], [d1], [1]
        elif mode == "2f":
            plans, datas, harm = [self._p2], [d2], [1]
        elif mode == "dual":
            plans, datas, harm = [self._pd, self._p2], [d1, d2], [1, 2]
        else:
            raise ValueError(f"unknown tracking mode: {mode!r}")

        pp = ffi.new("const vn_plan *[]", [p.ptr for p in plans])
        dd = ffi.new("const vn_data *[]", [d.ptr for d in datas])
        hh = ffi.new("int32_t[]", harm)
        best_stat = ffi.new("float *")
        best_f = ffi.new("double *")
        path = ffi.new("double[]", N_SEG)
        n_surv = ffi.new("int64_t *")
        ns_phase = ffi.new("double[]", 4)

        t0 = time.perf_counter()
        status = clib.vn_x_track_harmonics(
            pp, dd, hh, len(harm), 0, int(threads), best_stat, best_f, path, n_surv, ns_phase
        )
        lib.check(status, "vn_x_track_harmonics")
        wall = time.perf_counter() - t0

        n_s = int(n_surv[0])
        scale = 0.5 if mode == "2f" else 1.0
        if n_s > 0:
            raw_path = np.array([path[i] for i in range(N_SEG)], dtype=np.float64) * scale
        else:
            raw_path = np.full(N_SEG, np.nan, dtype=np.float64)
        return {
            "stat": float(best_stat[0]),
            "f_end": float(best_f[0]) * scale,
            "path_fstar": raw_path,
            "n_surv": n_s,
            "wall_s": wall,
            "phase_ns": [float(ns_phase[i]) for i in range(4)],
        }

    def track_all(
        self,
        b1: dict[str, np.ndarray],
        k1: int,
        b2: dict[str, np.ndarray],
        k2: int,
        *,
        threads: int = 1,
    ) -> dict[str, dict[str, Any]]:
        """Run all three trackers (``f``, ``2f``, ``dual``) on the same SFT data."""
        d1, d2 = self.wrap_data(b1, k1, b2, k2)
        return {mode: self.track(mode, d1, d2, threads=threads) for mode in ("f", "2f", "dual")}
