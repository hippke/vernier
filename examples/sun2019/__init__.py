# SPDX-License-Identifier: GPL-3.0-or-later
"""Helper package for reproducing Fig. 3 and Fig. 4 of Sun, Melatos & Lasky (2019) with Vernier."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .run_mc import quantile_99_with_bootstrap, run_monte_carlo, run_single_example
from .injector import (
    ALPHA,
    COSIS,
    DATA_DIR,
    DEFAULT_TIMING_PATH,
    DELTA,
    DETS,
    DF_2STAR,
    DF_STAR,
    EXAMPLE_PARAMS,
    F_STAR_0,
    FULL_BAND,
    H0_GRID,
    N_SEG,
    N_SFT,
    NARROW_BAND,
    SFT_T0,
    SQRT_SN,
    SUN2019_PUBLISHED,
    T0_GPS,
    T_COH,
    T_OBS,
    T_SFT,
    THETAS_DEG,
    DualHarmonicInjector,
    band_limits,
    harmonic_complex_amplitudes,
    load_timing_tables,
    rotor_amplitudes,
    ssb_partition,
    wander_path,
)
from .tracker import DualHarmonicTracker, build_lowlevel_data, make_maxplus_plan


def load_saved_results(data_dir: Path = DATA_DIR) -> tuple[dict[str, Any], dict[str, Any]]:
    """Load the precomputed ``fig4_results.json`` and ``example_track.json``."""
    data_dir = Path(data_dir)
    fig4 = json.loads((data_dir / "fig4_results.json").read_text(encoding="utf-8"))
    example = json.loads((data_dir / "example_track.json").read_text(encoding="utf-8"))
    return fig4, example


__all__ = [
    "ALPHA",
    "COSIS",
    "DATA_DIR",
    "DEFAULT_TIMING_PATH",
    "DELTA",
    "DETS",
    "DF_2STAR",
    "DF_STAR",
    "EXAMPLE_PARAMS",
    "F_STAR_0",
    "FULL_BAND",
    "H0_GRID",
    "N_SEG",
    "N_SFT",
    "NARROW_BAND",
    "SFT_T0",
    "SQRT_SN",
    "SUN2019_PUBLISHED",
    "T0_GPS",
    "T_COH",
    "T_OBS",
    "T_SFT",
    "THETAS_DEG",
    "DualHarmonicInjector",
    "DualHarmonicTracker",
    "band_limits",
    "build_lowlevel_data",
    "harmonic_complex_amplitudes",
    "load_saved_results",
    "load_timing_tables",
    "make_maxplus_plan",
    "quantile_99_with_bootstrap",
    "rotor_amplitudes",
    "run_monte_carlo",
    "run_single_example",
    "ssb_partition",
    "wander_path",
]
