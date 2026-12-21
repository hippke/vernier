# SPDX-License-Identifier: GPL-3.0-or-later
"""Bank-geometry 3-way agreement test (C plan decoder, bank twin, and planner step model).

Compares the three hand-maintained copies of Vernier's bank geometry per stage on compact, self-contained plans
covering every stage kind, provider, combiner, family (N1-N4, mtf, fdmt_subcoh_zoom, sc_bcc, k1_coh, ss_chain,
delta_tracked), gapped/gap-free layouts, Js > 1, anchored/nested shifts, and frequencies (50 / 200 / 800 Hz):

  1. C `src/exec/plan.c:derive()` (via `lowlevel.Plan` / `vn_plan_stage` and `vn_bank_realise` / `vn_bank_count`).
  2. Python `vernier.twins_bank.plan_bank_geom()` (+ `gsemi` / `stage_metric` / `BankTile.count`).
  3. Python `vernier.planner_shapes` (`_stage_steps_vec`, `_stage_metric_3x3`, `stage0_drift_lattice`,
     `stage0_resolution`, `stage0_exact_count_tiles`).

Tolerance: exact equality for integers/booleans, rel=1e-12 (abs=1e-18 for near-zero) for floats.
Total runtime target: < 2 s (`@pytest.mark.smoke`). Skips cleanly if `libvernier.so` is not built.
"""
import math
import os
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod, planner_shapes as S, twins_bank as tb

ROOT = Path(__file__).resolve().parents[2]
pytestmark = pytest.mark.smoke

T0_GPS = 1368975618.0


@pytest.fixture(scope="module")
def ll():
    lib_path = Path(os.environ.get("VERNIER_LIB") or (ROOT / "build" / "libvernier.so"))
    if not lib_path.is_file():
        pytest.skip(f"libvernier.so not built at {lib_path}")
    return lowlevel.load(str(lib_path))


# ---- Compact self-contained plan builders (no external data files) --------------------------------------------------
def _base_plan(name, f_hz, df_hz, T_read, spectra, stages, *,
               fd_lo=-2e-9, fd_hi=0.0, fdd_lo=0.0, fdd_hi=2e-16,
               tile_dfd=None, tile_dfdd=None, merge_det=None, dechirp="tile_centre",
               ref_off=0.0, pad="R2", shape=None):
    if merge_det is None:
        merge_det = not any(sp["kind"] in ("fft_seg", "dib", "h4", "sc_a") for sp in spectra)
    w0 = T0_GPS
    w1 = w0 + max(T_read, 4.0 * 1800.0)
    tile = {"df_hz": float(df_hz)}
    if tile_dfd is not None:
        tile["dfd"] = float(tile_dfd)
    if tile_dfdd is not None:
        tile["dfdd"] = float(tile_dfdd)
    meta = {"name": name}
    if shape:
        meta["shape"] = shape
    return {
        "schema": "vernier-plan/1",
        "meta": meta,
        "box": {
            "sky": {"ra": 1.0, "dec": 0.5},
            "ref_time_gps": 0.5 * (w0 + w1) + float(ref_off),
            "f": [float(f_hz), float(f_hz + df_hz)],
            "fd": {"rule": "range", "lo": float(fd_lo), "hi": float(fd_hi)},
            "fdd": {"rule": "range", "lo": float(fdd_lo), "hi": float(fdd_hi)},
            "pad": pad,
        },
        "data": {
            "detectors": ["H1", "L1"],
            "window_gps": [w0, w1],
            "T_read": float(T_read),
            "T_sft": 1800.0,
            "noise": "known",
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": dechirp,
            "merge_detectors": merge_det,
            "tile": tile,
        },
        "spectra": spectra,
        "stages": stages,
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
    }


def _plans():
    """Return ordered dict of compact plans covering all stage kinds, providers, combiners, families, and frequencies."""
    out = {}

    # 1. N1 / azf_zoom at 50 Hz: dib (P=4 -> eff_P=2) + lazy zoom COH_DIRECT
    T0 = 3600.0
    out["n1_azf_dib_zoom_50hz"] = _base_plan(
        "n1_azf_dib_zoom_50hz", 50.0, 0.05, 4 * T0,
        spectra=[
            {"id": "s0", "kind": "dib", "emit": "power", "T_seg": T0,
             "segments": {"select": "all", "count": 4}, "P": 4},
            {"id": "sz", "kind": "zoom", "emit": "power", "T_seg": 4 * T0,
             "segments": {"select": "central", "count": 1}, "P": 2, "lazy": True},
        ],
        stages=[
            {"k": 0, "T": T0, "L": 4 * T0, "N": 4, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 16, "x": 32.0}},
            {"k": 1, "T": 4 * T0, "L": 4 * T0, "N": 1, "spectra": "sz",
             "combine": {"kind": "COH_DIRECT", "variant": "zoom"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [2, 1, 0], "m_max": 32, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 40.0}},
        ],
        fdd_hi=0.0, merge_det=False, shape="azf_zoom",
    )

    # 2. N1 / h4 + coh_span (span_dft) at 200 Hz: h4 (P=4 -> eff_P=2) + span_dft
    out["n1_h4_dft_200hz"] = _base_plan(
        "n1_h4_dft_200hz", 200.0, 0.02, 4 * T0,
        spectra=[
            {"id": "s0", "kind": "h4", "emit": "power", "T_seg": T0,
             "segments": {"select": "all", "count": 4}, "P": 4},
            {"id": "sc", "kind": "coh_span", "emit": "power", "T_seg": 4 * T0,
             "segments": {"select": "central", "count": 1}, "P": 2, "lazy": True},
        ],
        stages=[
            {"k": 0, "T": T0, "L": 4 * T0, "N": 4, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 16, "x": 32.0}},
            {"k": 1, "T": 4 * T0, "L": 4 * T0, "N": 1, "spectra": "sc",
             "combine": {"kind": "COH_DIRECT", "variant": "dft"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [2, 1, 0], "m_max": 32, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 40.0}},
        ],
        fdd_hi=1e-12, merge_det=False, shape="azf_zoom",
    )

    # 3. N2 / fdmt_subcoh_zoom (Js=1) at 200 Hz: fft_seg + fdmt -> child_batch -> xfft -> zoom
    N2 = 32
    out["n2_fdmt_subcoh_js1_200hz"] = _base_plan(
        "n2_fdmt_subcoh_js1_200hz", 200.0, 0.01, N2 * T0,
        spectra=[
            {"id": "coarse", "kind": "fft_seg", "emit": "power", "T_seg": T0,
             "segments": {"select": "all", "count": N2}, "P": 2},
            {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": T0,
             "segments": {"select": "all", "count": N2}, "P": 4, "cols": {"fd": 1}},
            {"id": "zoom", "kind": "zoom", "emit": "power", "T_seg": N2 * T0,
             "segments": {"select": "central", "count": 1}, "P": 2, "lazy": True},
        ],
        stages=[
            {"k": 0, "T": T0, "L": N2 * T0, "N": N2, "spectra": "coarse",
             "combine": {"kind": "INCOH_TREE", "variant": "fdmt", "tree": {"L": 5, "G_inc": 1, "Ms": 0}},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 4 * N2, "x": 160.0}},
            {"k": 1, "T": T0, "L": N2 * T0, "N": N2, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [1, 1, 1], "m_max": 27, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "chi2_tail", "q": 1e-3, "dof": 4 * N2, "x": 180.0}},
            {"k": 2, "T": 8 * T0, "L": N2 * T0, "N": 4, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "xfft", "G": 8},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [2, 2, 1], "m_max": 125, "shift": "uniform_cell", "rng_stream": 2},
             "select": {"kind": "chi2_tail", "q": 1e-4, "dof": 16, "x": 45.0}},
            {"k": 3, "T": N2 * T0, "L": N2 * T0, "N": 1, "spectra": "zoom",
             "combine": {"kind": "COH_DIRECT", "variant": "zoom"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [2, 2, 1], "m_max": 125, "shift": "uniform_cell", "rng_stream": 3},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 50.0}},
        ],
        fd_lo=-5e-8, fdd_hi=5e-14, shape="fdmt_subcoh_zoom",
    )

    # 4. N2 / fdmt_subcoh_zoom with Js=5 > 1 (sc_a cols.fd=5, sc_R=0 + cs_fdmt) at 800 Hz
    out["n2_fdmt_subcoh_js5_800hz"] = _base_plan(
        "n2_fdmt_subcoh_js5_800hz", 800.0, 0.01, N2 * T0,
        spectra=[
            {"id": "coarse", "kind": "sc_a", "emit": "power", "T_seg": T0,
             "segments": {"select": "all", "count": N2}, "P": 4, "cols": {"fd": 5, "fdd": 1}, "sc_R": 0},
            {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": T0,
             "segments": {"select": "all", "count": N2}, "P": 4, "cols": {"fd": 5, "fdd": 1}},
        ],
        stages=[
            {"k": 0, "T": T0, "L": N2 * T0, "N": N2, "spectra": "coarse",
             "combine": {"kind": "INCOH_TREE", "variant": "cs_fdmt", "tree": {"L": 5, "G_inc": 1, "Ms": 2}},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 4 * N2, "x": 160.0}},
            {"k": 1, "T": T0, "L": N2 * T0, "N": N2, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [1, 1, 1], "m_max": 27, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "chi2_tail", "q": 1e-3, "dof": 4 * N2, "x": 180.0}},
            {"k": 2, "T": 16 * T0, "L": N2 * T0, "N": 2, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "xfft", "G": 16},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [2, 2, 1], "m_max": 125, "shift": "uniform_cell", "rng_stream": 2},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 8, "x": 55.0}},
        ],
        fd_lo=-5e-8, fdd_hi=5e-14, shape="fdmt_subcoh_zoom",
    )

    # 5. N3 / mtf at 800 Hz: sc_a (P=4 -> eff_P=2) + cs_fdmt -> child_batch -> COH_SEGCOMB rec (P=8)
    N3 = 64
    out["n3_mtf_sca_csfdmt_800hz"] = _base_plan(
        "n3_mtf_sca_csfdmt_800hz", 800.0, 0.005, N3 * T0,
        spectra=[
            {"id": "coarse", "kind": "sc_a", "emit": "power", "T_seg": T0,
             "segments": {"select": "all", "count": N3}, "P": 4, "cols": {"fd": 4, "fdd": 1}, "sc_R": 0},
            {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": T0,
             "segments": {"select": "all", "count": N3}, "P": 8, "cols": {"fd": 4, "fdd": 1}},
        ],
        stages=[
            {"k": 0, "T": T0, "L": N3 * T0, "N": N3, "spectra": "coarse",
             "combine": {"kind": "INCOH_TREE", "variant": "cs_fdmt", "tree": {"L": 6, "G_inc": 1, "Ms": 2}},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 4 * N3, "x": 300.0}},
            {"k": 1, "T": T0, "L": N3 * T0, "N": N3, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [1, 1, 1], "m_max": 27, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "chi2_tail", "q": 1e-3, "dof": 4 * N3, "x": 320.0}},
            {"k": 2, "T": 8 * T0, "L": N3 * T0, "N": 8, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 8},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "win": [2, 2, 1], "m_max": 125, "shift": "uniform_cell", "rng_stream": 2},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 32, "x": 85.0}},
        ],
        fd_lo=-2e-8, fdd_hi=5e-14, shape="mtf",
    )

    # 6. N4 / sc_bcc at 200 Hz: a3star semi (with f_stride_q0 & contraction) -> a3star semi children -> a3star coh
    T4 = 7200.0
    N4 = 16
    out["n4_sc_bcc_200hz"] = _base_plan(
        "n4_sc_bcc_200hz", 200.0, 0.002, N4 * T4,
        spectra=[
            {"id": "coarse", "kind": "fstat_seg", "emit": "power", "T_seg": T4,
             "segments": {"select": "all", "count": N4}, "P": 4, "cols": {"fd": 2}},
            {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": T4,
             "segments": {"select": "all", "count": N4}, "P": 4, "cols": {"fd": 2}},
        ],
        stages=[
            {"k": 0, "T": T4, "L": N4 * T4, "N": N4, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "bcc"},
             "bank": {"kind": "a3star", "metric": "semi", "mu": 0.3,
                      "f_stride_q0": 2, "contraction": 0.92, "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 4 * N4, "x": 95.0}},
            {"k": 1, "T": 4 * T4, "L": N4 * T4, "N": 4, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 4},
             "bank": {"kind": "children", "lattice": "a3star", "metric": "semi", "mu": 0.3,
                      "enclosure": "minkowski_ellipsoid", "m_max": 256, "shift": "uniform_cell", "rng_stream": 1},
             "select": {"kind": "chi2_tail", "q": 1e-3, "dof": 16, "x": 40.0}},
            {"k": 2, "T": N4 * T4, "L": N4 * T4, "N": 1, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": N4},
             "bank": {"kind": "children", "lattice": "a3star", "metric": "coh", "mu": 0.2,
                      "enclosure": "minkowski_ellipsoid", "m_max": 256, "shift": "uniform_cell", "rng_stream": 2},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 45.0}},
        ],
        fd_lo=-5e-9, fdd_hi=5e-15, shape="sc_bcc",
    )

    # 7. k1_coh at 50 Hz: a2star coherent + full-bank COH_SEGCOMB G>1 (step[0] = 1/(2*T))
    out["k1_coh_a2star_50hz"] = _base_plan(
        "k1_coh_a2star_50hz", 50.0, 0.01, 4 * T0,
        spectra=[
            {"id": "s0", "kind": "coh_span", "emit": "power", "T_seg": 4 * T0,
             "segments": {"select": "central", "count": 1}, "P": 2},
        ],
        stages=[
            {"k": 0, "T": 4 * T0, "L": 4 * T0, "N": 1, "spectra": "s0",
             "combine": {"kind": "COH_DIRECT", "variant": "span_fft"},
             "bank": {"kind": "a2star", "metric": "coh", "mu": 0.3, "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 40.0}},
        ],
        fd_lo=-2e-9, fdd_hi=0.0, shape="coherent_prefix",
    )

    out["k1_coh_segcomb_full_50hz"] = _base_plan(
        "k1_coh_segcomb_full_50hz", 50.0, 0.01, 4 * T0,
        spectra=[
            {"id": "s0", "kind": "fstat_seg", "emit": "complex", "T_seg": T0,
             "segments": {"select": "all", "count": 4}, "P": 4, "cols": {"fd": 1}},
        ],
        stages=[
            {"k": 0, "T": 4 * T0, "L": 4 * T0, "N": 1, "spectra": "s0",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 4},
             "bank": {"kind": "fftgrid", "mu": 0.25, "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 40.0}},
        ],
        fd_lo=-2e-9, fdd_hi=1e-13, shape="coherent_prefix",
    )

    # 8. ss_chain anchored + nested + explicit bank.step + rect_fmean at 200 Hz (multi-tile in fd so tile_dfd < box_fd)
    out["ss_chain_anchored_nested_200hz"] = _base_plan(
        "ss_chain_anchored_nested_200hz", 200.0, 0.02, 8 * T0,
        spectra=[
            {"id": "s0", "kind": "sc_a", "emit": "power", "T_seg": T0,
             "segments": {"select": "all", "count": 8}, "P": 4, "cols": {"fd": 4, "fdd": 2}, "sc_R": 0},
            {"id": "s1", "kind": "fstat_seg", "emit": "complex", "T_seg": T0,
             "segments": {"select": "all", "count": 8}, "P": 4, "cols": {"fd": 2, "fdd": 1}},
        ],
        stages=[
            {"k": 0, "T": T0, "L": 8 * T0, "N": 8, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "chi2_tail", "q": 1e-2, "dof": 32, "x": 55.0}},
            {"k": 1, "T": T0, "L": 8 * T0, "N": 8, "spectra": "s0",
             "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window",
                      "step": [1.0 / (2.0 * T0), 1.0 / (2.0 * 7.0 * T0 * T0), 0.0],
                      "win": [1, 2, 1], "m_max": 45, "shift": "nested", "rng_stream": 1},
             "select": {"kind": "chi2_tail", "q": 1e-3, "dof": 32, "x": 65.0}},
            {"k": 2, "T": 4 * T0, "L": 8 * T0, "N": 2, "spectra": "s1",
             "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 4},
             "bank": {"kind": "children", "lattice": "rect_fmean", "enclosure": "rect_window",
                      "win": [2, 2, 1], "m_max": 125, "shift": "nested", "rng_stream": 2},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 8, "x": 45.0}},
        ],
        fd_lo=-4e-8, fdd_hi=4e-14, tile_dfd=2e-8, tile_dfdd=2e-14, shape="ss_chain",
    )

    # 9. MAXPLUS_TRACK on complex fstat_seg (G=4, anchored=1, step[0] = f_bin / G) at 800 Hz
    out["maxplus_complex_anchored_800hz"] = _base_plan(
        "maxplus_complex_anchored_800hz", 800.0, 0.02, 16 * T0,
        spectra=[
            {"id": "s0", "kind": "fstat_seg", "emit": "complex", "T_seg": T0,
             "segments": {"select": "all", "count": 16}, "P": 2, "cols": {"fd": 4, "fdd": 1}},
        ],
        stages=[
            {"k": 0, "T": 4 * T0, "L": 16 * T0, "N": 4, "spectra": "s0",
             "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk", "G": 4},
             "wander": {"delta": [1, 1], "J": 0},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 16, "x": 65.0}},
        ],
        fd_lo=-2e-8, fdd_hi=0.0, tile_dfd=1e-8, shape="delta_tracked",
    )

    # 10. Gapped (adapt_dof + min_valid_frac + non-contiguous segment list -> t_centre != 0) vs gap-free at 200 Hz
    out["gapped_list_adapt_dof_200hz"] = _base_plan(
        "gapped_list_adapt_dof_200hz", 200.0, 0.02, 8 * T0,
        spectra=[
            {"id": "s0", "kind": "fft_seg", "emit": "power", "T_seg": T0,
             "segments": {"select": "list", "list": [0, 1, 2, 5, 6, 7]}, "P": 2, "min_valid_frac": 0.5},
        ],
        stages=[
            {"k": 0, "T": T0, "L": 6 * T0, "N": 6, "spectra": "s0",
             "segments": {"select": "list", "list": [0, 1, 2, 5, 6, 7]},
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
             "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
             "select": {"kind": "union_final", "alpha": 0.01, "dof": 24, "x": 60.0,
                        "adapt_dof": True, "q_t": 1e-3}},
        ],
        fd_lo=-2e-8, fdd_hi=1e-14, merge_det=False, ref_off=1800.0, shape="ss_chain",
    )

    return out


PLANS = _plans()


def _c_tile_realise(ll, cp, p, k, tile_id=0, count=True):
    """Exact C vn_bank_realise (and optionally vn_bank_count) on stage k, tile tile_id."""
    ffi, lib = ll.ffi, ll.lib
    st = ffi.new("vn_stage_spec *", cp.stage(k))
    box = ffi.new("vn_box *", cp.box())
    t = cp.tile(tile_id)
    ct = ffi.new("vn_tile_geom *")
    for key in ("f", "fd", "fdd"):
        setattr(ct, key, t[key])
    for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
        setattr(ct, key, t[key])
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(
        p["rng"]["seed"], k, 0xFFFFFFFF, 1, p["stages"][k]["bank"].get("rng_stream", 0)
    ))
    bt = ffi.new("vn_bank_tile *")
    ll.check(lib.vn_bank_realise(st, box, ct, rng, bt), "vn_bank_realise")
    if not count:
        return bt, None, t
    n = ffi.new("int64_t *")
    ll.check(lib.vn_bank_count(bt, box, ct, n), "vn_bank_count")
    return bt, int(n[0]), t


# ---- 1. Copy 1 (C plan.c:derive) vs Copy 2 (twins_bank.plan_bank_geom) + stage-0 count/drift helpers ----------------
@pytest.mark.parametrize("name", list(PLANS.keys()))
def test_c_derive_agrees_with_twins_bank_and_stage0_helpers(ll, name):
    """C plan.c derive() == twins_bank.plan_bank_geom() on every stage (f_bin_hz, eff_P, step, anchored, t_centre,
    nest_cell, and tile-0 bank count), plus planner_shapes stage0_drift_lattice & stage0_exact_count_tiles."""
    p = PLANS[name]
    planmod.validate(p)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    spec_by_id = {s["id"]: s for s in p["spectra"]}

    for k, st in enumerate(p["stages"]):
        cb = cp.stage(k).bank
        gb = tb.plan_bank_geom(p, k)
        sp = spec_by_id[st["spectra"]]

        # f_bin_hz & eff_P
        assert cb.f_bin_hz == pytest.approx(gb["f_bin_hz"], rel=1e-12, abs=0.0), (name, k, "f_bin_hz")
        eff_p_c = int(round(1.0 / (cb.f_bin_hz * sp["T_seg"])))
        eff_p_py = int(round(1.0 / (gb["f_bin_hz"] * sp["T_seg"])))
        want_eff_p = 2 if sp["kind"] in ("dib", "h4", "sc_a") else int(sp["P"])
        assert eff_p_c == eff_p_py == want_eff_p, (name, k, "eff_P")

        # fd/fdd/f lattice steps
        for d in range(3):
            assert cb.step[d] == pytest.approx(gb["step"][d], rel=1e-12, abs=1e-30), (name, k, f"step[{d}]")
            assert (cb.step[d] == 0.0) == (gb["step"][d] == 0.0), (name, k, f"step[{d}] zero")

        # anchored, t_centre, nest_cell
        assert int(cb.anchored) == int(gb["anchored"]), (name, k, "anchored")
        assert cb.t_centre == pytest.approx(gb["t_centre"], rel=1e-12, abs=1e-12), (name, k, "t_centre")
        for d in range(3):
            assert cb.nest_cell[d] == pytest.approx(gb["nest_cell"][d], rel=1e-12, abs=1e-30), (name, k, f"nest[{d}]")

        # Tile-0 bank count agreement between C vn_bank_count and Python BankTile.count()
        if st["bank"]["kind"] != "children":
            _, c_cnt, t0 = _c_tile_realise(ll, cp, p, k, tile_id=0, count=True)
            py_bt = tb.BankTile(st, p["box"], t0, seed=p["rng"]["seed"], **gb)
            assert c_cnt == py_bt.count(), (name, k, "tile0 bank count")

    # Stage-0 planner_shapes helpers: stage0_drift_lattice & stage0_exact_count_tiles
    st0 = p["stages"][0]
    cb0 = cp.stage(0).bank
    is_rect0 = st0["bank"]["kind"] in ("fftgrid", "rect_fmean")
    is_incoh0 = st0["combine"]["kind"] in ("INCOH_TREE", "INCOH_DIRECT")
    c_drift = bool(is_rect0 and is_incoh0 and (not cb0.anchored) and (cb0.step[1] > 0.0 or cb0.step[2] > 0.0))
    assert S.stage0_drift_lattice(p) == c_drift, (name, "stage0_drift_lattice")

    # Exact total stage-0 bank count across all tiles: C sum == planner_shapes.stage0_exact_count_tiles
    c_total = sum(_c_tile_realise(ll, cp, p, 0, tile_id=tid, count=True)[1] for tid in range(cp.n_tiles()))
    assert S.stage0_exact_count_tiles(p) == c_total, (name, "stage0_exact_count_tiles")

    # stage0_resolution returns None for metric lattices / MAXPLUS_TRACK and positive float for rectangular banks
    res0 = S.stage0_resolution(p)
    if (not is_rect0) or st0["combine"]["kind"] == "MAXPLUS_TRACK":
        assert res0 is None
    else:
        assert res0 is not None and res0 > 0.0


# ---- 2. 3-way metric diagonal agreement (C metric.c via vn_bank_realise == twins_bank.gsemi == planner_shapes) ------
@pytest.mark.parametrize("metric,T,N,mu", [
    ("coh", 14400.0, 1, 0.3),
    ("coh", 365.0 * 86400.0, 1, 0.2),
    ("semi", 7200.0, 16, 0.3),
    ("semi", 86400.0, 64, 0.25),
    ("semi", 2.0 * 86400.0, 160, 0.18),
])
def test_metric_diagonal_agrees_across_all_three_copies(ll, metric, T, N, mu):
    """Metric entries (g00, g02, g11, g22) agree to rel=1e-12 across C metric.c, twins_bank.gsemi, and
    planner_shapes._stage_metric_3x3."""
    L = T * N
    # Copy 2: twins_bank.gsemi
    G_tb = tb.gsemi(T if metric == "coh" else L, 1 if metric == "coh" else N)
    # Copy 3: planner_shapes._stage_metric_3x3
    g00_s, g02_s, g11_s, g22_s = S._stage_metric_3x3(T, L, N, metric)

    assert g00_s == pytest.approx(G_tb[0][0], rel=1e-12)
    assert g02_s == pytest.approx(G_tb[0][2], rel=1e-12, abs=1e-30)
    assert g11_s == pytest.approx(G_tb[1][1], rel=1e-12)
    assert g22_s == pytest.approx(G_tb[2][2], rel=1e-12)

    # Copy 1: recover G = U^T U from C vn_bank_realise's upper-triangular A3* generator gen = (a/2) * U^-1
    p = _base_plan(
        f"metric_{metric}_{N}", 200.0, 0.01, L,
        spectra=[{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": T,
                  "segments": {"select": "all", "count": N}, "P": 4}],  # P=4 so mu in [0.18, 0.3] is realisable (B2)
        stages=[{"k": 0, "T": T, "L": L, "N": N, "spectra": "s0",
                 "combine": {"kind": "COH_DIRECT" if N == 1 else "INCOH_DIRECT",
                             "variant": "span_fft" if N == 1 else "bcc"},
                 "bank": {"kind": "a3star", "metric": metric, "mu": mu, "shift": "uniform_cell", "rng_stream": 0},
                 "select": {"kind": "union_final", "alpha": 0.01, "dof": 4 * N, "x": 50.0}}],
        fd_lo=-1e-9, fdd_hi=1e-15,
    )
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    bt_c, _, _ = _c_tile_realise(ll, cp, p, 0, tile_id=0, count=False)
    gen = np.array([[bt_c.gen[i][j] for j in range(3)] for i in range(3)], dtype=np.float64)
    half_a = 2.0 * math.sqrt(mu / 5.0)   # A3*: gen = (a/2) * U^-1, a = 4 sqrt(mu/5)
    U = half_a * np.linalg.inv(gen)
    G_c = U.T @ U

    assert G_c[0, 0] == pytest.approx(G_tb[0][0], rel=1e-12)
    assert G_c[0, 2] == pytest.approx(G_tb[0][2], rel=1e-12, abs=1e-12 * G_tb[0][0])
    assert G_c[1, 1] == pytest.approx(G_tb[1][1], rel=1e-12)
    assert G_c[2, 2] == pytest.approx(G_tb[2][2], rel=1e-12)


# ---- 3. Copy 3 (planner_shapes._stage_steps_vec) vs Copy 1 (C plan.c:derive) & Copy 2 (twins_bank.plan_bank_geom) ---
_STEPS_CASES = [
    # Rectangular stages where all 3 copies AGREE on b53a6fa:
    pytest.param("ss_chain_anchored_nested_200hz", 1, id="explicit_step_nested"),
    pytest.param("n2_fdmt_subcoh_js1_200hz", 3, id="coh_direct_zoom_N1_resolved"),

    # Genuine pre-existing b53a6fa drifts in planner_shapes._stage_steps_vec (Audit Rank 5; DO NOT alter lib code):
    pytest.param(
        "n1_azf_dib_zoom_50hz", 0, id="dib_P4_eff_P",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec uses raw P=4 -> (6.944444e-05, 0, 0) "
                "vs plan.c/twins_bank eff_P=2 -> (1.388889e-04, 0, 0)"
            ),
        ),
    ),
    pytest.param(
        "n1_h4_dft_200hz", 1, id="coh_direct_N1_sfd_ge_fd_span",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec zeroes sfd/sfdd when sfd >= fd_span -> (3.472222e-05, 0, 0) "
                "vs plan.c/twins_bank -> (3.472222e-05, 1.867758e-08, 6.138781e-12)"
            ),
        ),
    ),
    pytest.param(
        "n2_fdmt_subcoh_js1_200hz", 0, id="incoh_tree_fdmt_N_vs_Nminus1",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec uses sfd=1/(P*T*L) -> (1.388889e-04, 1.205633e-09, 0) "
                "vs plan.c/twins_bank sfd=f_bin/((n_leaves-1)*T) -> (1.388889e-04, 1.244524e-09, 0)"
            ),
        ),
    ),
    pytest.param(
        "n3_mtf_sca_csfdmt_800hz", 0, id="sca_cs_fdmt_eff_P_and_sfdd",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec uses raw P=4 and sfdd=0 -> (6.944444e-05, 3.014082e-10, 0) "
                "vs plan.c/twins_bank eff_P=2 & sfdd=16*f_bin/dt_span^2 -> (1.388889e-04, 6.123849e-10, 4.320175e-14)"
            ),
        ),
    ),
    pytest.param(
        "n2_fdmt_subcoh_js1_200hz", 2, id="coh_segcomb_N4_semi_vs_coh",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec uses semi metric (N=4) -> (8.680556e-06, 2.678082e-10, 1.256765e-14) "
                "vs plan.c/twins_bank coherent metric -> (8.680556e-06, 2.334698e-09, 3.836738e-13)"
            ),
        ),
    ),
    pytest.param(
        "k1_coh_segcomb_full_50hz", 0, id="coh_segcomb_full_t0fix_and_mu",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "legacy drift: _stage_steps_vec lacks full-bank G>1 step rule, ignores bank.mu=0.25, zeroes sfd/sfdd -> "
                "(1.736111e-05, 0, 0) vs plan.c/twins_bank -> (3.472222e-05, 2.059498e-08, 6.768975e-12)"
            ),
        ),
    ),
    pytest.param(
        "ss_chain_anchored_nested_200hz", 0, id="anchored_sca_cols_vs_incoh_branch",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec enters INCOH_DIRECT N>1 branch -> (6.944444e-05, 2.411265e-09, 0) "
                "vs plan.c/twins_bank anchored cols -> (1.388889e-04, 5.000000e-09, 1.000000e-14)"
            ),
        ),
    ),
    pytest.param(
        "maxplus_complex_anchored_800hz", 0, id="maxplus_box_vs_tile_fd",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec uses box_fd_span/4 -> (3.472222e-05, 5.000000e-09, 0) "
                "vs plan.c/twins_bank tile_dfd/4 -> (3.472222e-05, 2.500000e-09, 0)"
            ),
        ),
    ),
    pytest.param(
        "gapped_list_adapt_dof_200hz", 0, id="incoh_direct_gapped_N_vs_Nminus1",
        marks=pytest.mark.xfail(
            strict=True,
            reason=(
                "b53a6fa drift: _stage_steps_vec uses sfd=1/(P*T*L) -> (1.388889e-04, 6.430041e-09, 0) "
                "vs plan.c/twins_bank sfd=f_bin/((N-1)*T) -> (1.388889e-04, 7.716049e-09, 0)"
            ),
        ),
    ),
]


@pytest.mark.parametrize("name,k", _STEPS_CASES)
def test_planner_shapes_stage_steps_vec_matches_c_and_twins(ll, name, k):
    """Compare planner_shapes._stage_steps_vec (Copy 3) against C plan.c:derive() (Copy 1) and
    twins_bank.plan_bank_geom() (Copy 2)."""
    p = PLANS[name]
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    cb = cp.stage(k).bank
    gb = tb.plan_bank_geom(p, k)

    # Effective (sf, sfd, sfdd) from Copy 1 (C) & Copy 2 (twins_bank)
    c_steps = [cb.step[0] if cb.step[0] > 0.0 else cb.f_bin_hz, cb.step[1], cb.step[2]]
    tb_steps = [gb["step"][0] if gb["step"][0] > 0.0 else gb["f_bin_hz"], gb["step"][1], gb["step"][2]]
    assert c_steps == pytest.approx(tb_steps, rel=1e-12, abs=1e-30)

    # Copy 3: planner_shapes._stage_steps_vec
    spec_ids = {s["id"]: s for s in p["spectra"]}
    bx = S._normalize_box(p["box"])
    ps_steps = S._stage_steps_vec(p["stages"][k], spec_ids, bx)

    for d in range(3):
        assert ps_steps[d] == pytest.approx(c_steps[d], rel=1e-12, abs=1e-30), (
            f"{name} stage {k} dim {d}: planner_shapes={ps_steps[d]:.6e} vs C/twins={c_steps[d]:.6e}"
        )
