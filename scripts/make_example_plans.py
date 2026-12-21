# SPDX-License-Identifier: GPL-3.0-or-later
"""Writes examples/plans/*.plan.json from the reference designs (validated). Run: python3 -I scripts/make_example_plans.py"""
import json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
from vernier import plan as P
DAY = 86400
tau = 1.0414e10
p = {
 "schema": "vernier-plan/1",
 "meta": {"name": "I100 S24-A",
          "source": "Reduced 3-stage semicoherent search example (60 d, 0.1 Hz at 200 Hz, tau 330 yr)",
          "note": "Example multi-stage plan (fstat_seg + INCOH_DIRECT + COH_SEGCOMB)"},
 "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 1371567618.0, "f": [200.0, 200.1],
         "fd": {"rule": "age", "tau_s": tau}, "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": tau},
         "rect_at_fmax": True, "pad": "R2"},
 "data": {"detectors": ["H1", "L1"], "window_gps": [1368975618.0, 1374159618.0], "T_read": 5184000.0, "T_sft": 1800.0,
          "layout_sha256": None, "noise": "known", "line_mask_sha256": None},
 "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "none", "merge_detectors": True,
          "tile": {"df_hz": 0.1, "halo_hz": "auto"}},
 "spectra": [
  {"id": "coarse", "kind": "fstat_seg", "emit": "power", "T_seg": 1.5 * DAY,
   "segments": {"select": "central", "count": 24}, "P": 2, "cols": {"fd": 176, "fdd": 1}, "pad_bins": 2,
   "subbin_shift": "none", "storage": "f32"},
  {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": 7200.0,
   "segments": {"select": "all", "count": 720}, "P": 16, "cols": {"fd": 5, "fdd": 1}, "pad_bins": 16,
   "subbin_shift": "none", "storage": "f32"}],
 "stages": [
  {"k": 0, "T": 1.5 * DAY, "L": 36.0 * DAY, "N": 24, "spectra": "coarse",
   "segments": {"select": "central", "count": 24},
   "combine": {"kind": "INCOH_DIRECT", "variant": "bcc"},
   "bank": {"kind": "a3star", "metric": "semi", "mu": 0.3, "shift": "uniform_cell", "contraction": 0.915,
            "rng_stream": 0},
   "select": {"kind": "chi2_tail", "dof": 96, "q": 1e-6, "x": 176.77757,
              "cap": {"per_tile": 200000, "overflow": "declare"}}},
  {"k": 1, "T": 7.5 * DAY, "L": 60.0 * DAY, "N": 8, "spectra": "fine",
   "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 90},
   "bank": {"kind": "children", "lattice": "a3star", "metric": "semi", "mu": 0.6, "shift": "uniform_cell",
            "enclosure": "minkowski_ellipsoid", "m_max": 4096, "rng_stream": 1},
   "select": {"kind": "fixed", "dof": 32, "x": 90.0, "cap": {"per_cluster": 200, "overflow": "declare"}}},
  {"k": 2, "T": 60.0 * DAY, "L": 60.0 * DAY, "N": 1, "spectra": "fine",
   "combine": {"kind": "COH_SEGCOMB", "variant": "rec", "G": 720},
   "bank": {"kind": "children", "lattice": "a3star", "metric": "coh", "mu": 0.4, "shift": "uniform_cell",
            "enclosure": "minkowski_ellipsoid", "m_max": 4096, "rng_stream": 2},
   "select": {"kind": "union_final", "dof": 4, "alpha": 0.01, "x": 75.0}}],
 "rng": {"seed": 4711, "generator": "philox4x32-10"},
 "cost": {"price_set": "paper-M2", "objective": "b_incl"}
}
P.validate(p)
P.dump(p, ROOT / "examples/plans/i100_s24a.plan.json")
print(P.sha256(p), P.sha256(P.load(ROOT / "examples/plans/i100_s24a.plan.json")))
