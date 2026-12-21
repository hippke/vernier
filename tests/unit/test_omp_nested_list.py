# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression test: fg_incoh_direct_list must not split its classes by the REQUESTED thread count
inside children_stage's parallel loop (nesting off -> a one-thread team): with nthreads >= 2 only the first 1/n_thr of
the classes got a statistic. An N2 (fdmt_subcoh_zoom) tile must give the same per-stage counts with 1 and 4 threads."""
import json
import math
import sys
from pathlib import Path

import numpy as np

from vernier import bench_probes as bp
from vernier import lowlevel
from vernier import plan as planmod

ROOT = Path(__file__).resolve().parents[2]
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
import _subbox as subbox  # noqa: E402


def _synthetic(plan, g, seed=7):
    T_sft = float(plan["data"].get("T_sft", 1800.0))
    T_read = float(plan["data"]["T_read"])
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    ref = float(plan["box"]["ref_time_gps"])
    n_sft = max(1, int(math.ceil(T_read / T_sft)))
    t0 = math.floor(max(w0, min(w1 - n_sft * T_sft, ref - 0.5 * n_sft * T_sft)))
    lo, hi = g["read_lo_hz"] - 0.5, g["read_hi_hz"] + 0.5
    k0 = int(math.floor(lo * T_sft)) - 20
    nb = int(math.ceil((hi - lo) * T_sft)) + 40
    rng = np.random.default_rng(seed)
    arrays, timing = [], []
    for X, det in enumerate(plan["data"]["detectors"]):
        z = (rng.standard_normal((n_sft, nb), dtype=np.float32)
             + 1j * rng.standard_normal((n_sft, nb), dtype=np.float32)) * np.float32(math.sqrt(T_sft / 4.0))
        arrays.append({"detector": det, "T_sft": T_sft, "k0": k0, "t_start": t0 + T_sft * np.arange(n_sft),
                       "bins": z.astype(np.complex64), "sqrt_sn": None})
        timing.append(bp._timing(t0 - 1200.0, t0 + n_sft * T_sft + 1200.0, 3 + X))
    return {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": list(plan["data"]["detectors"])}


def test_n2_tile_counts_independent_of_thread_count(vernier_lib):
    ll = vernier_lib
    full = json.loads((ROOT / "tests/data/plans/b1e12.plan.json").read_text())
    kinds = [(st["combine"]["kind"], st["bank"].get("lattice", st["bank"]["kind"])) for st in full["stages"]]
    assert ("INCOH_DIRECT", "fftgrid") in kinds[1:]            # the list stage of the defect
    t = lowlevel.Plan(ll, planmod.canonical_bytes(full)).tile(0)
    plan = subbox.derive_tile_slice(full, t, t["f"][0] + 1.0, 0.5)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    data = lowlevel.Data(ll, _synthetic(plan, cp.tile(0)))
    res = {}
    for nt in (1, 4):
        c = lowlevel.execute_tile(ll, cp, data, 0, nthreads=nt, flags=1)["conformance"]
        res[nt] = ([int(x) for x in c["evaluated"]], [int(x) for x in c["survivors"]])
    assert res[1][1][0] > 0 and res[1][0][1] > 0               # stage 1 (the list stage) runs
    assert res[4] == res[1]
