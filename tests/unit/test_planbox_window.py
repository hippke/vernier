# SPDX-License-Identifier: GPL-3.0-or-later
"""Band series shorter than the plan's segments. The plan partitions its window, the spectra providers
partition the band series, whose grid is the data's SSB span [t0 + delay(t0), t1 + delay(t1)]. When the data cover
exactly the plan window in detector time, that span is shorter by delay(t0) - delay(t1) (|delay| <= ~500 s), and a
provider whose n_seg T_seg fills the window found one segment too few (spectra.c resolve_segments: VN_EINVAL; seen on the
kernel-benchmark box, plans v18ss and v18_100 with the first and last SFT dropped). The executor now extends the base band
series to the selected window blocks with zero-weight samples. Here: data 950 s shorter than the 64 central
segments of a b1e12 slice (the same mechanism, independent of the toy timing tables), noise-free + a loud
injection: the run must succeed and recover the injection at the final stage."""
import json
import math

import numpy as np
import pytest

from vernier.bench_probes import _timing
from vernier.lowlevel import Data, execute_tile

from test_zoom_fix import _slice_b1e12


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


def _short_data(ll, plan, d, n_sft):
    T_sft = d["data"]["T_sft"]
    ref_t = d["box"]["ref_time_gps"]
    g0 = plan.tile(0, None)
    t0 = ref_t - 0.5 * n_sft * T_sft
    t_start = t0 + np.arange(n_sft, dtype=np.float64) * T_sft
    k0 = int(math.floor((g0["read_lo_hz"] - 0.2) * T_sft)) - 200
    k1 = int(math.ceil((g0["read_hi_hz"] + 0.2) * T_sft)) + 200
    arrays, timings = [], []
    for i, det in enumerate(d["data"]["detectors"]):
        arrays.append({"detector": det, "T_sft": T_sft, "k0": k0, "t_start": t_start,
                       "bins": np.zeros((n_sft, k1 - k0), dtype=np.complex64)})
        timings.append(_timing(t0 - 1200.0, t0 + n_sft * T_sft + 1200.0, seed=100 + i))
    return Data(ll, {"source": "arrays", "arrays": arrays, "timing": timings, "noise": "known",
                     "sqrt_sn_known": [1.0] * len(arrays)})


def test_band_series_shorter_than_segments_runs_and_detects(ll):
    plan, d = _slice_b1e12(ll, df_hz=0.5)
    T_read, T_sft = d["data"]["T_read"], d["data"]["T_sft"]
    need = max(sp["segments"]["count"] * sp["T_seg"] for sp in d["spectra"] if sp["kind"] != "zoom")
    n_sft = int(math.floor(need / T_sft))                # data span < n_seg T_seg (one segment short before)
    assert n_sft * T_sft < need - 600.0
    data = _short_data(ll, plan, d, n_sft)
    g = plan.tile(0, data)
    inj = [{"f": g["f_c"] + 0.00123, "fd": g["fd_c"], "fdd": g["fdd_c"], "h0": 0.13, "cosi": 0.5, "psi": 0.3,
            "phi0": 0.7}]
    r = execute_tile(ll, plan, data, 0, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1, inject=inj)
    c = r["candidates"]
    K = len(d["stages"])
    fin = (c["flags"] & 1) == 0
    assert fin.any()
    j = int(np.flatnonzero(fin)[np.argmax(c["stat"][fin])])
    assert c["stat"][j] >= d["stages"][K - 1]["select"]["x"]
    assert abs(c["f"][j] - inj[0]["f"]) < 4.0 / d["stages"][K - 1]["T"]


def test_full_data_unchanged_path(ll):
    """Data covering the segments (the usual case) keep the unextended band series: same result as before (the
    extension only triggers when a provider would resolve too few segments)."""
    plan, d = _slice_b1e12(ll, df_hz=0.5)
    need = max(sp["segments"]["count"] * sp["T_seg"] for sp in d["spectra"] if sp["kind"] != "zoom")
    n_sft = int(math.ceil(need / d["data"]["T_sft"])) + 2
    data = _short_data(ll, plan, d, n_sft)
    r = execute_tile(ll, plan, data, 0, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1)
    assert r["conformance"]["evaluated"][0] > 0
