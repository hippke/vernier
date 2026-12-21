# SPDX-License-Identifier: GPL-3.0-or-later
"""Data-aware thresholds (select.adapt_dof), min_valid_frac mask of power providers, the C chi2
quantile, the executor's active-dof count against the certificate law (python/vernier/gapseg.py) and the law's
bounds."""
import copy
import ctypes
import math
import sys
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from vernier import bench_probes as bp  # noqa: E402
from vernier import gap_law as gl  # noqa: E402
from vernier import gapseg as gs  # noqa: E402
from vernier import lowlevel  # noqa: E402
from vernier import plan as planmod  # noqa: E402
from vernier import run as vrun  # noqa: E402

T_SFT = 1800.0
T_SEG = 3600.0
NSEG = 8


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


@pytest.fixture(scope="module")
def clib(ll):
    lib = ctypes.CDLL(str(ll.path))
    lib.vn_x_chi2_isf.restype = ctypes.c_double
    lib.vn_x_chi2_isf.argtypes = [ctypes.c_double, ctypes.c_int32]
    lib.vn_x_chi2_sf.restype = ctypes.c_double
    lib.vn_x_chi2_sf.argtypes = [ctypes.c_double, ctypes.c_int32]
    return lib


def test_chi2_isf_matches_scipy(clib):
    for d in (1, 2, 3, 4, 16, 136, 1058, 5908, 8192, 100000):
        for q in (0.5, 0.0196, 4e-4, 1e-6, 1e-9, 1e-15):
            x = clib.vn_x_chi2_isf(q, d)
            assert x == pytest.approx(stats.chi2.isf(q, d), rel=1e-11)
            assert clib.vn_x_chi2_sf(x, d) <= q * (1 + 1e-10)     # conservative side
    assert math.isnan(clib.vn_x_chi2_isf(0.0, 4)) and math.isnan(clib.vn_x_chi2_isf(0.5, 0))


def _plan(adapt=True, frac=0.0, q_t=1e-3):
    """One-tile, one-stage power plan: 8 fft_seg segments of 1 h (bench_probes.probe_plan geometry)."""
    T_read = NSEG * T_SEG
    p = bp.probe_plan(0.05, 4, T_read, merge=False)
    p["spectra"][0].update(T_seg=T_SEG, segments={"select": "all", "count": NSEG})
    dof = 4 * NSEG
    st = p["stages"][0]
    st.update(T=T_SEG, L=T_read, N=NSEG)
    x = float(stats.chi2.isf(q_t, dof))
    st["select"] = {"kind": "union_final", "alpha": 0.01, "dof": dof, "x": x}
    if adapt:
        st["select"].update(adapt_dof=True, q_t=q_t)
    if frac:
        p["spectra"][0]["min_valid_frac"] = frac
    return p


def _data(ll, plan, drop, seed=3):
    """bench_probes-style synthetic data with SFTs removed: drop = {det: [sft indices]}; returns (lowlevel.Data, dict)."""
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    g = cp.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * T_SFT)) - 2
    nb = int(math.ceil((hi - lo) * T_SFT)) + 5
    T_read = float(plan["data"]["T_read"])
    n_sft = int(round(T_read / T_SFT)) + 2                         # one SFT of margin on each side
    t_all = bp.GPS0 - T_SFT + T_SFT * np.arange(n_sft)
    rng = np.random.default_rng(seed)
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        keep = np.array([i not in set(drop.get(det, [])) for i in range(n_sft)])
        n = int(keep.sum())
        z = (rng.standard_normal((n, nb)) + 1j * rng.standard_normal((n, nb))) * math.sqrt(T_SFT / 4.0)
        arrays.append({"detector": det, "T_sft": T_SFT, "k0": k0, "t_start": t_all[keep], "bins": z.astype(np.complex64),
                       "sqrt_sn": None})
        timing.append(bp._timing(bp.GPS0 - 3 * T_SFT, bp.GPS0 + T_read + 3 * T_SFT, seed + X))
    d = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known", "sqrt_sn_known": [1.0, 1.0],
         "detectors": ["H1", "L1"]}
    return cp, lowlevel.Data(ll, d), d


def _run(ll, cp, data):
    return lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)["conformance"]


# H1 loses SFTs 3-6 (segments 1-2 nearly empty, delay ~ +-495 s shifts them), L1 loses 9 (half of segment 4)
DROP = {"H1": [3, 4, 5, 6], "L1": [9]}


def test_plan_decoder_rules(ll):
    p = _plan()
    lowlevel.Plan(ll, planmod.canonical_bytes(p))                     # valid
    bad = copy.deepcopy(p)
    del bad["stages"][0]["select"]["q_t"]
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(bad))
    bad = copy.deepcopy(p)
    bad["spectra"][0]["kind"] = "fstat_seg"
    bad["spectra"][0]["emit"] = "complex"
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(bad))
    bad = copy.deepcopy(p)
    bad["prep"]["merge_detectors"] = True
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(bad))
    bad = copy.deepcopy(p)
    bad["spectra"][0]["min_valid_frac"] = 1.5
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(bad))


def test_full_coverage_keeps_plan_threshold(ll):
    """EXACT on gap-free data: d_act = dof, x stays the plan's."""
    p = _plan()
    cp, data, _ = _data(ll, p, {})
    c = _run(ll, cp, data)
    assert c["dof_used"][0] == 0
    assert c["x_used"][0] == np.float32(p["stages"][0]["select"]["x"])


@pytest.mark.parametrize("frac", [0.0, 0.3, 0.6])
def test_executor_dof_matches_law(ll, frac):
    """The executor's active dof equals the certificate's surely/maybe-active count (d_A <= d_act <= d_U, here equal)
    and x_used = fp32 round-up of Q^-1_{chi2, d_act}(q_t) (run.py conformance accepts it)."""
    p = _plan(frac=frac)
    cp, data, d = _data(ll, p, DROP)
    c = _run(ll, cp, data)
    lay = gs.layout_from_data(d)
    lay["exec_geom"] = gs.executor_geometry(p, d)
    f = gs.stage_factors(p, 0, lay)
    d_act = c["dof_used"][0]
    assert f["d_A"] == d_act == f["d_U"]                          # executor geometry: exact
    assert 0 < d_act < 4 * NSEG
    sel = p["stages"][0]["select"]
    xa = stats.chi2.isf(sel["q_t"], d_act)
    assert c["x_used"][0] >= xa and c["x_used"][0] == pytest.approx(xa, rel=1e-6)
    assert vrun._x_conforms(sel, c["x_used"][0], d_act)
    assert not vrun._x_conforms(sel, c["x_used"][0] * 0.999, d_act)
    assert f["x_cert"] >= c["x_used"][0] * (1 - 1e-6)


def test_mask_threshold_edges(ll):
    """min_valid_frac: a term with fewer than ceil(frac n_seg_samp) valid samples is dropped, one with more is kept."""
    p0 = _plan(frac=0.0)
    cp, data, d = _data(ll, p0, DROP)
    d0 = _run(ll, cp, data)["dof_used"][0]
    lay = gs.layout_from_data(d)
    lay["exec_geom"] = gs.executor_geometry(p0, d)
    # the L1 segment with one SFT (1800 s) dropped holds ~0.5 of its samples: frac 0.4 keeps it, 0.6 drops it
    for frac, fewer in ((0.4, False), (0.6, True)):
        p = _plan(frac=frac)
        cp, data, _ = _data(ll, p, DROP)
        da = _run(ll, cp, data)["dof_used"][0]
        f = gs.stage_factors(p, 0, lay)
        assert f["d_A"] == da == f["d_U"]
        assert (da < d0) == fewer


def test_exec_geometry_matches_mask_fractions(ll):
    """The executor geometry's per-term valid fractions decide the mask exactly at every frac (0.05 steps)."""
    p0 = _plan(frac=0.0)
    _, _, d = _data(ll, p0, DROP)
    lay = gs.layout_from_data(d)
    lay["exec_geom"] = gs.executor_geometry(p0, d)
    for i in range(1, 20):
        p = _plan(frac=0.05 * i)
        cp, data, _ = _data(ll, p, DROP)
        assert _run(ll, cp, data)["dof_used"][0] == gs.stage_factors(p, 0, lay)["d_A"]


def test_miss_bound_is_lower_bound_mc():
    """Monte-Carlo check of the certificate's miss argument: S = S_A + S_rest, x(d_act) <= x(d_U):
    P(S > x(d_act)) >= 1 - F_ncx2(x(d_U); d_A, lambda_A)."""
    rng = np.random.default_rng(7)
    q = 1e-3
    d_A, d_U, lam = 40, 46, 60.0
    for d_act in (40, 43, 46):
        x = stats.chi2.isf(q, d_act)
        extra = d_act - d_A
        S = stats.ncx2.rvs(d_A, lam, size=200000, random_state=rng)
        if extra:
            S = S + stats.ncx2.rvs(extra, 5.0, size=S.size, random_state=rng)
        p_emp = float((S > x).mean())
        p_bound = float(stats.ncx2.sf(stats.chi2.isf(q, d_U), d_A, lam))
        assert p_emp >= p_bound - 3e-3


def test_adapt_plan_and_depth_scale_on_toy():
    p = _plan(adapt=False)
    lay_t = gs.layout_with_delay(
        {"detectors": ["H1", "L1"], "T_sft": T_SFT,
         "t_start": {"H1": bp.GPS0 - T_SFT + T_SFT * np.array([0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]),
                     "L1": bp.GPS0 - T_SFT + T_SFT * np.arange(18)}},
        {X: (np.array([bp.GPS0 - 1e5, bp.GPS0 + 1e6]), np.array([0.0, 0.0])) for X in ("H1", "L1")})
    p2 = gs.adapt_plan(p, frac=0.3)
    assert p2["stages"][0]["select"]["adapt_dof"] and p2["spectra"][0]["min_valid_frac"] == 0.3
    q_t = p2["stages"][0]["select"]["q_t"]
    assert q_t == pytest.approx(stats.chi2.sf(p["stages"][0]["select"]["x"], 4 * NSEG), rel=1e-9)
    f = gs.stage_factors(p2, 0, lay_t)
    assert f["d_A"] == f["d_U"] < 4 * NSEG and f["x_cert"] < p["stages"][0]["select"]["x"]
    f0 = gs.stage_factors(p, 0, lay_t)
    assert f0["x_cert"] == p["stages"][0]["select"]["x"]


def test_depth_scale_exact_vs_gap_law(ll):
    """On the executor's geometry the data-aware law certifies at least the gap law's depth (thresholds at the active
    dof) and never more than the cap; without adapt the exact law reproduces the gap-law operating point."""
    p_u = _plan(adapt=False)
    p_u["stages"][0]["select"] = {"kind": "chi2_tail", "q": 1e-3, "dof": 4 * NSEG,
                                  "x": float(stats.chi2.isf(1e-3, 4 * NSEG))}
    p_u["stages"].append({"k": 1, "T": NSEG * T_SEG, "L": NSEG * T_SEG, "N": 1, "spectra": "s",
                          "combine": {"kind": "INCOH_DIRECT"}, "bank": {"kind": "fftgrid"},
                          "select": {"kind": "union_final", "alpha": 0.01, "dof": 4, "x": 40.0}})
    _, _, d = _data(ll, _plan(), DROP)
    lay = gs.layout_from_data(d)
    lay["exec_geom"] = gs.executor_geometry(_plan(), d)
    p_d = gs.adapt_plan(p_u, frac=0.0, stages=[0])
    r_d = gs.depth_scale(p_d, lay)
    r_u = gs.depth_scale(p_u, lay)
    assert r_d["factor_uncapped"] >= r_u["factor_uncapped"]
    assert r_d["factor"] <= gl.GAP_FACTOR_MAX
    assert r_d["stages"][0]["x_cert"] < p_u["stages"][0]["select"]["x"]
