# SPDX-License-Identifier: GPL-3.0-or-later
"""Unbiased running-median floor (prep.median_bias = "unbiased"; the default for running-median plans).

Legacy ("lal") floors lift the Gaussian-noise statistic by kappa = 1.011-1.026 (self-inclusion, Jensen, per-SFT weight
correlation); the unbiased estimator uses the leave-self-out lower median scaled by 1/E[1/X_(k:n)] and a residual
weight-correlation factor."""
import ctypes as C
import math

import numpy as np
import pytest

import _prep_lib as L

import vernier
from vernier import plan as planmod


@pytest.fixture(scope="module")
def lib():
    lib = L.load()
    lib.vn__os_inv_mean.argtypes = [C.c_int32, C.c_int32]
    lib.vn__os_inv_mean.restype = C.c_double
    lib.vn__rm_unbiased_bias.argtypes = [C.c_int32, C.c_int64, C.POINTER(C.c_double)]
    lib.vn__rm_unbiased_bias.restype = C.c_double
    lib.vn__running_median_loo.argtypes = [C.POINTER(C.c_double), C.c_int64, C.c_int32, C.POINTER(C.c_double),
                                           C.POINTER(C.c_double)]
    lib.vn__running_median_loo.restype = None
    return lib


def _dp(a):
    return a.ctypes.data_as(C.POINTER(C.c_double))


def _os_inv_mean_ref(k, n):
    from scipy import integrate, special
    lc = special.gammaln(n + 1) - special.gammaln(k) - special.gammaln(n - k + 1)
    f = lambda x: math.exp(lc + (k - 1) * math.log(-math.expm1(-x)) - x * (n - k + 1)) / x
    return integrate.quad(f, 0, 60, limit=400, points=[0.3, 0.7, 1.5], epsabs=0, epsrel=1e-12)[0]


@pytest.mark.parametrize("k,n", [(2, 4), (50, 100), (5, 10), (250, 500)])
def test_os_inv_mean(lib, k, n):
    assert abs(lib.vn__os_inv_mean(k, n) / _os_inv_mean_ref(k, n) - 1) < 1e-8


def test_loo_median_brute_force(lib):
    rng = np.random.default_rng(1)
    for n, w in ((40, 101), (300, 101), (64, 11), (7, 5), (200, 21)):
        x = rng.exponential(size=n)
        x[5] = x[6]                           # a tie
        out = np.zeros(n)
        work = np.zeros(max(w, n))
        lib.vn__running_median_loo(_dp(x), n, w, _dp(out), _dp(work))
        ww = min(w, n)
        for k in range(n):
            lo = min(max(k - ww // 2, 0), n - ww)
            others = np.delete(x[lo:lo + ww], k - lo)
            ref = np.sort(others)[(ww - 2) // 2]
            assert out[k] == ref, (n, w, k)


def test_unbiased_divisor_and_kres(lib):
    kr = C.c_double()
    div = lib.vn__rm_unbiased_bias(101, 101, C.byref(kr))
    c = _os_inv_mean_ref(50, 100)
    # lag model (offline Monte Carlo, 1.6e7 samples): k_res(101) = 0.00601 +- 0.00003; C MC uses 4.2e6
    assert abs(kr.value - 0.00601) < 3e-4
    assert abs(div * c * (1 + kr.value) - 1) < 1e-12
    for n, ref in ((1001, 0.00098), (301, 0.00294), (11, 0.01093)):
        lib.vn__rm_unbiased_bias(101, n, C.byref(kr))
        assert abs(kr.value - ref) < max(2e-4, 0.05 * ref), (n, kr.value)
    assert math.isnan(lib.vn__rm_unbiased_bias(3, 101, None))


def test_unbiased_mean_floor_monte_carlo(lib):
    """E[P_k / S^_k] = 1 for iid Exp(1) powers (interior bins)."""
    rng = np.random.default_rng(2)
    kr = C.c_double()
    div = lib.vn__rm_unbiased_bias(101, 1, C.byref(kr))
    c = div * (1 + kr.value)                  # divisor without the weight factor: 1 / E[1/X_(50:100)]
    acc, cnt = 0.0, 0
    for _ in range(40):
        x = rng.exponential(size=20000)
        out = np.zeros_like(x)
        work = np.zeros(101)
        lib.vn__running_median_loo(_dp(x), x.size, 101, _dp(out), _dp(work))
        r = x[50:-50] / (out[50:-50] / c)
        acc += r.sum()
        cnt += r.size
    assert abs(acc / cnt - 1) < 0.004       # MC sd ~ 0.0012


def _design(data, band, median_bias=None):
    w0, w1 = data.window_gps
    T = float(w1 - w0) - 3600.0
    prep = {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
            "merge_detectors": True, "tile": {"df_hz": float(band[1] - band[0]), "halo_hz": "auto"}}
    if median_bias is not None:
        prep["median_bias"] = median_bias
    p = {"schema": "vernier-plan/1", "meta": {"name": "test_median_bias"},
         "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": 0.5 * (w0 + w1), "f": list(map(float, band)),
                 "fd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
                 "pad": "R2"},
         "data": {"detectors": list(data.detectors), "window_gps": [w0, w1], "T_read": float(w1 - w0),
                  "T_sft": float(data.T_sft), "layout_sha256": data.layout_sha256, "noise": data.noise,
                  "line_mask_sha256": data.layout["line_mask_sha256"]},
         "prep": prep,
         "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": T,
                      "segments": {"select": "central", "count": 1}, "P": 1, "cols": {"fd": 1, "fdd": 1}}],
         "stages": [{"k": 0, "T": T, "L": T, "N": 1, "spectra": "s0",
                     "combine": {"kind": "MAXPLUS_TRACK", "variant": "vanherk"}, "wander": {"delta": [0, 0], "J": 0},
                     "bank": {"kind": "fftgrid", "shift": "none", "rng_stream": 0},
                     "select": {"kind": "union_final", "x": 0.0, "alpha": 0.01}}],
         "rng": {"seed": 2026, "generator": "philox4x32-10"}}
    planmod.validate(p)
    return vernier.Design.from_plan(p)


def test_plan_key_default_unbiased_and_legacy_run():
    """A running-median plan without the key runs the unbiased floor; "lal" is the legacy estimator."""
    band = (200.0, 200.1)
    data = vernier.Data.synthetic(band, duration_days=0.5, seed=3, noise="running_median", timing="analytic")
    a = np.asarray(_design(data, band).run(data, threads=1).candidates.stat)
    b = np.asarray(_design(data, band, "lal").run(data, threads=1).candidates.stat)
    u = np.asarray(_design(data, band, "unbiased").run(data, threads=1).candidates.stat)
    assert np.array_equal(a, u)               # absent key == "unbiased" (default for running-median plans)
    assert a.size == b.size and not np.array_equal(a, b)
    # unbiased floors are not larger on average than the legacy ones' statistic lift (kappa_lal > kappa_unbiased)
    assert u.mean() < b.mean()
