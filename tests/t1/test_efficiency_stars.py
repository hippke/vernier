# SPDX-License-Identifier: GPL-3.0-or-later
"""Tests for vernier.efficiency on synthetic data with known truth (fits, thresholds, bootstrap coverage)."""
import math

import numpy as np
import pytest
from scipy import stats

from vernier import efficiency as eff


def _logistic_sample(n, x50, s, seed):
    rng = np.random.default_rng(seed)
    D = rng.choice([10, 13, 16, 19, 22, 26, 31, 36], n).astype(float)
    p = 1 / (1 + np.exp((np.log(D) - x50) / s))
    return D, rng.random(n) < p


def test_logistic_recovers_truth():
    x50, s = math.log(25.0), 0.12
    D, det = _logistic_sample(20000, x50, s, 1)
    f = eff.fit(D, det)
    true90 = math.exp(x50 - s * math.log(9))
    assert abs(f.Dq(0.9) - true90) < 0.15
    assert abs(f.x50 - x50) < 0.01 and abs(f.s - s) < 0.01
    assert f.Dq(0.95) < f.Dq(0.9) < math.exp(f.x50)


def test_mixture_recovers_truth():
    rng = np.random.default_rng(2)
    la, b = math.log(900.0), 3.0
    D = rng.choice(np.arange(6.0, 40.0, 2.0), 2500)
    c = rng.uniform(0, 1, D.size)
    g = ((1 + c ** 2) ** 2 / 4 + c ** 2) / 0.8
    det = rng.random(D.size) < stats.norm.cdf(math.exp(la) * g / D ** 2 - b)
    f = eff.fit(D, det, "mixture")
    assert abs(f.la - la) < 0.12 and abs(f.b - b) < 0.35
    # D90 of the model by brute force on the grid
    grid = np.linspace(5, 40, 701)
    truth = eff.MixtureFit._p((la, b), grid)
    D90 = grid[np.argmin(np.abs(truth - 0.9))]
    assert abs(f.Dq(0.9) - D90) < 0.6


def test_bootstrap_sd_matches_spread_of_repeats():
    """The bootstrap sd of D90 agrees with the spread over independent experiments (within 40 %)."""
    x50, s = math.log(25.0), 0.12
    reps = [eff.fit(*_logistic_sample(400, x50, s, 100 + i)).Dq(0.9) for i in range(15)]
    D, det = _logistic_sample(400, x50, s, 7)
    res = eff.analyse(D, det, nboot=25, seed=3)
    assert 0.5 < res["D90_sd"] / np.std(reps) < 1.5
    assert res["D90_ci68"][0] < res["D90"] < res["D90_ci68"][1]


def test_fit_refuses_degenerate():
    with pytest.raises(ValueError):
        eff.fit([10, 20], [True, True])


def test_thresholds():
    x = np.arange(1, 1001, dtype=float)
    assert eff.empirical_threshold(x, 0.01) == 991.0          # 'higher' quantile: false alarm <= alpha in sample
    assert np.mean(x >= eff.empirical_threshold(x, 0.01)) <= 0.01
    p = eff.per_region_fa(0.01, 10)
    assert abs(1 - (1 - p) ** 10 - 0.01) < 1e-15
    reg = np.full(1000, -np.inf)
    reg[:5] = [5, 4, 3, 2, 1]
    assert eff.region_threshold(reg, 0.002) == 3.0             # k = 2 -> third largest
    assert eff.region_threshold(np.array([5, 4, 3, 2, 1.0]), 0.002, n_regions=1000) == 3.0
    assert eff.region_threshold(reg, 0.01) == -np.inf
    rng = np.random.default_rng(4)
    loc, sc = 100.0, 5.0
    g = eff.gumbel_threshold(rng.gumbel(loc, sc, 5000), 1e-3, nboot=20)
    assert abs(g["thr"] - stats.gumbel_r.isf(1e-3, loc, sc)) < 3 * g["sd"] + 0.5
    thr, info = eff.tail_threshold([np.sort(rng.exponential(1.0, 1000))[::-1] for _ in range(20)], target=0.01)
    assert abs(thr - math.log(1000 / 0.01)) < 0.3 and abs(info["slope"] + 1) < 0.1
    assert abs(eff.chi2_threshold(4, 1e-6) - stats.chi2.isf(1e-6, 4)) == 0


def test_tables_and_compare():
    t = eff.efficiency_table([10, 10, 20, 20, 20], [1, 0, 1, 1, 0])
    assert t == [(10.0, 1, 2, 0.5), (20.0, 2, 3, 2 / 3)]
    lo, hi = eff.wilson_interval(5, 10)
    assert lo < 0.5 < hi
    assert eff.compare(14.0, 0.3, 14.4, 0.4, 1.0) == (True, pytest.approx(-0.8))
    assert eff.compare(13.0, 0.3, 14.4, 0.4, 1.0)[0] is False
