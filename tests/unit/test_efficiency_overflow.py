# SPDX-License-Identifier: GPL-3.0-or-later
"""efficiency.analyse bootstrap on non-monotone / separable resamples."""
from __future__ import annotations

import math

import numpy as np
import pytest

from vernier import efficiency as E


def _repro():
    D = np.repeat([11.0, 15.0, 20.0, 26.0], 6)
    det = np.array([1] * 17 + [0, 0] + [1] * 5, bool)
    return D, det


@pytest.mark.slow  # divergent fits run Nelder-Mead to maxiter: 15-60 s
def test_analyse_survives_flat_resamples():
    """Reproducer: before the fix analyse() raised OverflowError in LogisticFit.Dq."""
    D, det = _repro()
    res = E.analyse(D, det, levels=(0.9,), nboot=100, seed=7)
    assert math.isfinite(res["D90"])
    assert res["D90_nboot_inf"] >= 1  # the resamples that used to overflow
    lo, hi = res["D90_ci68"]
    assert lo <= res["D90"] <= hi or not math.isfinite(hi)


def test_flat_fit_gives_infinite_depth():
    """A resample with misses only at an intermediate depth: the fit goes flat (x50, s -> inf) with efficiency
    ~0.96 at every depth, so D90 = +inf (never falls to 90 %) and D99 is finite-or-zero, not an exception."""
    D = np.array([11.0] + [15.0] * 6 + [20.0] * 7 + [26.0] * 10)
    det = np.array([1] + [1] * 6 + [1] * 6 + [0] + [1] * 10, bool)
    f = E.fit(D, det)
    assert f.Dq(0.9) == float("inf")


def test_summ_keeps_inf_in_quantiles_not_in_sd():
    vals = [1.0, 2.0, 3.0, float("nan")] + [float("inf")] * 2
    sd, (q16, q84) = E._summ(vals)
    assert sd == np.std([1.0, 2.0, 3.0])
    assert q16 == 1.0 and q84 == float("inf")
    # all finite: unchanged numerics (linear quantiles)
    v = list(np.linspace(0.0, 1.0, 11))
    assert E._summ(v) == (float(np.std(v)), [float(np.quantile(v, 0.16)), float(np.quantile(v, 0.84))])


def test_well_behaved_grid_unchanged():
    """A monotone grid never produced an inf: results equal the plain fit, no inf resamples."""
    rng = np.random.default_rng(3)
    D = np.repeat([8.0, 12.0, 16.0, 20.0, 24.0], 20)
    p = 1.0 / (1.0 + np.exp((np.log(D) - np.log(16.0)) / 0.12))
    det = rng.random(D.size) < p
    res = E.analyse(D, det, levels=(0.9,), nboot=20, seed=1)
    assert res["D90_nboot_inf"] == 0
    assert abs(res["D90"] - E.fit(D, det).Dq(0.9)) == 0.0
