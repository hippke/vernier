# SPDX-License-Identifier: GPL-3.0-or-later
"""Weighted adapt_dof (per-tile weighted-chi2 quantile over the active terms' weight levels), term weights
on antenna 'f', the weighted survivor view (q14_view), the weighted-plan guard lifted only with meta.weightfix +
weighted adapt_dof, and the dominance-transfer factor of weighted_gapcert."""
import copy
import ctypes
import math

import numpy as np
import pytest
from scipy import stats

from test_antenna_keep import DROP, NSEG, _data, _exec, _plan, _same, ll  # noqa: F401
from vernier import antenna_keep as ak  # noqa: E402
from vernier import gapseg  # noqa: E402
from vernier import lowlevel  # noqa: E402
from vernier import plan as planmod  # noqa: E402
from vernier import twins_survivor as tsv  # noqa: E402
from vernier import weighted_chi2 as wc  # noqa: E402
from vernier import weighted_gapcert as wg  # noqa: E402

CASES = [
    ([1.0], [64], 7.5e-6),
    ([1.0, 0.4], [180, 128], 1e-3),
    ([1.0, 0.6652555465698242, 0.34965506196022034, 0.13259202241897583], [20, 18, 24, 16], 2.5e-3),
    ([1.0, 0.7, 0.5], [40, 8, 4], 1e-9),
]


def _clib():
    return wg._clib()


@pytest.mark.parametrize("ws,ds,q", CASES)
def test_c_weighted_quantile_is_certified(ws, ds, q):
    """vn_x_wchi2_isf: the arb tail at the returned x (and at its float32 round-up, the executor's x) is <= q, and x is
    within 1e-7 of the double-precision quantile of weighted_chi2's fast form."""
    L = _clib()
    W = (ctypes.c_double * len(ws))(*ws)
    D = (ctypes.c_int64 * len(ds))(*ds)
    x = L.vn_x_wchi2_isf(q, W, D, len(ws))
    assert math.isfinite(x)
    assert wc.null_sf_upper(x, ws, ds) <= q
    assert wc.null_sf_upper(wg._f32_up(x), ws, ds) <= q
    assert x == pytest.approx(wc.threshold_fast(q, ws, ds, verify=False), rel=1e-6)
    if len(ws) == 1:
        assert x == pytest.approx(stats.chi2.isf(q, ds[0]), rel=1e-8)


def test_fast_form_matches_arb():
    for ws, ds in (([1.0, 0.4], [180, 128]), ([1.0, 0.7, 0.5], [40, 8, 4])):
        for lam in ([0.0] * len(ws), [30.0] + [5.0] * (len(ws) - 1)):
            lo, hi = wc.cdf_lohi_fast(100.0, ws, ds, lam)
            a_lo, a_hi = wc.cdf_bounds(100.0, ws, ds, lam)
            assert lo <= a_hi and a_lo <= hi and hi - lo < 1e-5
    lo, hi = wc.sf_lohi_fast(150.0, [1.0, 0.4], [180, 128])
    assert lo <= wc.null_sf_upper(150.0, [1.0, 0.4], [180, 128]) <= hi * (1 + 1e-9)


def _wplan(adapt=True):
    p = _plan(adapt=False)
    ak.mark_weights(p, layout=None, levels=4)
    return gapseg.adapt_plan(p) if adapt else p


@pytest.mark.parametrize("drop", [{}, DROP])
def test_weighted_adapt_dof_threshold(ll, drop):  # noqa: F811
    """Weighted adapt_dof: gap-free tiles keep the plan threshold; on gapped tiles x_used = fp32 round-up of the C
    weighted quantile at q_t over the active levels (<= the plan x), d_act = 2 x active terms, arb tail <= q_t."""
    p = _wplan()
    sel = p["stages"][0]["select"]
    assert sel["adapt_dof"] and sel["q_t"] == pytest.approx(1e-3 * (1 + ak.W_TAIL_SLACK), rel=1e-12)
    c = _exec(ll, p, drop)["conformance"]
    base = _exec(ll, _plan(), drop)["conformance"]
    assert c["dof_used"][0] == base["dof_used"][0]                 # same active terms as the unweighted adapt_dof
    if not drop:
        assert c["x_used"][0] == pytest.approx(sel["x"], rel=1e-7)
        return
    d_act = c["dof_used"][0]
    assert 0 < d_act < sel["dof"]
    x = c["x_used"][0]
    assert x < sel["x"]
    # rebuild the active levels from the executor geometry and compare
    cp, dd, data = _data(ll, p, drop)
    geom = gapseg.executor_geometry(p, data, tile=0)
    lv = wg.stage_levels(p, 0, geom, forms=False)
    assert sum(lv["ds"]) == d_act
    xe = wg.tile_threshold(p, 0, (lv["ws"], lv["ds"]), _clib())
    assert x == pytest.approx(xe, rel=1e-7)
    assert wc.null_sf_upper(xe, lv["ws"], lv["ds"]) <= sel["q_t"]


def test_weighted_plan_without_adapt_still_runs(ll):  # noqa: F811
    p = _wplan(adapt=False)
    a = _exec(ll, p, DROP)["conformance"]
    assert a["x_used"][0] == pytest.approx(p["stages"][0]["select"]["x"], rel=1e-7)


def test_guard_lifted_only_with_weightfix_meta_and_adapt():
    p = _wplan(adapt=True)
    assert not [r for r in planmod.uncertifiable_reasons(p) if "term_weight" in r]
    q = copy.deepcopy(p)
    q["meta"].pop("weightfix")
    assert any("meta.weightfix" in r for r in planmod.uncertifiable_reasons(q))
    r = _wplan(adapt=False)
    assert any("adapt_dof" in x for x in planmod.uncertifiable_reasons(r))
    from vernier import cert as certmod
    with pytest.raises(NotImplementedError):                       # no twin certificate for weighted plans
        certmod.certify(p)


def test_base_plan_roundtrip():
    p0 = _plan(adapt=False)
    p = copy.deepcopy(p0)
    ak.mark_weights(p, layout=None, levels=4)
    b = wg.base_plan(p)
    assert not b["spectra"][0].get("term_weight")
    assert b["stages"][0]["select"]["x"] == p0["stages"][0]["select"]["x"]
    assert "q_t" not in b["stages"][0]["select"]


def test_q14_view():
    p = _plan(adapt=True)
    assert tsv.q14_view(p) is p                                    # unweighted plans unchanged (bit-identical paths)
    w = _wplan(adapt=True)
    v = tsv.q14_view(w)
    st = v["stages"][0]
    assert tsv._nonchi2(st) and st["_q14_only"] == pytest.approx(w["stages"][0]["select"]["q_t"])
    assert "_q14_only" not in w["stages"][0]                        # the plan itself is not modified


@pytest.mark.slow
def test_dominance_identity_and_monotone():
    """A lower threshold on the same statistic dominates (f = 1); weights matched to the level shares give a larger
    certified f than mismatched ones.  (Gaps below the REL_ENV envelope cannot be certified: unchanged stages are
    compared by their thresholds, not by DT.)"""
    assert wg.dt_holds(99.0, [1.0], [80], [1.0 - 1e-12], 100.0, 80, 1.0)[0]
    assert not wg.dt_holds(101.0, [1.0], [80], [1.0 - 1e-12], 100.0, 80, 1.0)[0]
    x_b = float(stats.chi2.isf(1e-3, 80))
    ws, ds = [1.0, 0.4], [40, 40]
    x_w = wc.threshold_fast(1e-3 * (1 + 1e-4), ws, ds, verify=False)
    f_full = wg.stage_factor(x_w, ws, ds, [0.8, 0.2], x_b, 80)      # weights matched to the shares: f near 1
    f_bad = wg.stage_factor(x_w, ws, ds, [0.2, 0.8], x_b, 80)       # mismatched shares: lower
    assert 0.5 < f_bad < f_full <= 1.0


@pytest.mark.slow
@pytest.mark.parametrize("drop", [{}, DROP])
def test_dominance_on_tile(ll, drop):  # noqa: F811
    p = _wplan(adapt=False)
    cp, dd, data = _data(ll, p, drop)
    lay = {"exec_geom": gapseg.executor_geometry(gapseg.adapt_plan(p), data, tile=0)}
    r = wg.dominance(p, lay, n_eps=2, n_th=8)
    assert 0.5 < r["factor"] <= 1.0
    s0 = r["stages"][0]
    assert s0["weighted"] and 0.5 < s0["sigma_sum"] <= 1.0 and s0["x_w"] <= p["stages"][0]["select"]["x"]


def test_weights_on_top_of_keep_mask(ll):  # noqa: F811
    """Keep mask + population weights: levels quantised over the kept terms, level dof = 2 x kept terms, the base plan
    of the certificate is the keep plan itself, and the executor's weighted adapt_dof counts kept active terms only."""
    p = _plan(adapt=False)
    ak.mark_plan(p, 0.5, None)
    kept = sum(p["spectra"][0]["keep_mask"])
    keep_plan = copy.deepcopy(p)
    recs = ak.mark_weights(p, layout=None, levels=4)
    (k, ws, ds, x, qup), = recs
    assert sum(ds) == 2 * kept == p["stages"][0]["select"]["dof"]
    assert len(ws) == 4 and ws[0] == 1.0
    b = wg.base_plan(p)
    assert b["spectra"][0]["keep_mask"] == keep_plan["spectra"][0]["keep_mask"]
    assert b["stages"][0]["select"]["x"] == keep_plan["stages"][0]["select"]["x"]
    a = gapseg.adapt_plan(p)
    c = _exec(ll, a, DROP)["conformance"]
    base = _exec(ll, gapseg.adapt_plan(keep_plan), DROP)["conformance"]
    assert c["dof_used"][0] == base["dof_used"][0] <= 2 * kept
