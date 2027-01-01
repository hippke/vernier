# SPDX-License-Identifier: GPL-3.0-or-later
"""subbin_avg/1: shift-averaged nearest-bin law (python/vernier/subbin_law.py; Lean PruneTree.SubbinShift)."""
import copy
import json
import math
from importlib import resources

import numpy as np
import pytest

from vernier import plan_law as PL
from vernier import subbin_law as SL


@pytest.mark.parametrize("P,y,z,M", [(2, 0.3, 0.0, 124), (4, 0.1, 0.05, 144), (4, 0.0, 0.0, 6), (8, 2.0, 1.0, 40)])
def test_mixture_is_a_distribution_with_worst_case_tail(P, y, z, M):
    mx = SL.mixture(P, y, z, M)
    sig = [s for s, _ in mx]
    ps = [p for _, p in mx]
    assert all(p >= 0.0 for p in ps)
    assert sum(ps) == pytest.approx(1.0, abs=1e-12) and sum(ps) >= 1.0 - 1e-15
    assert sig == sorted(sig)
    assert sig[-1] == PL.sigma_e(P, y, z)                    # last level = the C-4 worst case
    a, b, c = SL.zparams(P, y, z)
    assert math.sqrt((a / 2 + b) ** 2 + c ** 2) == pytest.approx(PL.sigma_e(P, y, z), rel=1e-12)


@pytest.mark.parametrize("P,y,z,M", [(2, 0.3, 0.0, 124), (4, 0.1, 0.05, 24), (2, 0.0, 0.0, 8)])
def test_mixture_tails_dominate_monte_carlo(P, y, z, M):
    """P(Q > sigma_j^2) <= tau_j = sum_{i > j} p_i (Monte Carlo, 2e5 draws of M i.i.d. U[-1/2, 1/2) residuals)."""
    mx = SL.mixture(P, y, z, M)
    a, b, c = SL.zparams(P, y, z)
    rng = np.random.default_rng(7)
    n = 200000
    Q = np.zeros(n)
    for _ in range(M):
        e = np.abs(rng.uniform(-0.5, 0.5, n))
        Q += (a * e + b) ** 2 + c * c
    Q /= M
    tail = 1.0
    for s, p in mx[:-1]:
        tail -= p
        emp = float(np.mean(Q > s * s))
        se = math.sqrt(max(emp * (1 - emp), 1.0 / n) / n)
        assert emp <= tail + 5 * se + 1e-12, (s, emp, tail)


def test_tau_rigorous_bounds_float_chernoff():
    a, b, c = SL.zparams(2, 0.3, 0.0)
    zg = SL._zgrid(a, b, c, SL.K_RIEMANN)
    q = a * a / 12 + c * c + 0.01
    th, lt = SL._theta_opt(q, 100, zg)
    assert th > 0
    tr = SL.tau_rigorous(q, 100, a, b, c, th)
    assert tr >= math.exp(SL._log_tau_float(q, 100, zg, th)) * (1 - 1e-9)
    assert SL.tau_rigorous(q, 100, a, b, c, 0.0) == 1.0


def test_stage_law_uses_mixture_only_with_shift(monkeypatch):
    with resources.files("vernier").joinpath("data/frontier.jsonl").open() as fh:
        row = next((json.loads(l) for l in fh if json.loads(l)["id"] == "n4-cert-102"), None)
    if row is None:
        pytest.skip("atlas row n4-cert-102 not shipped")
    plan = copy.deepcopy(row["plan"])
    st0 = PL.plan_ladder_stages(plan)
    assert all("sigma_mix" not in s for s in st0)
    for sp in plan["spectra"]:
        if sp.get("emit") == "power":
            sp["subbin_shift"] = "per_segment"
    st1 = PL.plan_ladder_stages(plan)
    assert "sigma_mix" in st1[0] and all("sigma_mix" not in s for s in st1[1:])
    assert st1[0]["sigma"] == st0[0]["sigma"]
    D0, _ = PL.certify_ladder(st0)
    D1, _ = PL.certify_ladder(st1)
    assert D1 >= D0          # (the stored rect plan is unfitted; C-4 may give 0 on it)
    monkeypatch.setenv("VERNIER_SUBBIN_LAW", "off")
    assert all("sigma_mix" not in s for s in PL.plan_ladder_stages(plan))


def test_mixture_of_one_level_is_the_old_law():
    st = [{"dof": 400, "L": 2.7e7, "x": 600.0, "mu": 0.25, "sigma": 0.4}]
    st_m = [dict(st[0], sigma_mix=[(0.4, 1.0)])]
    assert PL.ladder_pdet(st, 80.0) == PL.ladder_pdet(st_m, 80.0)


def test_mixture_raises_depth_on_a_coarse_stage():
    st = [{"dof": 496, "N": 124, "L": 2.7156e7, "x": 615.0, "mu": 0.257, "sigma": PL.sigma_e(2, 2.1, 0.3)}]
    st_m = [dict(st[0], sigma_mix=SL.mixture(2, 2.1, 0.3, 124))]
    D0, _ = PL.certify_ladder(st)
    D1, _ = PL.certify_ladder(st_m)
    assert D1 > 1.05 * D0


@pytest.mark.parametrize("alloc", ["equal", "one", "half"])
def test_tmix_tails_dominate_monte_carlo(alloc):
    """subbin_avg/2: P(Y > y_j(t)) <= tau_j(t) for Y = (1/M) sum (a^2 eps^2 + 2 a alpha_s eps), sum alpha^2 = M mu t."""
    P, y, z, M, mu = 2, 0.5, 0.0, 40, 0.25
    t = np.array([0.0, 0.3, 0.9])
    items = SL.tmix(P, y, z, M, mu, t)
    a, b, c = SL.zparams(P, y, z)
    rng = np.random.default_rng(3)
    n = 100000
    for it_t in range(t.size):
        S = M * mu * t[it_t]
        if alloc == "equal":
            al = np.full(M, math.sqrt(S / M))
        elif alloc == "one":
            al = np.zeros(M); al[0] = math.sqrt(S)
        else:
            al = np.zeros(M); al[: M // 2] = math.sqrt(2 * S / M)
        e = rng.uniform(-0.5, 0.5, (n, M))
        Y = np.mean(a * a * e * e + 2 * a * al[None, :] * e, axis=1)
        tail = 1.0
        for t_eff, sig, p in items[:-1]:
            tail -= p[it_t]
            yj = (t_eff[it_t] - t[it_t]) * mu
            emp = float(np.mean(Y > yj))
            assert emp <= tail + 5 * math.sqrt(max(emp, 1.0 / n) / n) + 1e-12


@pytest.mark.parametrize("alloc", ["equal", "one", "half", "skewed"])
@pytest.mark.parametrize("M,P,mu", [(12, 2, 0.35), (46, 4, 0.329), (24, 4, 0.257)])
def test_tmix_ly_dominates_monte_carlo_and_tightens_cosh(alloc, M, P, mu):
    """Lee-Yang / GHS cross-term bound (PruneTree.SubbinCrossLY): sound against MC for all alpha allocations
    and strictly tighter than the cosh(x) <= exp(x^2/2), eps^2 <= 1/4 bound."""
    t = np.array([0.0, 0.25, 0.8, 1.0])
    items_ly = SL.tmix(P, 0.5, 0.1, M, mu, t, ly=True)
    items_old = SL.tmix(P, 0.5, 0.1, M, mu, t, ly=False)
    a, b, c = SL.zparams(P, 0.5, 0.1)
    # Tail bounds of LY must be <= tail bounds of old cosh bound at every level and every t
    tail_ly, tail_old = np.ones_like(t), np.ones_like(t)
    # Compare directly at identical y_j levels
    mut = mu * t
    mean = a * a / 12.0
    sd = np.sqrt((a ** 4 / 180.0 + a * a * mut / 3.0) / M)
    for zj in (1.0, 2.5, 4.5):
        yj = mean + zj * sd
        th_old, _ = SL._cross_theta(yj, M, a, mut)
        for i in range(t.size):
            if th_old[i] > 0:
                t_old = SL._cross_tau_rigorous(float(yj[i]), M, a, float(mut[i]), float(th_old[i]))
                t_ly = SL._cross_tau_rigorous_ly(float(yj[i]), M, a, float(mut[i]), float(th_old[i]))
                assert t_ly <= t_old + 1e-12
    # Monte Carlo check
    rng = np.random.default_rng(17)
    n = 100000
    for it_t in range(t.size):
        S = M * mu * t[it_t]
        if alloc == "equal":
            al = np.full(M, math.sqrt(S / M))
        elif alloc == "one":
            al = np.zeros(M); al[0] = math.sqrt(S)
        elif alloc == "half":
            al = np.zeros(M); al[: M // 2] = math.sqrt(2 * S / M)
        else:
            w = np.exp(-0.5 * np.arange(M))
            al = np.sqrt(S * w / np.sum(w))
        e = rng.uniform(-0.5, 0.5, (n, M))
        Y = np.mean(a * a * e * e + 2 * a * al[None, :] * e, axis=1)
        tail = 1.0
        for t_eff, sig, p in items_ly[:-1]:
            tail -= p[it_t]
            yj = (t_eff[it_t] - t[it_t]) * mu
            emp = float(np.mean(Y > yj))
            assert emp <= tail + 5 * math.sqrt(max(emp, 1.0 / n) / n) + 1e-12


def test_cross_tau_rigorous_ly_edge_cases():
    """Verify arb closed-form erfi and Riemann fallback agree and handle extreme parameters cleanly."""
    # Moderate parameter: erfi path, strictly tighter than old cosh bound
    t1 = SL._cross_tau_rigorous_ly(0.05, 46, 0.453, 0.2, 2.5)
    t1_old = SL._cross_tau_rigorous(0.05, 46, 0.453, 0.2, 2.5)
    assert 0.0 < t1 < t1_old
    # Very large mut >> a^2 (tests cancellation / Riemann fallback)
    t2 = SL._cross_tau_rigorous_ly(0.5, 46, 0.05, 10.0, 2.0)
    assert 0.0 < t2 <= 1.0
    # Zero mut matches M_eps(th a^2)
    t3 = SL._cross_tau_rigorous_ly(0.05, 46, 0.453, 0.0, 5.0)
    t3_old = SL._cross_tau_rigorous(0.05, 46, 0.453, 0.0, 5.0)
    assert t3 == pytest.approx(t3_old, rel=1e-9)
    assert SL._cross_tau_rigorous_ly(0.05, 46, 0.453, 0.2, 0.0) == 1.0


def test_execres_apply_keeps_lattice_and_scales_stride():
    from vernier import planner_execres as XR
    with resources.files("vernier").joinpath("data/frontier.jsonl").open() as fh:
        row = next((json.loads(l) for l in fh if json.loads(l)["id"] == "n4-cert-102"), None)
    if row is None:
        pytest.skip("atlas row n4-cert-102 not shipped")
    p = row["plan"]
    v = dict(shift="coarse", pc=2, cc=2, pf=1, cf=1)
    q = XR.apply(p, v)
    for sp0, sp1 in zip(p["spectra"], q["spectra"]):
        if sp0["emit"] == "power":
            assert sp1["P"] == 2 * sp0["P"] and sp1["cols"]["fd"] == 2 * sp0["cols"]["fd"]
            assert sp1["subbin_shift"] == "per_segment"
        else:
            assert sp1 == sp0
    for s0, s1 in zip(p["stages"], q["stages"]):
        assert s1["bank"].get("mu") == s0["bank"].get("mu")
        if s0["bank"].get("f_stride_q0"):
            assert s1["bank"]["f_stride_q0"] == 2 * s0["bank"]["f_stride_q0"]
    assert q["meta"]["exec_res"]["pc"] == 2
    assert XR.apply(p, dict(shift="none", pc=1, cc=1, pf=1, cf=1)) == p


def test_execres_search_respects_budget_and_factor():
    from vernier import planner_execres as XR
    calls = []

    def ev(q):
        v = (q.get("meta") or {}).get("exec_res") or {"shift": "none", "pc": 1, "cc": 1}
        calls.append(v)
        D = 100.0 + (5 if v["shift"] == "coarse" else 0) + 3 * (v["pc"] - 1) + 2 * (v["cc"] - 1)
        return D, 1000.0, None

    plan = {"spectra": [{"id": "c", "emit": "power", "P": 2, "cols": {"fd": 4, "fdd": 1}}], "stages": []}
    orig = XR.plan_P_ok
    XR.plan_P_ok = lambda q: True
    try:
        Df = lambda k: 100.0 + (5 if k[0] == "coarse" else 0) + 3 * (k[1] - 1) + 2 * (k[2] - 1)
        grid = {XR.key(v) for v in XR.grid_variants()}
        for B in (1.0, 1.10, 1.2, 3.0):
            ok = [k for k, f in XR.PRICE_FACTORS.items() if k in grid and f <= B * (1 + 1e-9)]
            best = XR.search(plan, ev, budget=1000.0 * B)
            assert best[0] == max(Df(k) for k in ok)
    finally:
        XR.plan_P_ok = orig
