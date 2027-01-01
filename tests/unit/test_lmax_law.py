# SPDX-License-Identifier: GPL-3.0-or-later
"""Laws of the lmax2 statistic (python/vernier/lmax_law.py): closed-form null tail (float and arb) against
2-D quadrature of the CW_2 eigenvalue density and Monte Carlo, certified thresholds, n = 1 equals chi2_4, the
alignment factor kappa, and the planner option to_lmax2 (re-blocking, threshold, conformance, plan law)."""
import copy
import math

import numpy as np
import pytest
from scipy import integrate, special

from vernier import lmax_law as L


@pytest.fixture(scope="module", autouse=True)
def _offbin_audit_mode():
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery.
    Module scope: the module-scoped certificate fixtures run in audit mode too."""
    mp = pytest.MonkeyPatch()
    mp.setenv("VERNIER_OFFBIN", "off")
    yield
    mp.undo()



def _sf_quad(x, n):
    y = x / 2.0
    logc = -(special.gammaln(n) + special.gammaln(n - 1))

    def inner(l1):
        f = lambda l2: math.exp(logc + 2 * math.log(max(l1 - l2, 1e-300)) +  # noqa: E731
                                (n - 2) * (math.log(l1) + math.log(max(l2, 1e-300))) - l1 - l2)
        return integrate.quad(f, 0, l1, limit=200, epsabs=0, epsrel=1e-11)[0]
    return integrate.quad(inner, y, np.inf, limit=400, epsabs=0, epsrel=1e-10)[0]


@pytest.mark.parametrize("n,x", [(2, 20.0), (5, 40.0), (5, 60.0), (16, 120.0), (48, 200.0)])
def test_null_tail_closed_form_matches_quadrature(n, x):
    q = _sf_quad(x, n)
    assert abs(L.sf(x, n) - q) <= 1e-9 * q
    a = L.arb_sf(x, n)
    from vernier.cert import arb_hi, arb_lo
    assert arb_lo(a) <= q * (1 + 1e-9) and arb_hi(a) >= q * (1 - 1e-9)
    assert arb_hi(a) - arb_lo(a) < 1e-12 * q


def test_null_tail_monte_carlo():
    rng = np.random.default_rng(7)
    n, S = 6, 200000
    Z = rng.standard_normal((S, n, 2)) + 1j * rng.standard_normal((S, n, 2))   # w ~ CN(0, 2 I)
    a = np.sum(np.abs(Z[..., 0]) ** 2, 1)
    d = np.sum(np.abs(Z[..., 1]) ** 2, 1)
    b = np.sum(Z[..., 0] * np.conj(Z[..., 1]), 1)
    lm = 0.5 * (a + d) + np.sqrt(0.25 * (a - d) ** 2 + np.abs(b) ** 2)
    for x in (25.0, 35.0, 45.0):
        p = L.sf(x, n)
        assert abs((lm >= x).mean() - p) < 5 * math.sqrt(p / S) + 1e-5


def test_one_block_is_chi2_4_and_threshold():
    from scipy import stats
    assert abs(L.sf(30.0, 1) - stats.chi2.sf(30.0, 4)) < 1e-15
    for q, n in ((1.9e-6, 48), (5.6e-10, 126)):
        x = L.stage_threshold(q, n)
        from vernier.cert import arb_hi, x_eff
        assert arb_hi(L.arb_sf(x_eff(x), n)) <= q
        assert L.sf(x * (1 - 1e-6), n) > q * (1 - 1e-4)    # smallest such x (up to rel 1e-9 bisection)


def test_kappa_bounds():
    # long blocks: nearly proportional M_b -> kappa ~ 1; the bound is in (0, 1]
    k_long = L.alignment_kappa(["H1", "L1"], 6.1237, 1.0267, 657000.0, 12, t_mid=1.3847e9, n_phase=3)
    assert 0.99 < k_long <= 1.0
    assert L.alignment_kappa(["H1", "L1"], 1.0, 0.3, 1000.0, 1) == 1.0



def test_lmax2_composes_with_am_capture_and_cos2():
    """Phase 2 soundness: the stage factors act on disjoint stages and commute. AM capture (am_capture.py) scales only
    stages on per-detector POWER providers; lmax2 needs a demodulated complex provider (COH_SEGCOMB), so it scales only
    its own stage (kappa, dof_miss = 2N) and leaves the retained-power law (linear/1 or cos2/1) of the stage unchanged."""
    import json
    import types
    from pathlib import Path
    from vernier import am_capture as AM, retained as R, twins as TW
    p = Path(__file__).resolve().parents[2] / "bench" / "panel" / "plans" / "b1e18.plan.json"
    if not p.exists():
        pytest.skip("no b1e18 panel plan")
    plan = L.to_lmax2(json.loads(p.read_text()), 2, conform=False)          # stage 2: COH_SEGCOMB on fstat_seg
    kinds = [AM.stage_provider(plan, k)["kind"] for k in range(len(plan["stages"]))]
    assert kinds[:2] == ["sc_a", "sc_a"] and kinds[2] == "fstat_seg"

    def fresh():
        out = []
        for k, st in enumerate(plan["stages"]):
            out.append(TW.StageModel(k=k, K=1.0, dof=4 * int(st["N"]), x=float(st["select"]["x"]), L=float(st["L"]),
                                     law=TW.law_lattice(0.1, law=R.COS2)))
        return out

    a = fresh()
    laws_before = [s.law for s in a]
    TW.apply_lmax2(plan, a)
    AM.apply_to_model(types.SimpleNamespace(stages=a), plan)
    b = fresh()
    AM.apply_to_model(types.SimpleNamespace(stages=b), plan)
    TW.apply_lmax2(plan, b)
    kap = L.plan_kappas(plan)[2]
    for k, st in enumerate(plan["stages"]):
        am, _ = AM.stage_retained(plan, k)
        exp_L = float(st["L"]) * am * (kap if k == 2 else 1.0)
        assert a[k].L == pytest.approx(exp_L, rel=1e-12) and b[k].L == pytest.approx(exp_L, rel=1e-12)
        assert (am < 1.0) == (k < 2)                       # AM only on the per-detector power stages
        assert a[k].law is laws_before[k]                  # cos2 law object untouched
    assert a[2].dof_miss == 2 * int(plan["stages"][2]["N"]) and a[2].stat == "lmax2" and a[0].stat == "2f"


def test_to_lmax2_reblocks_and_sets_threshold():
    import json
    from pathlib import Path
    p = Path(__file__).resolve().parents[2] / "bench" / "panel" / "plans" / "b1e20.plan.json"
    if not p.exists():
        pytest.skip("no b1e20 panel plan")
    plan = json.loads(p.read_text())
    k = 1                                                     # COH_SEGCOMB, N = 36, G = 3
    st = plan["stages"][k]
    G0, N0 = st["combine"]["G"], st["N"]
    new = L.to_lmax2(copy.deepcopy(plan), k, conform=False)
    s2 = new["stages"][k]
    assert s2["combine"]["stat"] == "lmax2" and s2["N"] == N0 and s2["combine"]["G"] == G0
    q = float(st["select"]["q"])
    assert abs(L.sf(s2["select"]["x"], N0) / q - 1) < 1e-4
    assert s2["select"]["x"] < st["select"]["x"]


def test_to_lmax2_reblock_and_plan_law():
    import json
    from pathlib import Path
    from vernier import plan_law as PL
    p = Path(__file__).resolve().parents[2] / "bench" / "panel" / "plans" / "b1e20.plan.json"
    if not p.exists():
        pytest.skip("no b1e20 panel plan")
    plan = json.loads(p.read_text())
    new = L.to_lmax2(copy.deepcopy(plan), 1, G=2, conform=False)
    s = new["stages"][1]
    assert (s["N"], s["combine"]["G"], s["select"]["dof"]) == (54, 2, 216)
    assert abs(s["T"] - plan["stages"][1]["T"] * 2 / 3) < 1e-6 * s["T"]
    lad = PL.plan_ladder_stages(new)
    assert lad[1]["dof"] == 108 and lad[1]["L"] < plan["stages"][1]["L"] and lad[2]["dof"] == 4 * plan["stages"][2]["N"]
    with pytest.raises(ValueError):
        L.to_lmax2(copy.deepcopy(plan), 1, G=5, conform=False)          # 108 fine segments not a multiple of 5
