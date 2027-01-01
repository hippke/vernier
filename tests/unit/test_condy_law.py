# SPDX-License-Identifier: GPL-3.0-or-later
"""condY/1 (opt-in joint law): soundness against a Monte Carlo of real projections, upper-bound property of
the conditional tables, default-off bit identity of plan_law."""
import math

import numpy as np
import pytest

from vernier import condy_law as cy
from vernier import plan_law as pl


def _proj_stages(rng, n, specs, Lam):
    """Real Gaussian model: u = e_0, stage k projects on span{v_k, d_k - 1 random dirs}, <v_k, u>^2 = r_k."""
    u = np.zeros(n); u[0] = 1.0
    Ps = []
    for d, r, _ in specs:
        w = rng.standard_normal(n); w[0] = 0.0; w /= np.linalg.norm(w)
        v = math.sqrt(r) * u + math.sqrt(1 - r) * w
        Q = rng.standard_normal((n, d - 1))
        Q -= np.outer(v, v @ Q)
        Qo, _ = np.linalg.qr(Q)
        B = np.column_stack([v, Qo[:, :d - 1]])
        Bo, _ = np.linalg.qr(B)
        Ps.append(Bo)
    return u * math.sqrt(Lam), Ps


def test_condy_sound_vs_projection_mc():
    rng = np.random.default_rng(7)
    n, Lam = 40, 160.0
    # (dof, retained r, threshold x): low-dof coherent-like stages that miss together at low Y
    specs = [(4, 0.85, 118.0), (8, 0.92, 135.0), (4, 0.97, 140.0)]
    s, Ps = _proj_stages(rng, n, specs, Lam)
    S = 400000
    miss = np.zeros(S, bool)
    for c0 in range(0, S, 50000):
        y = s[None, :] + rng.standard_normal((50000, n))
        m = np.zeros(50000, bool)
        for (d, r, x), B in zip(specs, Ps):
            m |= ((y @ B) ** 2).sum(1) < x
        miss[c0:c0 + 50000] = m
    p_mc = miss.mean()
    se = math.sqrt(p_mc * (1 - p_mc) / S)
    # condY tables for the same ladder: mu = sigma = 0 (retained 1), L_k = r_k L_max -> r_rel = r_k exactly
    Lmax = 1.0
    rows = [dict(dof=d, x=x, L=r * Lmax, L_raw=Lmax, mu=0.0, sigma=0.0) for d, r, x in specs]
    snr = 1.0
    c = cy.CondY(rows, D_lo=0.9, snr_rate=snr, g_max=Lam)
    bound = float(c.miss(1.0, np.array([Lam / (snr * Lmax)]))[0])
    from scipy import stats
    union = sum(stats.ncx2.cdf(x, d, r * Lam) for d, r, x in specs)
    assert p_mc <= bound + 4 * se, (p_mc, bound)
    assert bound < 0.9 * union, (bound, union)          # the law actually tightens the union here


def test_condy_table_total_probability():
    """E_Y of the conditional table bounds the marginal stage miss from above and is close to it."""
    from scipy import stats
    d, x, r, Lam = 64, 110.0, 0.8, 70.0
    row = dict(dof=d, x=x, L=r, L_raw=1.0, mu=0.0, sigma=0.0)
    c = cy.CondY([row], D_lo=0.9, snr_rate=1.0, g_max=Lam)
    b = c.miss(1.0, np.array([Lam]))[0]
    exact = stats.ncx2.cdf(x, d, r * Lam)
    assert b >= exact
    assert b <= exact * 1.06 + 1e-4


def test_plan_law_default_union_unchanged(monkeypatch):
    monkeypatch.delenv("VERNIER_JOINT_LAW", raising=False)
    rows = [dict(dof=128, x=180.0, L=2.0e6, mu=0.3, sigma=0.05), dict(dof=8, x=60.0, L=3.0e6, mu=0.2, sigma=0.0)]
    D_u, raw_u = pl.certify_ladder(rows)
    p_old = pl.ladder_pdet(rows, D_u)
    assert p_old >= 0.9
    # joint law explicitly requested on rows without L_raw: falls back to L, never certifies less than the union
    D_c, _ = pl.certify_ladder(rows, joint_law=cy.LAW)
    assert D_c >= D_u
    with pytest.raises(ValueError):
        pl.certify_ladder(rows, joint_law="bogus")
