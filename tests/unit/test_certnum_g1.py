# SPDX-License-Identifier: GPL-3.0-or-later
"""Nested-cell check (offline certification tool n2_certnum_g1): the finer stage-0 cells are nested in the family's and never lower a pair's
power bound (exact-pmf and Chernoff laws), the verify levels dominate the coarse ones, and the module is inert when off.
Needs the N2 family certifier scripts (VERNIER_N2_FAMILY_SCRIPTS, desk only)."""
import os
import sys

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
N2S = os.environ.get("VERNIER_N2_FAMILY_SCRIPTS", "")
pytestmark = [pytest.mark.skipif(not (N2S and os.path.isdir(N2S)),
                                 reason="N2 family scripts not available (VERNIER_N2_FAMILY_SCRIPTS)"),
              pytest.mark.slow, pytest.mark.timeout(600)]


@pytest.fixture(scope="module")
def mods():
    sys.path.insert(0, N2S)
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    import n2_core as C
    import n2_certnum_g1 as G
    return C, G


def _ctx(C, L_tree, M_conv_max):
    h = 3000.0
    tab = C.build_amplitude_tables(nx=400, ny=60, xmax=2.0, ymax=3.0)
    zeta = np.pi * C.FDDMAX * h ** 3 / (24.0 * np.sqrt(7.0))
    ctx = C.eval_fdmt_stage0_ib_rand(L_tree=L_tree, G_inc=1, h=h, L_fdd=2, Y_seg=0.3, zeta_seg=zeta, tab=tab,
                                     n_ab=(16, 8), Lv=64, exact_conv=True, M_conv_max=M_conv_max)
    return ctx


def _q(t=60.0, df=4 * 32):
    from scipy import stats
    G = np.geomspace(1e-3, 1e4, 400)
    Q = stats.ncx2.sf(t, df, G)
    return lambda x: np.interp(np.log(np.maximum(x, 1e-3)), np.log(G), Q)


@pytest.mark.parametrize("L_tree,M_conv_max", [(5, 128), (8, 128)])     # exact pmf (M_0 32) and Chernoff (M_0 256)
def test_fine_cells_nest_and_dominate(mods, L_tree, M_conv_max, monkeypatch):
    C, G = mods
    ctx = _ctx(C, L_tree, M_conv_max)
    monkeypatch.setenv("VERNIER_N2_G1_CELLS", "64,32")
    f = G._fine(ctx)                                     # raises if the fine cells do not nest in the family's
    assert f["lo"].shape[0] == 64 * 32 and np.bincount(f["parent"]).tolist() == [16] * 128
    gs = np.linspace(0.05, 2.0, 64)
    q = _q(df=4 * ctx["M_0"], t=float(4 * ctx["M_0"] + 6 * np.sqrt(8 * ctx["M_0"])))
    for d in (0, 3, ctx["M_tree"] // 2 + 1):
        for D in (1.5, 3.0, 6.0):
            lam_h = 0.24 * ctx["h"] * gs / D ** 2 * 50.0
            pc = G._pw_direct(G.coarse_law(C, ctx, d, 0), lam_h, q)
            pf = G._pw_direct(G.fine_law(C, ctx, d, 0), lam_h, q)
            assert np.all(pf >= pc - 1e-12), (d, D, float((pc - pf).max()))


def test_tabulated_power_is_a_lower_bound(mods, monkeypatch):
    C, G = mods
    monkeypatch.setenv("VERNIER_N2_G1_CELLS", "32,16")
    ctx = _ctx(C, 5, 128)
    q = _q(df=4 * ctx["M_0"], t=float(4 * ctx["M_0"] + 6 * np.sqrt(8 * ctx["M_0"])))
    law = G.fine_law(C, ctx, 5, 1)
    lam_h = np.geomspace(1e-2, 1e2, 500)
    assert np.all(G.pw_law(law, lam_h, q) <= G._pw_direct(law, lam_h, q) + 1e-12)
    rng = np.random.default_rng(1)
    lam_r = rng.permutation(lam_h)
    assert np.all(G._pw_sub(law, lam_r, q) <= G._pw_direct(law, lam_r, q) + 1e-12)


def test_inert_when_off(mods, monkeypatch):
    C, G = mods
    monkeypatch.setenv("VERNIER_N2_CERTNUM", "off")
    assert not G.active()
    ctx = _ctx(C, 5, 128)
    assert not G._on(ctx)
