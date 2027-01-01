# SPDX-License-Identifier: GPL-3.0-or-later
"""N2 law v6 (offline certification tool n2_s0_exec_law, S0FDD2_MIX=1) - offset mixtures instead of worst cases.

Checks: the stage-0 fdd cells reduce to the law-v5 pad with one cell and nest in it with n cells; an inactive fdd lattice
is left alone; the StackSlide child mixture with one cell reproduces the family's worst-case offset model and n cells
never lower the stage power; the SC grouping is a lower bound of the cell mean with exact weights; install refuses a
design module without a2_mix support and v6 without the executed child law. The soundness of the mixture itself (uniform
offsets from the executor's per-box shifts) is tests/unit/test_g2_shift_mixture.py and lean/GwReach/G2Mixture.lean."""
import os
import sys
import types

import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "python"))
X = pytest.importorskip("n2_s0_exec_law", reason="offline N2 certifier (tools/) is not part of the package tree")

N2S = os.environ.get("VERNIER_N2_FAMILY_SCRIPTS", "")
need_n2 = pytest.mark.skipif(not (N2S and os.path.isdir(N2S)), reason="N2 family scripts not available (VERNIER_N2_FAMILY_SCRIPTS)")


def _ctx(C, h=3000.0, L_tree=4, active=True):
    tab = C.build_amplitude_tables(nx=200, ny=30, xmax=2.0, ymax=3.0)
    ctx = C.eval_fdmt_stage0_ib_rand(L_tree, 1, h, 4, 0.3, 1e-4, tab, n_ab=(4, 2))
    geom = dict(M_tree=1 << L_tree, G_inc=1, L_tree=L_tree, h=h, f_bin=1.0 / (2.0 * h), s_eff=2e-17, active=active,
                step_fdd=2e-17 if active else 0.0, Ms=0, n_col_fd=1)
    return X.patch_ctx(ctx, geom), geom


@need_n2
def test_mix_fdd_cells_reduces_and_nests():
    sys.path.insert(0, N2S)
    import n2_core as C
    ctx, g = _ctx(C)
    lo0, hi0 = ctx["lo_ab"] + ctx["fdd_lo"][None, :], ctx["hi_ab"] + ctx["fdd_hi"][None, :]
    c1 = X.mix_fdd_cells({k: (v.copy() if isinstance(v, np.ndarray) else v) for k, v in ctx.items()}, g, 1)
    assert c1["lo_ab"].shape == ctx["lo_ab"].shape                        # n = 1 is v5 (unchanged context)
    c8 = X.mix_fdd_cells({k: (v.copy() if isinstance(v, np.ndarray) else v) for k, v in ctx.items()}, g, 8)
    n_ab = ctx["lo_ab"].shape[0]
    assert c8["lo_ab"].shape[0] == 8 * n_ab and not np.any(c8["fdd_lo"]) and not np.any(c8["fdd_hi"])
    for i in range(8):                                                     # every u cell inside the v5 interval
        assert np.all(c8["lo_ab"][i * n_ab:(i + 1) * n_ab] >= lo0 - 1e-15)
        assert np.all(c8["hi_ab"][i * n_ab:(i + 1) * n_ab] <= hi0 + 1e-15)
    # the u cells together span the v5 interval exactly (outermost cells reach it)
    assert np.allclose(np.min(c8["lo_ab"].reshape(8, n_ab, -1), axis=0), lo0)
    ctx_i, g_i = _ctx(C, active=False)
    lo_i = ctx_i["lo_ab"].copy()
    X.mix_fdd_cells(ctx_i, g_i, 8)                                         # inactive: worst case kept
    assert np.array_equal(ctx_i["lo_ab"], lo_i) and np.any(ctx_i["fdd_hi"])


def _power(law, lam):
    _, v, w = law
    return float(np.sum((1.0 - np.exp(-lam * np.asarray(v))) * np.asarray(w)))


@need_n2
def test_mix_ss_child_one_cell_and_monotone():
    sys.path.insert(0, N2S)
    import n2_core as C
    tab = C.build_amplitude_tables(nx=200, ny=30, xmax=2.0, ymax=3.0)
    kw = dict(M_use=64, M_tot=64, h=3000.0, df_p=1e-4, dfd_p=1e-11, dfdd_p=2e-17, gam_f=1.0, r_fd_mult=1,
              r_fdd_mult=1, mode="IB_RAND", Y_seg=0.3, zeta_seg=1e-4, tab=tab, spec_tab=None, Lv=64,
              exact_conv=False, M_conv_max=128, t2_ref=0.0)
    info = C.ss_child_stage_spec(**kw)
    st = dict(step=[1.0, 2e-11, 4e-17])
    one = X.mix_ss_child(C, info, st, kw, 1)
    four = X.mix_ss_child(C, info, st, kw, 4)
    assert one["mix_cells"] == 1 and four["mix_cells"] == 64
    for lam in (0.02, 0.05, 0.1, 0.3):
        p_fam = _power(info["stat_law"], lam)
        p1, p4 = _power(one["stat_law"], lam), _power(four["stat_law"], lam)
        assert p1 <= p_fam * (1 + 2e-2) and p1 >= p_fam * (1 - 2e-2)       # same worst-case law, other binning
        assert p4 >= p1 - 1e-9                                             # mixture never below the worst cell
    st_in = dict(step=[1.0, 2e-11, 0.0])                                   # inactive fdd: one cell in fdd
    assert X.mix_ss_child(C, info, st_in, kw, 4)["mix_cells"] == 16


def test_group_min_lower_bound():
    rng = np.random.default_rng(5)
    for n, K in ((1024, 64), (1000, 64), (17, 64), (16384, 64)):
        v = rng.uniform(0.0, 1.0, n) ** 3
        a, w = X.group_min(v, K)
        assert len(a) == min(K, n) and abs(sum(w) - 1.0) < 1e-12
        assert a[0] == pytest.approx(v.min() - 1e-12)
        for lam in (0.5, 3.0, 20.0):
            q = lambda x: 1.0 - np.exp(-lam * np.asarray(x))   # noqa: E731
            assert float(np.dot(w, q(a))) <= float(np.mean(q(v))) + 1e-15


def test_install_guards(monkeypatch):
    C = types.SimpleNamespace(eval_fdmt_stage0_ib_rand=lambda *a, **k: None)
    N = types.SimpleNamespace(C=C)
    monkeypatch.setattr(X, "MIX", True)
    monkeypatch.setattr(X, "CHILD_EXEC", False)
    with pytest.raises(ValueError, match="S0FDD2_CHILD"):
        X.install(N)
    monkeypatch.setattr(X, "CHILD_EXEC", True)
    with pytest.raises(ValueError, match="a2_mix"):
        X.install(N)


@need_n2
def test_chunked_stage0_equals_n2_core():
    """Tabulated power curve: a lower bound of n2_core's, close to it; tabulated / chunked exhaustive check: same verdict, a lower bound."""
    sys.path.insert(0, N2S)
    import n2_core as C
    from scipy import stats
    tab = C.build_amplitude_tables(nx=200, ny=30, xmax=2.0, ymax=3.0)
    h, L_tree = 3000.0, 8                                                   # M_0 = 256 > M_conv_max: Chernoff
    ctx = C.eval_fdmt_stage0_ib_rand(L_tree, 1, h, 1, 0.3, 1e-4, tab, n_ab=(4, 2), M_conv_max=128)
    geom = dict(M_tree=1 << L_tree, G_inc=1, L_tree=L_tree, h=h, f_bin=1.0 / (2.0 * h), s_eff=4e-17, active=True,
                step_fdd=4e-17, Ms=0, n_col_fd=1)
    X.patch_ctx(ctx, geom)
    X.mix_fdd_cells(ctx, geom, 8)
    assert not ctx["use_conv"]
    t0, df0 = float(stats.chi2.isf(1e-3, 4 * 256)), 4 * 256

    lg = np.linspace(0.0, 400.0, 4001)                                   # ncx2 survival table (as the design module)
    vg = np.maximum.accumulate(stats.ncx2.sf(t0, df0, np.maximum(lg, 1e-12)))

    def qfun(x):
        return vg[np.clip(np.floor(np.maximum(0.0, x) / 0.1).astype(np.int64), 0, lg.size - 1)]
    C.precompute_stage0_ib_rand_laws(ctx, top_k_dl=3)
    gs = np.linspace(0.05, 1.0, 333)
    for D in (4.0, 6.0):
        a = C.stage0_ib_rand_power_curve(ctx, D, gs, qfun)
        b = X.power_curve_chunked(C.stage0_ib_rand_power_curve, ctx, D, gs, qfun)
        assert np.all(b <= a + 1e-15)                                      # tabulated: a lower bound
        assert np.all(b >= a - 0.01)                                       # within the 0.12 % lambda step
        miss = np.full(gs.size, 0.01)
        for tgt in (0.5, 0.9):
            ra = C.verify_stage0_ib_rand_all_dl_total(ctx, D, gs, qfun, miss, target=tgt)
            old = X.MIX_CHUNK
            try:
                X.MIX_CHUNK = 37
                rb = X.verify_chunked(C.verify_stage0_ib_rand_all_dl_total, ctx, D, gs, qfun, miss, target=tgt)
            finally:
                X.MIX_CHUNK = old
            # the refinements are read from a 0.12 % lambda grid (lower bounds): same verdict, value <= n2_core's
            assert ra[1] == rb[1] and rb[0] <= ra[0] + 1e-12 and rb[0] >= ra[0] - 5e-3, (D, tgt, ra, rb)
    lam = np.geomspace(0.01, 5.0, 2000)
    xs, pr = ctx["_laws"][0][1], ctx["_laws"][0][2]
    a = X._qmax_mean_direct(qfun, lam, xs, pr)
    b = X._qmax_mean(qfun, lam, xs, pr)
    assert np.all(b <= a + 1e-15) and np.all(b >= a - 0.01)
