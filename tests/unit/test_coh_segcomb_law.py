# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-block COH_SEGCOMB law (vernier.coh_segcomb_law) against the EXECUTOR.

(1) C library: noise-free midpoint-referenced fine segment spectra of a cubic-phase source (P = 2 bins, exact rect
    DTFT), COH_SEGCOMB rec through vn_combine_list on templates at random offsets; the executor's statistic must equal
    the emulation sum_b |sum_{s in b} X_s(b_s) exp(-i 2 pi Phi_tmpl(t_s))|^2 (b_s = nearest bin of the template track
    at the segment midpoint) up to one constant (the block's 2F normalisation): this pins the emulation to the C code.
(2) retained fraction emulation / (N G^2) >= the law's a2_eff for random sources and for sources at the corners of the
    executed child box (largest |delta_b|), on R9 / R15 child-stage geometries (0360 stage 1, 0296 stage 2, 0309 stage 1).
(3) block-constant offsets (fd = fdd = 0): the per-block law equals the family's one-block formula."""
import ctypes
import math
import os

import numpy as np
import pytest

from vernier import api
from vernier import coh_segcomb_law as CSL

import test_combine as TC

U, W = np.polynomial.legendre.leggauss(48)
U = 0.5 * U
W = 0.5 * W


def seg_amp(xs, ys):
    """segment amplitude E_u exp(i(2 pi x u + pi y (u^2 - 1/12))) (rect window, u in [-1/2, 1/2])."""
    xs = np.atleast_1d(np.asarray(xs, float))
    ys = np.broadcast_to(np.asarray(ys, float), xs.shape)
    ph = 2 * np.pi * xs[:, None] * U[None, :] + np.pi * ys[:, None] * (U ** 2 - 1.0 / 12.0)[None, :]
    return (np.exp(1j * ph) * W[None, :]).sum(axis=1)


def re_im_table(ymax, xmax=1.6, dx=2e-4):
    """running min Re / max |Im| of seg_amp over x in [0, X], |y| <= ymax (grid + Lipschitz margins)."""
    xs = np.arange(0.0, xmax + dx, dx)
    ys = np.linspace(-ymax, ymax, 9) if ymax > 0 else np.array([0.0])
    A = np.array([seg_amp(xs, y) for y in ys])
    mg = (math.pi / 2) * dx / 2 + math.pi / math.sqrt(180.0) * ((ys[1] - ys[0]) if len(ys) > 1 else 0.0) / 2
    re = np.minimum.accumulate(A.real.min(axis=0) - mg)
    im = np.maximum.accumulate(np.abs(A.imag).max(axis=0) + mg)

    def f(x):
        i = np.minimum(np.ceil(np.asarray(x) / dx - 1e-12).astype(np.int64), len(xs) - 1)
        bad = np.asarray(x) >= xs[-1]
        return np.where(bad, -1.0, re[i]), np.where(bad, 9.0, im[i])
    return f


def phase_cyc(t, f, fd, fdd):
    return f * t + 0.5 * fd * t * t + fdd * t ** 3 / 6.0


def spectra(src, t_mid, h, P, n_bins, pad):
    """X_s(j) = exp(i 2 pi Phi(t_s)) (1/h) int exp(i 2 pi (Phi(t_s + tau) - Phi(t_s) - nu_j tau)) dtau, nu_j = (j - pad) df."""
    f, fd, fdd = src
    df = 1.0 / (P * h)
    nu = (np.arange(n_bins + 2 * pad) - pad) * df
    tau = U * h
    X = np.zeros((len(t_mid), len(nu)), dtype=complex)
    for s, ts in enumerate(t_mid):
        dphi = phase_cyc(ts + tau, f, fd, fdd) - phase_cyc(ts, f, fd, fdd)          # [n_u]
        X[s] = np.exp(2j * np.pi * phase_cyc(ts, f, fd, fdd)) * (
            np.exp(2j * np.pi * (dphi[None, :] - nu[:, None] * tau[None, :])) * W[None, :]).sum(axis=1)
    return X, df


def emulate(X, tmpl, t_mid, df, pad, N, G):
    f, fd, fdd = tmpl
    out = 0.0
    for b in range(N):
        acc = 0.0 + 0.0j
        for s in range(b * G, (b + 1) * G):
            nu_t = f + fd * t_mid[s] + 0.5 * fdd * t_mid[s] ** 2
            j = int(math.floor(nu_t / df + 0.5)) + pad
            acc += X[s, j] * np.exp(-2j * np.pi * phase_cyc(t_mid[s], f, fd, fdd))
        out += abs(acc) ** 2
    return out


def c_stat(lib, X, t_mid, h, P, n_bins, pad, N, G, tmpls):
    n_seg = len(t_mid)
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    data = np.zeros((1, n_seg, 1, stride, 4), dtype=np.float32)
    data[0, :, 0, :X.shape[1], 0] = X.real
    data[0, :, 0, :X.shape[1], 1] = X.imag
    sp, keep = TC._make_complex_sp(n_seg, 1, n_bins, pad, P, h, seed=1)
    tm = np.ascontiguousarray(t_mid, dtype=np.float64)
    abc = np.ascontiguousarray(np.tile([1.0, 1.0, 0.0], (n_seg, 1)), dtype=np.float64)
    dc = np.ascontiguousarray(data)
    sp.t_mid = tm.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.abc = abc.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.data = dc.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
    sp.f_het = 0.0
    sp.stride = stride
    tpl, kt = TC._make_templates(*[np.array([t[i] for t in tmpls]) for i in range(3)])
    stat = np.zeros(len(tmpls), dtype=np.float32)
    spec = TC.VnCombineSpec(kind=TC.VN_COMB_COH_SEGCOMB, variant=TC.VN_VAR_SEG_REC, N=N, G=G)
    cnt = TC.VnCounters()
    assert lib.vn_combine_list(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(tpl),
                               stat.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), ctypes.byref(cnt)) == 0
    del keep, kt
    return stat.astype(float)


# scaled geometries (h = 1, the child half offsets in units of the stage's own steps, as in the real plans)
GEOMS = {
    # name: (G, N, half (f, fd, fdd) in Hz-units for h = 1, t_b offset)
    "r9_0360_st1": (8, 6, (0.5 / (2 * 8), None, None)),
    "r15_0296_st2": (20, 1, (0.5 / (2 * 20), None, None)),
    "r15_0309_st1": (8, 2, (0.5 / (2 * 8), None, None)),
}


def _geom(name):
    """the real plans' child steps scaled to h = 1 s: f step 1/(2 G h); fd / fdd steps such that the edge offsets are
    the plans' (0360 st1: fd half step x T / 2 = 0.43 block bins; 0296 st2 inactive fd: 0.45 bins; 0309 st1: 0.3)."""
    G, N, (dfe, _, _) = GEOMS[name]
    T = N * G
    hb = G
    edge_bins = {"r9_0360_st1": 0.43, "r15_0296_st2": 0.45, "r15_0309_st1": 0.30}[name]
    dfde = edge_bins / hb / (0.5 * T)
    dfdde = 0.2 * dfde / (0.5 * T)
    return G, N, (dfe, dfde, dfdde)


@pytest.mark.parametrize("name", sorted(GEOMS))
def test_c_executor_matches_emulation_and_bound(name):
    lib = TC._bind_lib(api.library_path())
    G, N, half = _geom(name)
    h, P = 1.0, 2
    n_seg = N * G
    t_mid = (np.arange(n_seg) - 0.5 * (n_seg - 1)) * h
    rng = np.random.default_rng(7)
    f0 = 37.3 / (P * h) / 1.0
    src = (f0, 0.0, 0.0)
    n_bins, pad = 200, 40
    X, df = spectra(src, t_mid, h, P, n_bins, pad)
    offs = [rng.uniform(-1, 1, 3) * np.array(half) for _ in range(40)]
    offs += [np.array([a, b, c]) * np.array(half) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
    tmpls = [(src[0] - o[0], src[1] - o[1], src[2] - o[2]) for o in offs]
    cs = c_stat(lib, X, t_mid, h, P, n_bins, pad, N, G, tmpls)
    em = np.array([emulate(X, t, t_mid, df, pad, N, G) for t in tmpls])
    ratio = cs / em
    assert np.ptp(ratio) / np.mean(ratio) < 2e-3, (name, ratio.min(), ratio.max())
    frac = em / (N * G * G)
    ymax = max(abs(o[1]) for o in offs) * h * h * 2 + 1e-9
    a2 = CSL.stage_a2_eff(h, G, CSL.block_times(N, G, h, 0.0), half, re_im_table(ymax), n_cells=(8, 8, 4))
    assert a2 > 0.0, name
    assert frac.min() >= a2, (name, frac.min(), a2)


def test_block_constant_equals_family_formula():
    re_im = re_im_table(0.0)
    h, G = 1.0, 8
    dfe = 0.5 / (2 * G * h)
    a2 = CSL.stage_a2_eff(h, G, CSL.block_times(4, G, h, 0.0), (dfe, 0.0, 0.0), re_im, n_cells=(4, 1, 1))
    hb = G * h
    re_s, im_s = re_im(0.25 + dfe * h)
    V = (2 * math.pi * dfe * hb) ** 2 / 12.0
    amp = max(0.0, float(re_s) - 0.5 * V - float(im_s) * math.sqrt(V))
    assert abs(a2 - amp * amp) < 1e-9


# N2 executed stage-0 law: exact-phase block bound (CSL.stage_a2_eff_best) on N2-like geometries - a single long coherent block at the
# plan.c default cell (per-dimension mismatch pi^2 / 48: f step 1 / (2 T), fd / fdd steps from the coherent metric) and
# a multi-block stage with N2-like edge offsets (fd / fdd half steps giving ~0.4 / ~0.5 block bins at the stage edge).
def _default_cell_half(T):
    m = math.pi ** 2 / 48.0
    return (0.25 / T, math.sqrt(m / (math.pi ** 2 * T ** 4 / 180.0)), math.sqrt(m / (math.pi ** 2 * T ** 6 / 4032.0)))


N2_GEOMS = {"n2_single_block": (64, 1), "n2_edge_blocks": (4, 16)}


@pytest.mark.parametrize("name", sorted(N2_GEOMS))
def test_phase_bound_c_executor(name):
    lib = TC._bind_lib(api.library_path())
    G, N = N2_GEOMS[name]
    h, P = 1.0, 2
    n_seg = N * G
    T = n_seg * h
    if name == "n2_single_block":
        half = _default_cell_half(T)
    else:
        hb = G * h
        half = (0.25 / hb, 0.4 / hb / (0.5 * T), 0.5 / hb / (0.5 * T) ** 2 * 2.0)
    t_mid = (np.arange(n_seg) - 0.5 * (n_seg - 1)) * h
    rng = np.random.default_rng(11)
    src = (41.3 / (P * h), 0.0, 0.0)
    n_bins, pad = 240, 60
    X, df = spectra(src, t_mid, h, P, n_bins, pad)
    offs = [rng.uniform(-1, 1, 3) * np.array(half) for _ in range(40)]
    offs += [np.array([a, b, c]) * np.array(half) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
    tmpls = [(src[0] - o[0], src[1] - o[1], src[2] - o[2]) for o in offs]
    cs = c_stat(lib, X, t_mid, h, P, n_bins, pad, N, G, tmpls)
    em = np.array([emulate(X, t, t_mid, df, pad, N, G) for t in tmpls])
    ratio = cs / em
    assert np.ptp(ratio) / np.mean(ratio) < 2e-3, (name, ratio.min(), ratio.max())
    frac = em / (N * G * G)
    ymax = max(abs(o[1]) for o in offs) * h * h * 2 + 1e-9
    tb = CSL.block_times(N, G, h, 0.0)
    lg = {}
    a2 = CSL.stage_a2_eff_best(h, G, tb, half, re_im_table(ymax), n_cells=(16, 16, 8), log=lg)
    assert a2 >= lg["a2_eff_c2"] - 1e-12
    assert frac.min() >= a2, (name, frac.min(), a2, lg)
    if name == "n2_single_block":
        assert lg["a2_eff_phase"] > lg["a2_eff_c2"] + 0.1, lg          # the reason for the bound: tight where C2 is loose


# N2 executed stage-0 law v5: final-stage neighbour children (CSL.stage_a2_eff_nb). For every source offset o in the nearest child's
# cell, the bound must not exceed min over the window's unknown shift-set choices of max over the guaranteed children
# o + s step of the C executor's retained fraction.
NB_OPTIONS = [[(-1, 0, 1)], [(-1, 0, 1)], [(-1, 0), (0, 1)]]


@pytest.mark.parametrize("name", sorted(N2_GEOMS))
def test_neighbour_bound_c_executor(name):
    import itertools
    lib = TC._bind_lib(api.library_path())
    G, N = N2_GEOMS[name]
    h, P = 1.0, 2
    n_seg = N * G
    T = n_seg * h
    if name == "n2_single_block":
        half = _default_cell_half(T)
    else:
        hb = G * h
        half = (0.25 / hb, 0.4 / hb / (0.5 * T), 0.5 / hb / (0.5 * T) ** 2 * 2.0)
    step = tuple(2.0 * x for x in half)
    t_mid = (np.arange(n_seg) - 0.5 * (n_seg - 1)) * h
    rng = np.random.default_rng(12)
    src = (41.3 / (P * h), 0.0, 0.0)
    n_bins, pad = 240, 60
    X, df = spectra(src, t_mid, h, P, n_bins, pad)
    offs = [rng.uniform(-1, 1, 3) * np.array(half) for _ in range(40)]
    offs += [np.array([a, b, c]) * np.array(half) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1)]
    shifts = list(itertools.product((-1, 0, 1), repeat=3))
    tm = {}
    for i, o in enumerate(offs):
        for s in shifts:
            oo = o + np.array(s) * np.array(step)
            tm[(i, s)] = (src[0] - oo[0], src[1] - oo[1], src[2] - oo[2])
    keys = list(tm)
    em = {k: emulate(X, tm[k], t_mid, df, pad, N, G) / (N * G * G) for k in keys}
    sub = keys[::23]                                       # the C executor on a subset: same statistic
    cs = c_stat(lib, X, t_mid, h, P, n_bins, pad, N, G, [tm[k] for k in sub])
    ratio = cs / np.array([em[k] * N * G * G for k in sub])
    assert np.ptp(ratio) / np.mean(ratio) < 2e-3, (name, ratio.min(), ratio.max())
    true_min = 1e9
    for i in range(len(offs)):
        worst = 1e9
        for choice in itertools.product(*NB_OPTIONS):
            worst = min(worst, max(em[(i, s)] for s in itertools.product(*choice)))
        true_min = min(true_min, worst)

    def re_im_of(s):
        return re_im_table((half[1] + abs(s[1]) * step[1]) * h * h * 2 + (half[2] + abs(s[2]) * step[2]) * T * h * h + 1e-9)
    tb = CSL.block_times(N, G, h, 0.0)
    lg = {}
    a2 = CSL.stage_a2_eff_nb(h, G, tb, half, step, NB_OPTIONS, re_im_of, n_cells=(16, 16, 8), log=lg)
    assert a2 >= lg["a2_eff_nearest"] - 1e-12
    assert true_min >= a2, (name, true_min, a2, lg)
    print(name, "true", true_min, "nb bound", a2, "nearest bound", lg["a2_eff_nearest"])
