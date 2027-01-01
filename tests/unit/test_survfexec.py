# SPDX-License-Identifier: GPL-3.0-or-later
"""Survivor at the executed track: an INCOH_TREE survivor reports the centre of its executed track.

The executed track of template (c0, c1 = strip base + d, c2 = layer mid + m) is the bank point's track shifted by a
constant (root-scan pointer shift on odd d, integer mean-parabola shift on CS sub-layers). The next stage's children are
centred on the reported frequency and the certifiers centre the frequency offset on the executed track, so the two must
agree. Paths are decoded per segment (one non-zero segment per run, value = row index); within one strip and CS layer the
leaf offsets are shared, so the measured shift relative to the (d = 0, m = 0) template is exact."""
import ctypes
import os
import sys

import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import test_combine as TC  # noqa: E402

LIB = os.path.join(HERE, "..", "..", "build", "libvernier.so")


def _decode(lib, L_tree, G_inc, Ms, toff):
    M_tree = 1 << L_tree
    N = M_tree * G_inc
    T_seg, P = 100.0, 2
    df = 1.0 / (P * T_seg)
    Nf = 8
    pad = 4 * M_tree + 96
    n_bins = Nf + 2 * M_tree + 64
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    t_mid = (np.arange(N) - 0.5 * (N - 1) + toff) * T_seg
    dt_span = (M_tree - 1) * G_inc * T_seg
    s_fd, s_fdd = df / dt_span, (16.0 * df / dt_span ** 2 if Ms > 0 else 0.0)
    R = 2 * Ms + 1
    n1 = 2 * (M_tree - 1) + 1
    origin = ((M_tree + 60) * df, 0.0, 0.0)
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(1 << 30, ctypes.byref(arena)) == 0
    runs = []
    try:
        for seg in range(N):
            pw = np.zeros((N, 1, stride), dtype=np.float32)
            pw[seg, 0, :] = np.arange(stride, dtype=np.float32) + 1.0
            sp, keep = TC._make_power_sp(N, 1, n_bins, pad, P, T_seg, pw, t_mid=t_mid)
            bk = TC.VnBankTile()
            bk.kind = TC.VN_BANK_FFTGRID
            bk.ndim = 3 if Ms > 0 else 2
            bk.gen[0][0], bk.gen[1][1], bk.gen[2][2] = df, s_fd, s_fdd
            bk.origin[0] = origin[0]
            bk.lo[0], bk.hi[0] = 0, Nf
            bk.lo[1], bk.hi[1] = 0, n1
            bk.lo[2], bk.hi[2] = 0, (R if Ms > 0 else 1)
            spec = TC.VnCombineSpec(kind=TC.VN_COMB_INCOH_TREE, variant=TC.VN_VAR_CS_FDMT if Ms else TC.VN_VAR_FDMT,
                                    N=N, tree_L=L_tree, tree_G_inc=G_inc, tree_Ms=Ms, tree_TF=64)
            sel = TC.VnSelectSpec(x=-1.0)
            out, cnt = TC.VnSurvivors(), TC.VnCounters()
            assert lib.vn_combine_full_bank(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(bk), ctypes.byref(sel),
                                            arena, ctypes.byref(out), ctypes.byref(cnt)) == 0
            n = out.t.n
            c = [np.ctypeslib.as_array(out.t.c[i], (n,)).copy() for i in range(3)]
            l0 = np.ctypeslib.as_array(out.t.lam[0], (n,)).copy()
            v = np.ctypeslib.as_array(out.stat, (n,)).copy()
            runs.append({(a, b, cc): (int(round(x)) - 1, f) for a, b, cc, x, f in zip(c[0], c[1], c[2], v, l0)})
    finally:
        lib.vn_arena_destroy(arena)
    keys = sorted(set.intersection(*[set(r) for r in runs]))
    J = {k: np.array([runs[s][k][0] for s in range(N)], float) for k in keys}
    F = {k: runs[0][k][1] for k in keys}
    lam = lambda c0, c1, c2: (origin[0] + c0 * df, c1 * s_fd, c2 * s_fdd)
    track = lambda L: L[0] + L[1] * t_mid + 0.5 * L[2] * t_mid ** 2
    worst, shifts = 0.0, set()
    mod_t = M_tree - 1
    for (a, c1, c2) in keys:
        q, d = divmod(c1, mod_t)
        base = q * mod_t
        if c1 == n1 - 1 and d == 0 and c1 > 0:
            base, d = c1 - mod_t, mod_t
        ref = (a, base, Ms if Ms > 0 else 0)
        if ref not in J:
            continue
        lt, lr = lam(a, c1, c2), lam(*ref)
        meas = np.mean(J[(a, c1, c2)] - J[ref]) * df - np.mean(track(lt) - track(lr)) + (F[ref] - lr[0])
        rep = F[(a, c1, c2)] - lt[0]
        worst = max(worst, abs(meas - rep) / df)
        shifts.add(round(rep / df, 4))
    return worst, shifts, len(keys)


@pytest.mark.parametrize("L_tree,G_inc,Ms,toff", [(4, 3, 0, 0.0), (7, 3, 1, 0.0), (5, 2, 3, -11.0)])
def test_survivor_reports_executed_centre(L_tree, G_inc, Ms, toff):
    if not os.path.exists(LIB):
        pytest.skip("build/libvernier.so not built")
    lib = TC._bind_lib(LIB)
    worst, shifts, n = _decode(lib, L_tree, G_inc, Ms, toff)
    assert n > 100
    assert worst < 1e-9, worst
    assert any(abs(s) > 0.1 for s in shifts)             # the shifts exist (odd d: 1/2 bin; CS layers: fdd_sh)
    if (L_tree, G_inc, Ms) == (7, 3, 1):                  # fr_pt_hp10 tree (+0.82283 bins at m = +1, odd d)
        assert 0.8228 in shifts and 0.5 in shifts and -0.3228 in shifts
