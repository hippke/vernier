# SPDX-License-Identifier: GPL-3.0-or-later
"""Multi-harmonic emission: vn_segspectra_harmonic_sum (MAXPLUS_TRACK) is EXACT against a numpy
reference, and MAXPLUS_TRACK on the sum equals a numpy max-plus DP on sum_h 2F_h(h f) (Sun, Melatos & Lasky 2019)."""
import ctypes

import numpy as np

from vernier import api
from test_combine import (VN_BANK_FFTGRID, VN_COMB_MAXPLUS_TRACK, VN_VAR_MAXPLUS_NAIVE, VN_VAR_VANHERK, VnBankTile,
                          VnCombineSpec, VnCounters, VnSegSpectra, VnSelectSpec, VnSurvivors, _bind_lib, _make_power_sp)

T = 432000.0


def _lib():
    lib = _bind_lib(api.library_path())
    lib.vn_segspectra_harmonic_sum.argtypes = [ctypes.POINTER(ctypes.POINTER(VnSegSpectra)),
                                               ctypes.POINTER(ctypes.c_int32), ctypes.c_int32, ctypes.c_void_p,
                                               ctypes.POINTER(VnSegSpectra), ctypes.POINTER(ctypes.c_int64),
                                               ctypes.c_void_p]
    lib.vn_segspectra_harmonic_sum.restype = ctypes.c_int
    return lib


def _pair(rng, n_seg=10, nb0=200, pad0=4, nb1=260, pad1=4, k00=-100, k01=-130, fhet1=200.5):
    st0 = ((nb0 + 2 * pad0 + 15) // 16) * 16
    st1 = ((nb1 + 2 * pad1 + 15) // 16) * 16
    d0 = rng.chisquare(4.0, size=(n_seg, 1, st0)).astype(np.float32)
    d1 = rng.chisquare(4.0, size=(n_seg, 1, st1)).astype(np.float32)
    s0, k0 = _make_power_sp(n_seg, 1, nb0, pad0, 4, T, d0)
    s1, k1 = _make_power_sp(n_seg, 1, nb1, pad1, 2, T, d1)
    s0.f_het, s1.f_het = 100.25, fhet1
    k0[4][:] = k00
    k1[4][:] = k01
    return (s0, s1), (k0, k1), (d0, d1)


def _ref_sum(d0, d1, o, nb0, pad0):
    row = nb0 + 2 * pad0
    out = d0.copy()
    for s in range(d0.shape[0]):
        for j in range(row):
            i = o + j
            if 0 <= i < d1.shape[2]:
                out[s, 0, j] = np.float32(d0[s, 0, j] + d1[s, 0, i])
    return out


def test_harmonic_sum_exact_and_maxplus():
    lib = _lib()
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(256 << 20, ctypes.byref(arena)) == 0
    try:
        rng = np.random.default_rng(1218)
        (s0, s1), keep, (d0, d1) = _pair(rng)
        arr = (ctypes.POINTER(VnSegSpectra) * 2)(ctypes.pointer(s0), ctypes.pointer(s1))
        harm = (ctypes.c_int32 * 2)(1, 2)
        out = VnSegSpectra()
        unc = ctypes.c_int64(-1)
        assert lib.vn_segspectra_harmonic_sum(arr, harm, 2, arena, ctypes.byref(out), ctypes.byref(unc), None) == 0
        assert unc.value == 0
        # bin j of s0 (f = 100.25 + (k0 + j - pad) / (4T)) <-> bin j + o of s1, o = k00 - pad0 - k01 + pad1 = 30
        o = -100 - 4 - (-130) + 4
        ref = _ref_sum(d0, d1, o, 200, 4)
        got = np.ctypeslib.as_array(out.data, shape=d0.shape)
        row = 200 + 8
        assert np.array_equal(got[:, :, :row], ref[:, :, :row])          # bitwise
        # MAXPLUS_TRACK (delta = 1) on the sum = numpy max-plus DP on the same rows (both variants)
        E = ref[:, 0, 4:4 + 200].astype(np.float32)
        d = E[0].copy()
        for t in range(1, E.shape[0]):
            m = d.copy()
            m[1:] = np.maximum(m[1:], d[:-1])
            m[:-1] = np.maximum(m[:-1], d[1:])
            d = (m + E[t]).astype(np.float32)
        for var in (VN_VAR_VANHERK, VN_VAR_MAXPLUS_NAIVE):
            bk = VnBankTile()
            bk.kind = VN_BANK_FFTGRID
            bk.ndim = 1
            bk.gen[0][0] = 1.0 / (4 * T)
            bk.lo[0], bk.hi[0] = -100, 100            # baseband bins k0 .. k0 + n_bins - 1 (k0 = -100)
            spec = VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=var, N=10, G=1, delta_minus=1, delta_plus=1)
            sv = VnSurvivors()
            cnt = VnCounters()
            assert lib.vn_combine_full_bank(ctypes.byref(spec), ctypes.byref(out), ctypes.byref(bk),
                                            ctypes.byref(VnSelectSpec(x=0.0)), arena, ctypes.byref(sv),
                                            ctypes.byref(cnt)) == 0
            st = np.ctypeslib.as_array(sv.stat, shape=(sv.t.n,))
            assert sv.t.n == 200
            assert np.float32(st.max()) == np.float32(d.max())
        # a half-bin offset of the harmonic grid is refused; a narrow harmonic band is reported as uncovered
        (s0, s1), keep2, _ = _pair(rng, fhet1=200.5 + 0.5 / (2 * T))
        arr = (ctypes.POINTER(VnSegSpectra) * 2)(ctypes.pointer(s0), ctypes.pointer(s1))
        assert lib.vn_segspectra_harmonic_sum(arr, harm, 2, arena, ctypes.byref(VnSegSpectra()), None, None) != 0
        (s0, s1), keep3, _ = _pair(rng, nb1=150)
        arr = (ctypes.POINTER(VnSegSpectra) * 2)(ctypes.pointer(s0), ctypes.pointer(s1))
        assert lib.vn_segspectra_harmonic_sum(arr, harm, 2, arena, ctypes.byref(VnSegSpectra()), ctypes.byref(unc),
                                              None) == 0
        assert unc.value > 0
        del keep, keep2, keep3
    finally:
        lib.vn_arena_destroy(arena)
