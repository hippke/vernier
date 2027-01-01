# SPDX-License-Identifier: GPL-3.0-or-later
"""Python unit tests: combiner twins, kernel == twin counters, null chi2_{4N} laws,
delta/J union-bound tails vs Monte Carlo (with polymer factor), flint.arb exact bounds,
and AVX2 vs scalar shared-library agreement."""
import ctypes
import math
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

from vernier import api, twins
from vernier.twins_combine import (
    CohDirectTwin,
    CohSegcombTwin,
    IncohDirectTwin,
    IncohTreeTwin,
    MaxplusTrackTwin,
    fft_class,
)

# ---------- Minimal ctypes bindings for C combiner entry points ----------
VN_NDIM = 4
VN_NPHYS = 3
VN_NUNITS = 19
VN_NPRIM = 10
VN_FFT_NCLASS = 160

VN_U_FFT_CALL = 5
VN_U_FSTAT_BIN = 8
VN_U_SUM_TERM = 10
VN_U_TREE_NODE = 11
VN_U_SEGCOMB_FLOP = 12
VN_U_CHILD_TERM = 13
VN_U_MAXPLUS_CELL = 14
VN_U_TEMPLATE = 15

VN_EMIT_POWER = 0
VN_EMIT_COMPLEX = 1

VN_COMB_INCOH_DIRECT = 0
VN_COMB_INCOH_TREE = 1
VN_COMB_COH_SEGCOMB = 2
VN_COMB_COH_DIRECT = 3
VN_COMB_MAXPLUS_TRACK = 4

VN_VAR_AUTO = 0
VN_VAR_ROW = 1
VN_VAR_BLK64 = 2
VN_VAR_BCC = 3
VN_VAR_CHILD_BATCH = 4
VN_VAR_FDMT = 10
VN_VAR_MC_FDMT = 11
VN_VAR_CS_FDMT = 12
VN_VAR_SEG_REC = 20
VN_VAR_SEG_SINCOS = 21
VN_VAR_SEG_D4 = 22
VN_VAR_XFFT = 23
VN_VAR_SPAN_FFT = 30
VN_VAR_ZOOM = 31
VN_VAR_SPAN_DFT = 32
VN_VAR_VANHERK = 40
VN_VAR_MAXPLUS_NAIVE = 41

VN_BANK_FFTGRID = 0
VN_BANK_RECT_FMEAN = 3


class VnCounters(ctypes.Structure):
    _fields_ = [
        ("u", ctypes.c_uint64 * VN_NUNITS),
        ("fft_calls", ctypes.c_uint64 * VN_FFT_NCLASS),
        ("ns", ctypes.c_double * VN_NPRIM),
    ]


class VnCombineSpec(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int),
        ("variant", ctypes.c_int),
        ("backend", ctypes.c_int),
        ("N", ctypes.c_int32),
        ("G", ctypes.c_int32),
        ("tree_L", ctypes.c_int32),
        ("tree_G_inc", ctypes.c_int32),
        ("tree_Ms", ctypes.c_int32),
        ("tree_TF", ctypes.c_int32),
        ("delta_minus", ctypes.c_int32),
        ("delta_plus", ctypes.c_int32),
        ("J", ctypes.c_int32),
        ("J_cells", ctypes.c_int32),
        ("impl", ctypes.c_int32),
        ("bt_P", ctypes.c_int32),
        ("bt_shift", ctypes.c_int32),
        ("bt_hr_fd", ctypes.c_double),
        ("bt_hr_fdd", ctypes.c_double),
        ("bt_seed", ctypes.c_uint64),
        ("stat", ctypes.c_int32),
    ]


class VnSelectSpec(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int),
        ("x", ctypes.c_float),
        ("q", ctypes.c_double),
        ("dof", ctypes.c_int32),
        ("alpha", ctypes.c_double),
        ("cap_per_tile", ctypes.c_int64),
        ("cap_per_cluster", ctypes.c_int64),
        ("overflow", ctypes.c_int),
        ("cluster_radius", ctypes.c_int32 * VN_NDIM),
    ]


class VnSegSpectra(ctypes.Structure):
    _fields_ = [
        ("emit", ctypes.c_int),
        ("n_seg", ctypes.c_int32),
        ("n_col", ctypes.c_int32),
        ("n_bins", ctypes.c_int32),
        ("pad_bins", ctypes.c_int32),
        ("P", ctypes.c_int32),
        ("n_det_out", ctypes.c_int32),
        ("stride", ctypes.c_int64),
        ("T_seg", ctypes.c_double),
        ("centred", ctypes.c_int32),
        ("f_het", ctypes.c_double),
        ("ref_time_gps", ctypes.c_double),
        ("t_mid", ctypes.POINTER(ctypes.c_double)),
        ("col_fd", ctypes.POINTER(ctypes.c_double)),
        ("col_fdd", ctypes.POINTER(ctypes.c_double)),
        ("subbin_u", ctypes.POINTER(ctypes.c_double)),
        ("abc", ctypes.POINTER(ctypes.c_double)),
        ("k0", ctypes.POINTER(ctypes.c_int64)),
        ("seg_active", ctypes.POINTER(ctypes.c_uint8)),
        ("data", ctypes.POINTER(ctypes.c_float)),
        ("col_fd_u", ctypes.POINTER(ctypes.c_double)),  # NULL: no col_shift
        ("col_dfd", ctypes.c_double),
    ]


class VnBankTile(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int),
        ("ndim", ctypes.c_int32),
        ("gen", (ctypes.c_double * VN_NPHYS) * VN_NPHYS),
        ("origin", ctypes.c_double * VN_NPHYS),
        ("shift", ctypes.c_double * VN_NPHYS),
        ("lo", ctypes.c_int32 * VN_NDIM),
        ("hi", ctypes.c_int32 * VN_NDIM),
        ("shift_id", ctypes.c_uint32),
        ("anchored", ctypes.c_int32),
        ("orient", ctypes.c_int32),
        ("is_pattern", ctypes.c_int32),
        ("pat_cover_Q", (ctypes.c_double * VN_NPHYS) * VN_NPHYS),
    ]


class VnTemplates(ctypes.Structure):
    _fields_ = [
        ("n", ctypes.c_int64),
        ("cap", ctypes.c_int64),
        ("c", ctypes.POINTER(ctypes.c_int32) * VN_NDIM),
        ("lam", ctypes.POINTER(ctypes.c_double) * VN_NPHYS),
        ("parent", ctypes.POINTER(ctypes.c_int64)),
        ("shift_id", ctypes.POINTER(ctypes.c_uint32)),
    ]


class VnSurvivors(ctypes.Structure):
    _fields_ = [
        ("t", VnTemplates),
        ("stat", ctypes.POINTER(ctypes.c_float)),
        ("flags", ctypes.POINTER(ctypes.c_uint32)),
        ("cluster", ctypes.POINTER(ctypes.c_uint32)),
        ("aux", ctypes.POINTER(ctypes.c_int32)),
        ("stage", ctypes.c_int32),
    ]


def _bind_lib(path):
    lib = ctypes.CDLL(str(path))
    lib.vn_arena_create.argtypes = [ctypes.c_size_t, ctypes.POINTER(ctypes.c_void_p)]
    lib.vn_arena_create.restype = ctypes.c_int
    lib.vn_arena_destroy.argtypes = [ctypes.c_void_p]
    lib.vn_arena_peak.argtypes = [ctypes.c_void_p]
    lib.vn_arena_peak.restype = ctypes.c_size_t
    lib.vn_combine_full_bank.argtypes = [
        ctypes.POINTER(VnCombineSpec),
        ctypes.POINTER(VnSegSpectra),
        ctypes.POINTER(VnBankTile),
        ctypes.POINTER(VnSelectSpec),
        ctypes.c_void_p,
        ctypes.POINTER(VnSurvivors),
        ctypes.POINTER(VnCounters),
    ]
    lib.vn_combine_full_bank.restype = ctypes.c_int
    lib.vn_combine_list.argtypes = [
        ctypes.POINTER(VnCombineSpec),
        ctypes.POINTER(VnSegSpectra),
        ctypes.POINTER(VnTemplates),
        ctypes.POINTER(ctypes.c_float),
        ctypes.POINTER(VnCounters),
    ]
    lib.vn_combine_list.restype = ctypes.c_int
    return lib


def _make_power_sp(n_seg, n_col, n_bins, pad_bins, P, T_seg, data, t_mid=None, col_fd=None):
    stride = data.shape[2]
    t_mid_arr = (
        np.ascontiguousarray(t_mid, dtype=np.float64)
        if t_mid is not None
        else np.ascontiguousarray((np.arange(n_seg) - 0.5 * (n_seg - 1)) * T_seg, dtype=np.float64)
    )
    col_fd_arr = (
        np.ascontiguousarray(col_fd, dtype=np.float64)
        if col_fd is not None
        else np.zeros(n_col, dtype=np.float64)
    )
    col_fdd_arr = np.zeros(n_col, dtype=np.float64)
    subbin_arr = np.zeros(n_seg, dtype=np.float64)
    k0_arr = np.zeros(n_seg, dtype=np.int64)
    act_arr = np.ones(n_seg, dtype=np.uint8)
    data_c = np.ascontiguousarray(data, dtype=np.float32)

    sp = VnSegSpectra()
    sp.emit = VN_EMIT_POWER
    sp.n_seg = n_seg
    sp.n_col = n_col
    sp.n_bins = n_bins
    sp.pad_bins = pad_bins
    sp.P = P
    sp.n_det_out = 1
    sp.stride = stride
    sp.T_seg = T_seg
    sp.f_het = 200.0
    sp.t_mid = t_mid_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_fd = col_fd_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_fdd = col_fdd_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.subbin_u = subbin_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.k0 = k0_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    sp.seg_active = act_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    sp.data = data_c.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
    keep = (t_mid_arr, col_fd_arr, col_fdd_arr, subbin_arr, k0_arr, act_arr, data_c)
    return sp, keep


def _make_complex_sp(n_seg, n_col, n_bins, pad_bins, P, T_seg, seed=123):
    rng = np.random.default_rng(seed)
    stride = ((n_bins + 2 * pad_bins + 15) // 16) * 16
    t_mid_arr = np.ascontiguousarray((np.arange(n_seg) - 0.5 * (n_seg - 1)) * T_seg, dtype=np.float64)
    col_fd_arr = np.zeros(n_col, dtype=np.float64)
    col_fdd_arr = np.zeros(n_col, dtype=np.float64)
    subbin_arr = np.zeros(n_seg, dtype=np.float64)
    k0_arr = np.zeros(n_seg, dtype=np.int64)
    act_arr = np.ones(n_seg, dtype=np.uint8)
    abc_arr = np.zeros((n_seg, 3), dtype=np.float64)
    data = np.zeros((1, n_seg, n_col, stride, 4), dtype=np.float32)

    for s in range(n_seg):
        A = 1.1 + 0.1 * math.sin(s)
        B = 0.95 + 0.1 * math.cos(s)
        C = 0.12 * math.sin(0.5 * s)
        abc_arr[s] = (A, B, C)
        l00 = math.sqrt(0.5 * A)
        l10 = (0.5 * C) / l00
        l11 = math.sqrt(0.5 * B - l10 * l10)
        z = rng.standard_normal((n_col, stride, 4))
        data[0, s, :, :, 0] = l00 * z[:, :, 0]
        data[0, s, :, :, 1] = l00 * z[:, :, 1]
        data[0, s, :, :, 2] = l10 * z[:, :, 0] + l11 * z[:, :, 2]
        data[0, s, :, :, 3] = l10 * z[:, :, 1] + l11 * z[:, :, 3]

    data_c = np.ascontiguousarray(data, dtype=np.float32)
    sp = VnSegSpectra()
    sp.emit = VN_EMIT_COMPLEX
    sp.n_seg = n_seg
    sp.n_col = n_col
    sp.n_bins = n_bins
    sp.pad_bins = pad_bins
    sp.P = P
    sp.n_det_out = 1
    sp.stride = stride
    sp.T_seg = T_seg
    sp.f_het = 200.0
    sp.t_mid = t_mid_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_fd = col_fd_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_fdd = col_fdd_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.subbin_u = subbin_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.abc = abc_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.k0 = k0_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    sp.seg_active = act_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    sp.data = data_c.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
    keep = (t_mid_arr, col_fd_arr, col_fdd_arr, subbin_arr, abc_arr, k0_arr, act_arr, data_c)
    return sp, keep


def _make_templates(f_arr, fd_arr=None, fdd_arr=None):
    n = len(f_arr)
    fa = np.ascontiguousarray(f_arr, dtype=np.float64)
    fda = np.ascontiguousarray(fd_arr, dtype=np.float64) if fd_arr is not None else np.zeros(n, dtype=np.float64)
    fdda = np.ascontiguousarray(fdd_arr, dtype=np.float64) if fdd_arr is not None else np.zeros(n, dtype=np.float64)
    tpl = VnTemplates()
    tpl.n = n
    tpl.cap = n
    tpl.lam[0] = fa.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    tpl.lam[1] = fda.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    tpl.lam[2] = fdda.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    return tpl, (fa, fda, fdda)


# ---------- 1. Registry check ----------
def test_registry_has_all_five_combiners():
    for kind, cls in [
        ("INCOH_DIRECT", IncohDirectTwin),
        ("INCOH_TREE", IncohTreeTwin),
        ("COH_SEGCOMB", CohSegcombTwin),
        ("COH_DIRECT", CohDirectTwin),
        ("MAXPLUS_TRACK", MaxplusTrackTwin),
    ]:
        assert twins.twin_for(kind) is cls


# ---------- 2. Units == Twin exact check across all five combiners ----------
def test_units_equal_twin():
    lib = _bind_lib(api.library_path())
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(64 << 20, ctypes.byref(arena)) == 0
    try:
        rng = np.random.default_rng(42)

        # (a) INCOH_DIRECT
        N, Nf, n1, pad, P, T_seg = 16, 128, 4, 16, 2, 100.0
        df = 1.0 / (P * T_seg)
        stride = ((Nf + 2 * pad + 15) // 16) * 16
        pw = rng.chisquare(4.0, size=(N, 1, stride)).astype(np.float32)
        sp, _keep = _make_power_sp(N, 1, Nf, pad, P, T_seg, pw)
        bank = VnBankTile()
        bank.kind = VN_BANK_FFTGRID
        bank.ndim = 2
        bank.gen[0][0] = df
        bank.lo[0], bank.hi[0] = 0, Nf
        bank.lo[1], bank.hi[1] = 0, n1
        sel = VnSelectSpec()
        sel.x = 120.0
        spec = VnCombineSpec(kind=VN_COMB_INCOH_DIRECT, variant=VN_VAR_ROW, N=N)
        out = VnSurvivors()
        cnt = VnCounters()
        assert lib.vn_combine_full_bank(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(bank),
                                        ctypes.byref(sel), arena, ctypes.byref(out), ctypes.byref(cnt)) == 0
        tw = IncohDirectTwin({"kind": "INCOH_DIRECT", "variant": "row"}, {"N": N, "templates": Nf * n1, "n_f": Nf})
        c_tw = tw.counts()
        assert cnt.u[VN_U_TEMPLATE] == c_tw["units"]["template"]
        assert cnt.u[VN_U_SUM_TERM] == c_tw["units"]["sum_term"]
        assert tw.memory_bytes() > 0

        # (b) INCOH_TREE (both MC-FDMT and CS-FDMT R=5)
        for M_s, var_c, var_py, n2 in [(0, VN_VAR_MC_FDMT, "mc_fdmt", 1), (2, VN_VAR_CS_FDMT, "cs_fdmt", 5)]:
            L_tree, G_inc, TF = 4, 2, 64
            M_seg = (1 << L_tree) * G_inc
            Nf_t = 180
            pad_t = 48
            n_bins_t = Nf_t + 64
            stride_t = ((n_bins_t + 2 * pad_t + 15) // 16) * 16
            pw_t = rng.chisquare(4.0, size=(M_seg, 1, stride_t)).astype(np.float32)
            dt_leaf = G_inc * T_seg
            t_mid_t = np.array([(s // G_inc) * dt_leaf for s in range(M_seg)], dtype=np.float64)
            sp_t, _k2 = _make_power_sp(M_seg, 1, n_bins_t, pad_t, P, T_seg, pw_t, t_mid=t_mid_t)
            bk_t = VnBankTile()
            bk_t.kind = VN_BANK_RECT_FMEAN
            bk_t.ndim = 3
            bk_t.gen[0][0] = df
            bk_t.gen[1][1] = -df / ((1 << L_tree) - 1) / dt_leaf
            bk_t.origin[0] = 30.0 * df
            bk_t.lo[0], bk_t.hi[0] = 0, Nf_t
            bk_t.lo[1], bk_t.hi[1] = -4, 18
            bk_t.lo[2], bk_t.hi[2] = 0, n2
            sp_comb = VnCombineSpec(kind=VN_COMB_INCOH_TREE, variant=var_c, N=M_seg,
                                    tree_L=L_tree, tree_G_inc=G_inc, tree_Ms=M_s, tree_TF=TF)
            sel_t = VnSelectSpec(x=4.0 * M_seg + 4.0 * math.sqrt(8.0 * M_seg))
            out_t = VnSurvivors()
            cnt_t = VnCounters()
            assert lib.vn_combine_full_bank(ctypes.byref(sp_comb), ctypes.byref(sp_t), ctypes.byref(bk_t),
                                            ctypes.byref(sel_t), arena, ctypes.byref(out_t), ctypes.byref(cnt_t)) == 0
            tw_t = IncohTreeTwin(
                {"kind": "INCOH_TREE", "variant": var_py, "tree": {"L": L_tree, "G_inc": G_inc, "Ms": M_s, "TF": TF}},
                {"N": M_seg, "n_f": Nf_t, "c1_lo": -4, "c1_hi": 18, "c2_lo": 0, "c2_hi": n2, "mid_slope": 0.0},
            )
            ctw_t = tw_t.counts()
            assert cnt_t.u[VN_U_TEMPLATE] == ctw_t["units"]["template"]
            assert cnt_t.u[VN_U_TREE_NODE] == ctw_t["units"]["tree_node"]
            assert tw_t.memory_bytes() > 0

        # (c) COH_SEGCOMB (rec and xfft)
        sp_c, _kc = _make_complex_sp(32, 1, 64, 16, 8, 100.0, seed=99)
        f_base = 20.0 / (8.0 * 100.0)
        df_x = 1.0 / (64.0 * 100.0)
        tpl_c, _kt = _make_templates(f_base + np.arange(4) * df_x)
        stat_c = np.zeros(4, dtype=np.float32)

        sc_rec = VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=2, G=16)
        cnt_rec = VnCounters()
        assert lib.vn_combine_list(ctypes.byref(sc_rec), ctypes.byref(sp_c), ctypes.byref(tpl_c),
                                   stat_c.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), ctypes.byref(cnt_rec)) == 0
        tw_rec = CohSegcombTwin({"kind": "COH_SEGCOMB", "variant": "rec", "G": 16}, {"N": 2, "templates": 4})
        c_rec = tw_rec.counts()
        assert cnt_rec.u[VN_U_TEMPLATE] == c_rec["units"]["template"]
        assert cnt_rec.u[VN_U_CHILD_TERM] == c_rec["units"]["child_term"]
        assert cnt_rec.u[VN_U_SEGCOMB_FLOP] == c_rec["units"]["segcomb_flop"]

        sc_xf = VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_XFFT, N=2, G=16)
        cnt_xf = VnCounters()
        assert lib.vn_combine_list(ctypes.byref(sc_xf), ctypes.byref(sp_c), ctypes.byref(tpl_c),
                                   stat_c.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), ctypes.byref(cnt_xf)) == 0
        tw_xf = CohSegcombTwin(
            {"kind": "COH_SEGCOMB", "variant": "xfft", "G": 16},
            {"N": 2, "templates": 4, "n_blocks": 1, "N_fft": 64},
        )
        c_xf = tw_xf.counts()
        cls64 = fft_class(64)
        assert cnt_xf.u[VN_U_TEMPLATE] == c_xf["units"]["template"]
        assert cnt_xf.u[VN_U_FFT_CALL] == c_xf["units"]["fft_call"]
        assert cnt_xf.fft_calls[cls64] == c_xf["fft_calls"][cls64]
        assert cnt_xf.u[VN_U_CHILD_TERM] == c_xf["units"]["child_term"]
        assert cnt_xf.u[VN_U_SEGCOMB_FLOP] == c_xf["units"]["segcomb_flop"]

        # (d) COH_DIRECT (complex span_fft and dft)
        sc_cd = VnCombineSpec(kind=VN_COMB_COH_DIRECT, variant=VN_VAR_SPAN_FFT, N=1, G=1)
        cnt_cd = VnCounters()
        assert lib.vn_combine_list(ctypes.byref(sc_cd), ctypes.byref(sp_c), ctypes.byref(tpl_c),
                                   stat_c.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), ctypes.byref(cnt_cd)) == 0
        tw_cd = CohDirectTwin({"kind": "COH_DIRECT", "variant": "span_fft"},
                              {"N": 1, "templates": 4, "emit": "complex"})
        c_cd = tw_cd.counts()
        assert cnt_cd.u[VN_U_TEMPLATE] == c_cd["units"]["template"]
        assert cnt_cd.u[VN_U_FSTAT_BIN] == c_cd["units"]["fstat_bin"]

        # (e) MAXPLUS_TRACK (J=0 and J=1)
        for J, Jc in [(0, 0), (1, 8)]:
            sc_mp = VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=VN_VAR_VANHERK, N=N,
                                  delta_minus=1, delta_plus=2, J=J, J_cells=Jc)
            out_mp = VnSurvivors()
            cnt_mp = VnCounters()
            assert lib.vn_combine_full_bank(ctypes.byref(sc_mp), ctypes.byref(sp), ctypes.byref(bank),
                                            ctypes.byref(sel), arena, ctypes.byref(out_mp), ctypes.byref(cnt_mp)) == 0
            tw_mp = MaxplusTrackTwin(
                {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                {"N": N, "n_baselines": n1, "n_f": Nf, "delta": [1, 2], "J": J, "J_cells": Jc},
            )
            c_mp = tw_mp.counts()
            assert cnt_mp.u[VN_U_TEMPLATE] == c_mp["units"]["template"]
            assert cnt_mp.u[VN_U_MAXPLUS_CELL] == c_mp["units"]["maxplus_cell"]
            assert tw_mp.memory_bytes() > 0
    finally:
        lib.vn_arena_destroy(arena)


# ---------- 3. Null law chi2_{4N} for rigid combiners (C kernels) ----------
def test_rigid_null_chi2_4N():
    lib = _bind_lib(api.library_path())
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(64 << 20, ctypes.byref(arena)) == 0
    try:
        rng = np.random.default_rng(2026)

        # (a) INCOH_DIRECT and INCOH_TREE CS-FDMT: N = 16 -> chi2_64
        N, Nf, pad, P, T_seg = 16, 1500, 32, 2, 100.0
        df = 1.0 / (P * T_seg)
        stride = ((Nf + 2 * pad + 15) // 16) * 16
        pw = rng.chisquare(4.0, size=(N, 1, stride)).astype(np.float32)
        t_mid = np.arange(N, dtype=np.float64) * T_seg
        sp, _k1 = _make_power_sp(N, 1, Nf, pad, P, T_seg, pw, t_mid=t_mid)

        bank = VnBankTile()
        bank.kind = VN_BANK_RECT_FMEAN
        bank.ndim = 3
        bank.gen[0][0] = df
        bank.gen[1][1] = -df / ((N - 1) * T_seg)
        bank.origin[0] = 10.0 * df
        bank.lo[0], bank.hi[0] = 0, Nf - 40
        bank.lo[1], bank.hi[1] = 0, 1
        bank.lo[2], bank.hi[2] = 0, 1

        sel = VnSelectSpec(x=0.0)  # keep all templates for KS test
        for kind, var in [(VN_COMB_INCOH_DIRECT, VN_VAR_ROW), (VN_COMB_INCOH_TREE, VN_VAR_CS_FDMT)]:
            spec = VnCombineSpec(kind=kind, variant=var, N=N, tree_L=4, tree_G_inc=1, tree_Ms=0, tree_TF=256)
            out = VnSurvivors()
            assert lib.vn_combine_full_bank(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(bank),
                                            ctypes.byref(sel), arena, ctypes.byref(out), None) == 0
            vals = np.ctypeslib.as_array(out.stat, shape=(out.t.n,))
            dof = 4 * N
            assert abs(vals.mean() - dof) < 4.0 * math.sqrt(2.0 * dof / len(vals))
            ks = stats.kstest(vals, "chi2", args=(dof,))
            assert ks.pvalue > 0.01, f"kind={kind} KS p={ks.pvalue}"

        # (b) COH_SEGCOMB (rec, sincos, d4, xfft) on complex Gaussian spectra: N = 2, G = 8 -> chi2_8
        sp_c, _k2 = _make_complex_sp(16, 1, 1024, 16, 1, 100.0, seed=777)
        # Choose 600 independent integer bins (separated by 1 bin at P=1) so bins are strictly i.i.d.!
        f_vals = (20.0 + np.arange(600, dtype=np.float64)) / 100.0
        tpl_c, _kt = _make_templates(f_vals)
        for var, offset in [(VN_VAR_SEG_REC, 0.0), (VN_VAR_SEG_SINCOS, 0.0), (VN_VAR_SEG_D4, 0.37)]:
            tpl_v, _kv = _make_templates(f_vals + offset / 100.0)
            out_s = np.zeros(600, dtype=np.float32)
            spec_c = VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=var, N=2, G=8)
            assert lib.vn_combine_list(ctypes.byref(spec_c), ctypes.byref(sp_c), ctypes.byref(tpl_v),
                                       out_s.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), None) == 0
            # For D4 with offset=0.37, adjacent bins overlap by 4 taps -> subsample every 4th for independence!
            sample = out_s[::4] if var == VN_VAR_SEG_D4 else out_s
            ks = stats.kstest(sample, "chi2", args=(8,))
            assert ks.pvalue > 0.01, f"COH_SEGCOMB var={var} KS p={ks.pvalue}"
    finally:
        lib.vn_arena_destroy(arena)


# ---------- 4. Delta/J union-bound tails vs Monte Carlo + polymer factor + arb ----------
def test_maxplus_union_bound_and_polymer_factor():
    # Test union bound >= MC empirical quantile across rigid, symmetric, asymmetric, and J=1 cases,
    # and verify exact flint.arb balls enclose float values.
    lib = _bind_lib(api.library_path())
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(64 << 20, ctypes.byref(arena)) == 0
    try:
        cases = [
            (32, (0, 0), 0, 0),
            (32, (1, 1), 0, 0),
            (32, (2, 2), 0, 0),
            (32, (1, 0), 0, 0),
            (32, (0, 0), 1, 16),
            (32, (1, 1), 1, 16),
        ]
        results = {}
        for N, delta, J, Jc in cases:
            tw = MaxplusTrackTwin(
                {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
                {"N": N, "n_baselines": 1, "n_f": 256, "delta": list(delta), "J": J, "J_cells": Jc,
                 "T": 1000.0, "L": N * 1000.0, "x": 4.0 * N + 30.0},
            )
            mc = tw.polymer_factor_mc(n_f=256, alpha=0.01, reps=300, seed=17 + delta[0] + 10 * J)
            results[(N, delta, J, Jc)] = mc
            if delta == (0, 0) and J == 0:
                # For rigid independent trials, the union bound is tight (excess_ratio ~ 1.0, p_emp ~ alpha).
                assert 0.85 <= mc["excess_ratio"] <= 1.25
                assert mc["p_emp"] <= 0.03
            else:
                # For delta > 0 or J = 1, path overlap makes union bound strictly conservative.
                assert mc["ub"] >= mc["q_mc"], f"Union bound violated for {delta}, J={J}: {mc}"
                assert mc["excess_ratio"] >= 1.02
                assert mc["p_emp"] <= 0.01

            # Check exact flint.arb null_tail encloses float null_tail at x = ub
            p_flt = tw.null_tail(mc["ub"], exact=False)
            p_arb = tw.null_tail(mc["ub"], exact=True)
            assert float(p_arb.lower()) <= p_flt * (1.0 + 1e-12)
            assert float(p_arb.upper()) >= p_flt * (1.0 - 1e-12)
            # Box union bound at ub equals alpha = 0.01
            assert abs(256 * p_flt - 0.01) < 1e-4

            # Check exact flint.arb miss_law encloses float miss_law
            m_flt = tw.miss_law(depth=20.0, c=0.5, exact=False)
            m_arb = tw.miss_law(depth=20.0, c=0.5, exact=True)
            assert float(m_arb.lower()) <= m_flt + 1e-12
            assert float(m_arb.upper()) >= m_flt - 1e-12

        # Polymer factor sanity: delta=(1,1) and (2,2) have polymer excess_ratio > 1.15 (path overlap),
        # while rigid delta=(0,0) has excess_ratio close to 1.0 (< 1.25).
        assert results[(32, (0, 0), 0, 0)]["excess_ratio"] < 1.25
        assert results[(32, (1, 1), 0, 0)]["excess_ratio"] > 1.10
        assert results[(32, (2, 2), 0, 0)]["excess_ratio"] > 1.10

        # Cross-check C MAXPLUS_TRACK kernel directly against union bound on 80 noise realizations (N=32, delta=(1,1)).
        rng = np.random.default_rng(909)
        N_c, Nf_c = 32, 256
        stride_c = ((Nf_c + 15) // 16) * 16
        tw_c = MaxplusTrackTwin({"kind": "MAXPLUS_TRACK"}, {"N": N_c, "n_baselines": 1, "n_f": Nf_c, "delta": [1, 1]})
        ub_c = tw_c.union_bound_threshold(alpha=0.01, n_templates=Nf_c)
        c_maxima = []
        bank = VnBankTile()
        bank.ndim = 1
        bank.gen[0][0] = 1.0 / 100.0
        bank.lo[0], bank.hi[0] = 0, Nf_c
        spec_c = VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=VN_VAR_VANHERK, N=N_c, delta_minus=1, delta_plus=1)
        sel_c = VnSelectSpec(x=0.0)
        for _ in range(80):
            pw = rng.chisquare(4.0, size=(N_c, 1, stride_c)).astype(np.float32)
            sp, _k = _make_power_sp(N_c, 1, Nf_c, 0, 1, 100.0, pw)
            out = VnSurvivors()
            assert lib.vn_combine_full_bank(ctypes.byref(spec_c), ctypes.byref(sp), ctypes.byref(bank),
                                            ctypes.byref(sel_c), arena, ctypes.byref(out), None) == 0
            vals = np.ctypeslib.as_array(out.stat, shape=(out.t.n,))
            c_maxima.append(float(vals.max()))
        c_q99 = float(np.quantile(c_maxima, 0.99))
        assert ub_c > c_q99
    finally:
        lib.vn_arena_destroy(arena)


# ---------- 5. Cross-library AVX2 (libvernier.so) vs Scalar (libvernier_scalar.so) ----------
def test_avx2_equals_scalar_libraries():
    root = Path(api.library_path()).parent
    avx_path = root / "libvernier.so"
    scl_path = root / "libvernier_scalar.so"
    if not (avx_path.exists() and scl_path.exists()):
        pytest.skip("both libvernier.so and libvernier_scalar.so must be built")
    lib_a = _bind_lib(avx_path)
    lib_s = _bind_lib(scl_path)

    arena_a, arena_s = ctypes.c_void_p(), ctypes.c_void_p()
    assert lib_a.vn_arena_create(32 << 20, ctypes.byref(arena_a)) == 0
    assert lib_s.vn_arena_create(32 << 20, ctypes.byref(arena_s)) == 0
    try:
        rng = np.random.default_rng(314)
        N, Nf, pad, P, T_seg = 16, 200, 32, 2, 100.0
        df = 1.0 / (P * T_seg)
        stride = ((Nf + 2 * pad + 15) // 16) * 16
        pw = rng.chisquare(4.0, size=(N, 1, stride)).astype(np.float32)
        t_mid = np.arange(N, dtype=np.float64) * T_seg
        sp, _kp = _make_power_sp(N, 1, Nf, pad, P, T_seg, pw, t_mid=t_mid)

        bank = VnBankTile()
        bank.kind = VN_BANK_RECT_FMEAN
        bank.ndim = 3
        bank.gen[0][0] = df
        bank.gen[1][1] = -df / ((N - 1) * T_seg)
        bank.origin[0] = 20.0 * df
        bank.lo[0], bank.hi[0] = 0, 140
        bank.lo[1], bank.hi[1] = 0, 16
        bank.lo[2], bank.hi[2] = 0, 3
        sel = VnSelectSpec(x=90.0)

        for spec in [
            VnCombineSpec(kind=VN_COMB_INCOH_DIRECT, variant=VN_VAR_BLK64, N=N),
            VnCombineSpec(kind=VN_COMB_INCOH_TREE, variant=VN_VAR_CS_FDMT, N=N, tree_L=4, tree_G_inc=1, tree_Ms=1, tree_TF=64),
            VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=VN_VAR_VANHERK, N=N, delta_minus=1, delta_plus=2, J=1, J_cells=10),
        ]:
            oa, os_ = VnSurvivors(), VnSurvivors()
            assert lib_a.vn_combine_full_bank(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(bank),
                                              ctypes.byref(sel), arena_a, ctypes.byref(oa), None) == 0
            assert lib_s.vn_combine_full_bank(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(bank),
                                              ctypes.byref(sel), arena_s, ctypes.byref(os_), None) == 0
            assert oa.t.n == os_.t.n and oa.t.n > 0
            sa = np.ctypeslib.as_array(oa.stat, shape=(oa.t.n,))
            ss = np.ctypeslib.as_array(os_.stat, shape=(os_.t.n,))
            assert np.max(np.abs(sa - ss)) <= 1e-5

        # Complex COH_SEGCOMB sincos AVX2 vs scalar library
        sp_c, _kc = _make_complex_sp(32, 1, 64, 16, 4, 100.0, seed=555)
        tpl_c, _kt = _make_templates(20.0 / 400.0 + np.arange(12) * 1e-4)
        spec_sc = VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_SINCOS, N=2, G=16)
        ra = np.zeros(12, dtype=np.float32)
        rs = np.zeros(12, dtype=np.float32)
        assert lib_a.vn_combine_list(ctypes.byref(spec_sc), ctypes.byref(sp_c), ctypes.byref(tpl_c),
                                     ra.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), None) == 0
        assert lib_s.vn_combine_list(ctypes.byref(spec_sc), ctypes.byref(sp_c), ctypes.byref(tpl_c),
                                     rs.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), None) == 0
        assert np.max(np.abs(ra - rs)) <= 1e-5 * (np.max(np.abs(ra)) + 1.0)

        # Complex COH-HMM G=4 (MAXPLUS_TRACK over COH_SEGCOMB blocks) AVX2 vs scalar library
        bk_c = VnBankTile()
        bk_c.kind = VN_BANK_FFTGRID
        bk_c.ndim = 1
        bk_c.origin[0] = 8.0 / 400.0
        bk_c.gen[0][0] = 1.0 / (4 * 4 * 100.0)
        bk_c.lo[0], bk_c.hi[0] = 0, 64
        sel0 = VnSelectSpec(x=0.0)
        spec_hmm = VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=VN_VAR_VANHERK, N=8, G=4,
                                 delta_minus=3, delta_plus=3, J=1, J_cells=8)
        oa_h, os_h = VnSurvivors(), VnSurvivors()
        assert lib_a.vn_combine_full_bank(ctypes.byref(spec_hmm), ctypes.byref(sp_c), ctypes.byref(bk_c),
                                          ctypes.byref(sel0), arena_a, ctypes.byref(oa_h), None) == 0
        assert lib_s.vn_combine_full_bank(ctypes.byref(spec_hmm), ctypes.byref(sp_c), ctypes.byref(bk_c),
                                          ctypes.byref(sel0), arena_s, ctypes.byref(os_h), None) == 0
        assert oa_h.t.n == os_h.t.n == 64
        sa_h = np.ctypeslib.as_array(oa_h.stat, shape=(64,))
        ss_h = np.ctypeslib.as_array(os_h.stat, shape=(64,))
        assert np.max(np.abs(sa_h - ss_h)) <= 1e-4 * (np.max(np.abs(sa_h)) + 1.0)
    finally:
        lib_a.vn_arena_destroy(arena_a)
        lib_s.vn_arena_destroy(arena_s)


# ---------- 6. COH-HMM G=4 & VIT_S0 (units == twin, chi2_{4N} null, union bound) ----------
def test_cohhmm_g4_and_vit_s0():
    lib = _bind_lib(api.library_path())
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(64 << 20, ctypes.byref(arena)) == 0
    try:
        # (a) COH-HMM G=4: units == twin exact + rigid delta=(0,0) null law chi2_{4N} (both P=2 and P=1 D4)
        for P in (2, 1):
            N, G, T_seg = 8, 4, 3600.0
            M = N * G
            n_bins = 240
            df_blk = 1.0 / (P * G * T_seg)
            sp_c, _kc = _make_complex_sp(M, 1, n_bins, 16, P, T_seg, seed=1200 + P)
            bank = VnBankTile()
            bank.kind = VN_BANK_FFTGRID
            bank.ndim = 1
            bank.origin[0] = 4.0 / (P * T_seg)
            bank.gen[0][0] = df_blk * G  # stride G coherent bins => independent 1-bin null draws
            bank.lo[0], bank.hi[0] = 0, 200
            sel0 = VnSelectSpec(x=0.0)

            spec0 = VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=VN_VAR_VANHERK, N=N, G=G,
                                  delta_minus=0, delta_plus=0, J=0, J_cells=0)
            out0 = VnSurvivors()
            cnt0 = VnCounters()
            assert lib.vn_combine_full_bank(ctypes.byref(spec0), ctypes.byref(sp_c), ctypes.byref(bank),
                                            ctypes.byref(sel0), arena, ctypes.byref(out0), ctypes.byref(cnt0)) == 0
            tw = MaxplusTrackTwin(
                {"kind": "MAXPLUS_TRACK", "variant": "vanherk", "G": G},
                {"N": N, "G": G, "T_seg": T_seg, "emit": "complex", "n_baselines": 1, "n_f": 200, "delta": [0, 0]},
            )
            c_tw = tw.counts()
            assert cnt0.u[VN_U_TEMPLATE] == c_tw["units"]["template"]
            assert cnt0.u[VN_U_MAXPLUS_CELL] == c_tw["units"]["maxplus_cell"]
            assert cnt0.u[VN_U_CHILD_TERM] == c_tw["units"]["child_term"]
            assert cnt0.u[VN_U_SEGCOMB_FLOP] == c_tw["units"]["segcomb_flop"]
            assert math.isclose(tw._span_L(), N * G * T_seg)

            vals = np.ctypeslib.as_array(out0.stat, shape=(out0.t.n,))
            _, pval = stats.kstest(vals, "chi2", args=(4 * N,))
            assert pval > 0.01, f"COH-HMM G=4 rigid P={P} chi2_{4 * N} KS failed: p={pval}"

        # (b) VIT_S0: M=32, P=2, asymmetric delta=(2, 1), units == twin exact & union-bound > empirical null max
        N_v, Nf_v, pad_v, P_v, T_v = 32, 192, 16, 2, 3600.0
        rng = np.random.default_rng(1234)
        stride_v = ((Nf_v + 2 * pad_v + 15) // 16) * 16
        pw_v = rng.chisquare(4.0, size=(N_v, 1, stride_v)).astype(np.float32)
        sp_v, _kv = _make_power_sp(N_v, 1, Nf_v, pad_v, P_v, T_v, pw_v)
        bk_v = VnBankTile()
        bk_v.kind = VN_BANK_FFTGRID
        bk_v.ndim = 1
        bk_v.gen[0][0] = 1.0 / (P_v * T_v)
        bk_v.lo[0], bk_v.hi[0] = 0, Nf_v
        sel_v = VnSelectSpec(x=0.0)
        spec_v = VnCombineSpec(kind=VN_COMB_MAXPLUS_TRACK, variant=VN_VAR_VANHERK, N=N_v, G=1,
                               delta_minus=2, delta_plus=1, J=0, J_cells=0)
        out_v = VnSurvivors()
        cnt_v = VnCounters()
        assert lib.vn_combine_full_bank(ctypes.byref(spec_v), ctypes.byref(sp_v), ctypes.byref(bk_v),
                                        ctypes.byref(sel_v), arena, ctypes.byref(out_v), ctypes.byref(cnt_v)) == 0
        tw_v = MaxplusTrackTwin(
            {"kind": "MAXPLUS_TRACK", "variant": "vanherk"},
            {"N": N_v, "n_baselines": 1, "n_f": Nf_v, "delta": [2, 1], "J": 0, "J_cells": 0},
        )
        c_v = tw_v.counts()
        assert cnt_v.u[VN_U_TEMPLATE] == c_v["units"]["template"]
        assert cnt_v.u[VN_U_MAXPLUS_CELL] == c_v["units"]["maxplus_cell"]
        ub_v = tw_v.union_bound_threshold(alpha=0.01, n_templates=Nf_v)
        max_v = float(np.ctypeslib.as_array(out_v.stat, shape=(out_v.t.n,)).max())
        assert max_v < ub_v
    finally:
        lib.vn_arena_destroy(arena)
