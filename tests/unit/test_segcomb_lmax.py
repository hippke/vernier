# SPDX-License-Identifier: GPL-3.0-or-later
"""COH_SEGCOMB combine.stat = "lmax2" (largest eigenvalue of the whitened 2x2 (Fa, Fb) matrix summed over
blocks). Checks: the AVX2 class-grouped leaves (G = 2, 3, 4, N; multi-column spectra) and the fftgrid strip path
(n_col = 1, G >= 4) agree with the fp64 scalar reference (impl 1); one block gives lmax2 = 2F; 2F/2 <= lmax2 <= 2F;
stat = 0 is the 2F kernel unchanged."""
import ctypes
import math
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_combine import (  # noqa: E402
    VN_COMB_COH_SEGCOMB, VN_EMIT_COMPLEX, VN_VAR_SEG_REC, VnCombineSpec, VnSegSpectra, _bind_lib, _make_templates)

from vernier import api  # noqa: E402


def _sp(n_seg, n_col, n_bins, pad, P, T_seg, dfd, seed):
    rng = np.random.default_rng(seed)
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    t_mid = np.ascontiguousarray((np.arange(n_seg) - 0.5 * (n_seg - 1)) * T_seg, dtype=np.float64)
    col_fd = np.ascontiguousarray((np.arange(n_col) - 0.5 * (n_col - 1)) * dfd, dtype=np.float64)
    col_fdd = np.zeros(n_col)
    sub = np.zeros(n_seg)
    k0 = np.zeros(n_seg, dtype=np.int64)
    act = np.ones(n_seg, dtype=np.uint8)
    abc = np.zeros((n_seg, 3))
    data = np.zeros((1, n_seg, n_col, stride, 4), dtype=np.float32)
    for s in range(n_seg):
        A, B, C = 1.1 + 0.3 * math.sin(0.7 * s), 0.9 + 0.25 * math.cos(1.3 * s), 0.3 * math.sin(0.5 * s)
        abc[s] = (A, B, C)
        l00 = math.sqrt(0.5 * A)
        l10 = (0.5 * C) / l00
        l11 = math.sqrt(0.5 * B - l10 * l10)
        z = rng.standard_normal((n_col, stride, 4))
        data[0, s, :, :, 0] = l00 * z[:, :, 0]
        data[0, s, :, :, 1] = l00 * z[:, :, 1]
        data[0, s, :, :, 2] = l10 * z[:, :, 0] + l11 * z[:, :, 2]
        data[0, s, :, :, 3] = l10 * z[:, :, 1] + l11 * z[:, :, 3]
    sp = VnSegSpectra()
    sp.emit, sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = VN_EMIT_COMPLEX, n_seg, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    keep = [t_mid, col_fd, col_fdd, sub, abc, k0, act, np.ascontiguousarray(data)]
    sp.t_mid = keep[0].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_fd = keep[1].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_fdd = keep[2].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.subbin_u = keep[3].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.abc = keep[4].ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.k0 = keep[5].ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    sp.seg_active = keep[6].ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    sp.data = keep[7].ctypes.data_as(ctypes.POINTER(ctypes.c_float))
    return sp, keep


def _tpl(n_bins, pad, P, T_seg, n_seg, dfd, n_cls, per_cls, seed):
    rng = np.random.default_rng(seed)
    df = 1.0 / (P * T_seg)
    span = 0.5 * n_seg * T_seg
    f, fd, fdd = [], [], []
    for _ in range(n_cls):
        a = rng.uniform(-0.8, 0.8) * dfd
        b = rng.uniform(-0.3, 0.3) * dfd / span
        f0 = rng.uniform(pad + 8, n_bins - 8) * df
        for j in range(per_cls):
            f.append(f0 + (j - 0.5 * per_cls) * df / 3.0)
            fd.append(a)
            fdd.append(b)
    return np.array(f), np.array(fd), np.array(fdd)


def _run(lib, spec, sp, f, fd, fdd):
    tpl, _k = _make_templates(f, fd, fdd)
    out = np.zeros(len(f), dtype=np.float32)
    st = lib.vn_combine_list(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(tpl),
                             out.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), None)
    assert st == 0, st
    return out


@pytest.fixture(scope="module")
def lib():
    return _bind_lib(Path(api.library_path()))


# (N, G, n_col): class leaves (n_col > 1, G <= 32) and fftgrid strips (n_col = 1, G >= 4)
CASES = [(24, 2, 5), (16, 3, 5), (12, 4, 5), (8, 7, 5), (4, 22, 5), (10, 5, 1), (6, 22, 1), (2, 70, 1)]


@pytest.mark.parametrize("N,G,n_col", CASES)
def test_lmax_kernel_matches_reference(lib, N, G, n_col):
    n_seg, n_bins, pad, P, T_seg = N * G, 512, 48, 2, 100.0
    dfd = 0.5 / (P * T_seg * T_seg)
    sp, _k = _sp(n_seg, n_col, n_bins, pad, P, T_seg, dfd, seed=100 + 7 * N + G)
    f, fd, fdd = _tpl(n_bins - pad, pad // 4, P, T_seg, n_seg, dfd, n_cls=40, per_cls=24, seed=N * G)
    fast = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=1), sp, f, fd, fdd)
    ref = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=1, impl=1), sp, f, fd, fdd)
    two_f = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=0), sp, f, fd, fdd)
    assert np.all(np.isfinite(fast)) and np.all(fast > 0)
    rel = np.abs(fast - ref) / np.maximum(ref, 1.0)
    assert rel.max() < 2e-4, (rel.max(), np.argmax(rel))
    assert np.all(fast <= two_f * (1 + 1e-4) + 1e-3)
    assert np.all(fast >= 0.5 * two_f * (1 - 1e-4) - 1e-3)
    # null: E[2F sum] = 4 N; E[lmax2] lies strictly between 2 N and 4 N
    assert 2.0 * N < fast.mean() < 4.0 * N


@pytest.mark.parametrize("G,n_col", [(16, 5), (48, 5), (70, 1)])
def test_lmax_single_block_equals_2f(lib, G, n_col):
    n_seg, n_bins, pad, P, T_seg = G, 512, 48, 2, 100.0
    dfd = 0.5 / (P * T_seg * T_seg)
    sp, _k = _sp(n_seg, n_col, n_bins, pad, P, T_seg, dfd, seed=7 + G)
    f, fd, fdd = _tpl(n_bins - pad, pad // 4, P, T_seg, n_seg, dfd, n_cls=20, per_cls=16, seed=G)
    lm = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=1, G=G, stat=1), sp, f, fd, fdd)
    tf = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=1, G=G, stat=0), sp, f, fd, fdd)
    assert np.max(np.abs(lm - tf) / np.maximum(tf, 1.0)) < 2e-4


def test_lmax_rejects_other_variants(lib):
    from test_combine import VN_VAR_SEG_D4
    sp, _k = _sp(8, 1, 128, 16, 2, 100.0, 1e-6, seed=1)
    f = np.full(16, 40.0 / 200.0)
    tpl, _kk = _make_templates(f)
    out = np.zeros(16, dtype=np.float32)
    spec = VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_D4, N=2, G=4, stat=1)
    assert lib.vn_combine_list(ctypes.byref(spec), ctypes.byref(sp), ctypes.byref(tpl),
                               out.ctypes.data_as(ctypes.POINTER(ctypes.c_float)), None) == 1  # VN_ENOTIMPL


@pytest.mark.parametrize("N,G,n_col", CASES + [(16, 2, 5), (64, 2, 5), (32, 8, 5)])
@pytest.mark.parametrize("gapped", [False, True])
def test_lmax_gpu_matches_reference(lib, N, G, n_col, gapped):
    if not hasattr(lib, "vn_gpu_available") or not lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    n_seg, n_bins, pad, P, T_seg = N * G, 512, 48, 2, 100.0
    dfd = 0.5 / (P * T_seg * T_seg)
    sp, keep = _sp(n_seg, n_col, n_bins, pad, P, T_seg, dfd, seed=300 + 11 * N + G + (1 if gapped else 0))
    if gapped:
        # Irregular timestamps + inactive segments + occasional rank-1 block
        rng = np.random.default_rng(17 + N + G)
        t_mid = keep[0]
        t_mid[:] = np.cumsum(T_seg * (1.0 + 0.35 * rng.random(n_seg))) - 0.5 * n_seg * T_seg
        act = keep[6]
        act[rng.random(n_seg) < 0.15] = 0
        if G >= 2:
            act[0:G] = 0
            act[0] = 1
            keep[4][0] = (1.0, 1.0, 1.0)  # rank-1 degenerate block
    f, fd, fdd = _tpl(n_bins - pad, pad // 4, P, T_seg, n_seg, dfd, n_cls=40, per_cls=24, seed=200 + N * G)
    ref = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=1, impl=1, backend=1),
               sp, f, fd, fdd)
    gpu = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=1, backend=3),
               sp, f, fd, fdd)
    assert np.all(np.isfinite(gpu))
    rel = np.abs(gpu - ref) / np.maximum(ref, 1.0)
    assert rel.max() < 3e-4, (N, G, n_col, gapped, rel.max(), int(np.argmax(rel)))


def test_lmax_gpu_col_shift_matches_reference(lib):
    if not hasattr(lib, "vn_gpu_available") or not lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    N, G, n_col = 32, 2, 5
    n_seg, n_bins, pad, P, T_seg = N * G, 512, 48, 2, 100.0
    dfd = 0.5 / (P * T_seg * T_seg)
    sp, keep = _sp(n_seg, n_col, n_bins, pad, P, T_seg, dfd, seed=909)
    rng = np.random.default_rng(42)
    col_u = np.ascontiguousarray(rng.uniform(-0.5, 0.5, n_seg), dtype=np.float64)
    keep.append(col_u)
    sp.col_fd_u = col_u.ctypes.data_as(ctypes.POINTER(ctypes.c_double))
    sp.col_dfd = dfd
    f, fd, fdd = _tpl(n_bins - pad, pad // 4, P, T_seg, n_seg, dfd, n_cls=32, per_cls=20, seed=910)
    ref = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=1, impl=1, backend=1),
               sp, f, fd, fdd)
    gpu = _run(lib, VnCombineSpec(kind=VN_COMB_COH_SEGCOMB, variant=VN_VAR_SEG_REC, N=N, G=G, stat=1, backend=3),
               sp, f, fd, fdd)
    rel = np.abs(gpu - ref) / np.maximum(ref, 1.0)
    assert rel.max() < 3e-4, (rel.max(), int(np.argmax(rel)))
