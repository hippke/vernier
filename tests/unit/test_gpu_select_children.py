# SPDX-License-Identifier: GPL-3.0-or-later
"""GPU verification suite for select/caps and child gathers:
- INCOH_TREE (FDMT, MC-FDMT, CS-FDMT across L=0..11, G_inc, M_s=0..3, wraps, gaps, pad=0)
- MAXPLUS_TRACK (vanherk, naive, delta, J=0/1, power & COH-HMM complex)
- select/caps (threshold compaction, top-k histogram, deterministic sort, clustering & caps)
- sorted child gathers & GPU children enumeration.

All GPU tests skip cleanly on CPU-only builds (GPU=0) so `make test` stays green without a GPU.
"""
import math

import numpy as np
import pytest

from vernier import lowlevel
from vernier.bench_probes import SynthSpectra


def _gpu_ll():
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _make_power_spectra(ll, n_seg, n_col, n_bins, pad, P, T_seg, seed=101,
                        t_mid=None, col_fd=None, with_gaps=False, subbin=False):
    ffi = ll.ffi
    rng = np.random.default_rng(seed)
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    tm = np.ascontiguousarray(
        t_mid if t_mid is not None else (np.arange(n_seg, dtype=np.float64) - 0.5 * (n_seg - 1)) * T_seg,
        dtype=np.float64,
    )
    cf = np.ascontiguousarray(
        col_fd if col_fd is not None else (np.linspace(-2e-8, 2e-8, n_col) if n_col > 1 else np.zeros(1)),
        dtype=np.float64,
    )
    cfdd = np.zeros(n_col, dtype=np.float64)
    sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, n_seg) if subbin else np.zeros(n_seg), dtype=np.float64)
    k0 = np.zeros(n_seg, dtype=np.int64)
    act = np.ones(n_seg, dtype=np.uint8)
    if with_gaps and n_seg > 4:
        act[::5] = 0
    data = np.ascontiguousarray(rng.chisquare(4.0, size=(n_seg, n_col, stride)).astype(np.float32))

    sp = ffi.new("vn_segspectra *")
    sp.emit = 0  # VN_EMIT_POWER
    sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = n_seg, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    sp.t_mid = ffi.cast("double *", ffi.from_buffer(tm))
    sp.col_fd = ffi.cast("double *", ffi.from_buffer(cf))
    sp.col_fdd = ffi.cast("double *", ffi.from_buffer(cfdd))
    sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
    sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
    sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    sp.data = ffi.cast("float *", ffi.from_buffer(data))
    keep = (tm, cf, cfdd, sub, k0, act, data)
    return sp, keep


def _check_survivors_close(ffi, out_cpu, out_gpu, rtol=1e-5, atol=1e-4, check_aux=False):
    assert out_gpu.t.n == out_cpu.t.n, f"survivor count mismatch: GPU={out_gpu.t.n} vs CPU={out_cpu.t.n}"
    n = out_cpu.t.n
    if n == 0:
        return
    for d in range(4):
        c_cpu = np.frombuffer(ffi.buffer(out_cpu.t.c[d], n * 4), dtype=np.int32)
        c_gpu = np.frombuffer(ffi.buffer(out_gpu.t.c[d], n * 4), dtype=np.int32)
        np.testing.assert_array_equal(c_gpu, c_cpu)
    s_cpu = np.frombuffer(ffi.buffer(out_cpu.stat, n * 4), dtype=np.float32)
    s_gpu = np.frombuffer(ffi.buffer(out_gpu.stat, n * 4), dtype=np.float32)
    scale = max(1.0, float(np.max(np.abs(s_cpu))))
    max_err = float(np.max(np.abs(s_gpu - s_cpu)))
    assert max_err <= max(atol, rtol * scale), f"max_err={max_err:.3e}, scale={scale:.3e}"
    if check_aux and out_cpu.aux != ffi.NULL and out_gpu.aux != ffi.NULL:
        a_cpu = np.frombuffer(ffi.buffer(out_cpu.aux, n * 4), dtype=np.int32)
        a_gpu = np.frombuffer(ffi.buffer(out_gpu.aux, n * 4), dtype=np.int32)
        np.testing.assert_array_equal(a_gpu, a_cpu)


def test_g2a_impl_registry():
    ll = lowlevel.load()
    lib = ll.lib
    for var, name in [
        (b"fdmt", b"cuda_fdmt"),
        (b"mc_fdmt", b"cuda_fdmt"),
        (b"cs_fdmt", b"cuda_cs_fdmt"),
        (b"auto", b"cuda_fdmt"),
    ]:
        cid = lib.vn_impl_id(b"INCOH_TREE", var, name)
        assert cid > 0
        assert lib.vn_impl_device(b"INCOH_TREE", var, cid) == 1
        assert ll.ffi.string(lib.vn_impl_name(b"INCOH_TREE", var, cid)) == name
    for var in (b"vanherk", b"naive", b"auto"):
        cid = lib.vn_impl_id(b"MAXPLUS_TRACK", var, b"cuda_maxplus")
        assert cid > 0
        assert lib.vn_impl_device(b"MAXPLUS_TRACK", var, cid) == 1
        assert ll.ffi.string(lib.vn_impl_name(b"MAXPLUS_TRACK", var, cid)) == b"cuda_maxplus"
    for var, name in [
        (b"apply", b"cuda_select"),
        (b"compact", b"cuda_compact"),
        (b"topk", b"cuda_hist_topk"),
    ]:
        cid = lib.vn_impl_id(b"select", var, name)
        assert cid > 0
        assert lib.vn_impl_device(b"select", var, cid) == 1
        assert ll.ffi.string(lib.vn_impl_name(b"select", var, cid)) == name


@pytest.mark.gpu
@pytest.mark.parametrize(
    "L,G_inc,M_s,Nf,c1_lo,c1_hi,c2_lo,c2_hi,pad,mid_center,gaps,n_col",
    [
        # L=0 (leaf collapse only), L=1, L=2 (fused zero-DRAM path), L=3,4,5,6,7,8
        (0, 3, 0, 200, 0, 3, 0, 1, 32, False, False, 1),
        (1, 2, 0, 200, 0, 4, 0, 1, 32, False, False, 1),
        (2, 1, 0, 600, 0, 4, 0, 1, 32, False, False, 1),       # L=2 fused
        (2, 1, 0, 400, -2, 6, 0, 1, 32, True, True, 1),        # L=2 mid_center + gaps
        (3, 1, 0, 180, 0, 8, 0, 1, 40, False, False, 1),       # L=3 (L_half=2)
        (4, 1, 0, 260, -8, 20, 0, 1, 64, False, False, 1),     # L=4 (L_half=3, radix-8)
        (4, 2, 0, 200, 0, 16, 0, 2, 48, True, True, 3),        # MC-FDMT G_inc=2, multi-col, gaps
        (6, 1, 0, 300, 0, 64, 0, 1, 80, False, False, 1),      # L=6 (L_half=5, radix-8+4)
        (7, 1, 0, 256, 0, 128, 0, 1, 140, False, False, 1),    # L=7 (L_half=6, radix-8+8)
        (8, 1, 0, 256, 0, 100, 0, 1, 260, False, False, 1),    # L=8 (L_half=7, radix-8+4+4)
        # CS-FDMT: M_s = 1, 2, 3, boundary wraps qH in {-2..+2}, pad=0 clamping
        (2, 1, 1, 120, 0, 4, 0, 3, 32, False, False, 1),       # L=2 M_s=1 wide qH wrap
        (4, 1, 1, 220, 0, 16, 0, 3, 64, False, False, 1),      # L=4 M_s=1
        (5, 1, 2, 300, 0, 32, 0, 5, 80, False, False, 1),      # L=5 M_s=2
        (4, 2, 2, 180, 4, 14, 0, 5, 64, True, False, 1),       # L=4 G=2 M_s=2 mid_center
        (5, 1, 3, 250, -10, 25, 0, 7, 96, False, False, 1),    # L=5 M_s=3
        (4, 1, 1, 160, 0, 16, 0, 3, 0, False, False, 1),       # pad_bins=0 edge clamping
        (7, 1, 2, 200, 0, 40, 0, 5, 140, False, True, 1),      # L=7 CS-FDMT M_s=2 + gaps
        (11, 1, 0, 128, 0, 16, 0, 1, 2100, False, False, 1),   # L=11 (N=2048, radix-8+8+4+4)
    ],
)
@pytest.mark.gpu
def test_gpu_incoh_tree_matches_cpu(L, G_inc, M_s, Nf, c1_lo, c1_hi, c2_lo, c2_hi, pad, mid_center, gaps, n_col):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        M_tree = 1 << L
        M_seg = M_tree * G_inc
        n_bins = Nf + 2 * M_tree + 4 * M_s + 32
        T_seg = 100.0
        P = 2
        df = 1.0 / (P * T_seg)
        dt_leaf = G_inc * T_seg
        dt_span = (M_tree - 1) * dt_leaf if M_tree > 1 else dt_leaf
        t_mid = np.array(
            [((s // G_inc) - 0.5 * (M_tree - 1)) * dt_leaf if mid_center else (s // G_inc) * dt_leaf
             for s in range(M_seg)],
            dtype=np.float64,
        )
        sp, _keep = _make_power_spectra(
            ll, M_seg, n_col, n_bins, pad, P, T_seg,
            seed=300 + 13 * L + 7 * M_s + G_inc,
            t_mid=t_mid, with_gaps=gaps, subbin=True,
        )

        bank = ffi.new("vn_bank_tile *")
        bank.kind = 3  # VN_BANK_RECT_FMEAN
        bank.ndim = 3
        bank.gen[0][0] = df
        bank.gen[1][1] = -df / dt_span
        bank.origin[0] = (M_tree + 2 * M_s + 10) * df
        bank.lo[0], bank.hi[0] = 0, Nf
        bank.lo[1], bank.hi[1] = c1_lo, c1_hi
        bank.lo[2], bank.hi[2] = c2_lo, c2_hi

        var = 12 if M_s > 0 else (11 if G_inc > 1 else 10)  # cs_fdmt / mc_fdmt / fdmt
        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend = 1, var, 0
        c_cpu.N, c_cpu.tree_L, c_cpu.tree_G_inc, c_cpu.tree_Ms, c_cpu.tree_TF = M_seg, L, G_inc, M_s, 128

        c_gpu = ffi.new("vn_combine_spec *")
        c_gpu[0] = c_cpu[0]
        c_gpu.backend = 3  # VN_BACKEND_GPU
        var_b = b"cs_fdmt" if M_s > 0 else (b"mc_fdmt" if G_inc > 1 else b"fdmt")
        c_gpu.impl = lib.vn_impl_id(b"INCOH_TREE", var_b, b"cuda_cs_fdmt" if M_s > 0 else b"cuda_fdmt")
        assert c_gpu.impl > 0

        sel = ffi.new("vn_select_spec *")
        sel.x = float(4.0 * M_seg + 2.5 * math.sqrt(8.0 * M_seg))

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")

        lib.vn_gpu_set_active_backend(0)
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu tree")
        lib.vn_gpu_tile_begin()
        try:
            ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu tree")
        finally:
            lib.vn_gpu_tile_end()

        assert cnt_gpu.u[15] == cnt_cpu.u[15]  # VN_U_TEMPLATE
        if L == 0:
            assert cnt_gpu.u[11] == cnt_cpu.u[11]  # VN_U_TREE_NODE
        else:
            # GPU uses wider frequency tiles while CPU L>=6 uses tight right-halo trimming
            assert 0 < cnt_gpu.u[11] <= int(cnt_cpu.u[11] * 1.1)  # VN_U_TREE_NODE
        _check_survivors_close(ffi, out_cpu, out_gpu, rtol=1e-6, atol=1e-5)
        assert lib.vn_gpu_vram_peak() <= 4000000000
    finally:
        lib.vn_arena_destroy(ar)


def _make_complex_spectra(ll, n_seg, n_col, n_bins, pad, P, T_seg, seed=202, with_gaps=False):
    ffi = ll.ffi
    rng = np.random.default_rng(seed)
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    tm = np.ascontiguousarray((np.arange(n_seg, dtype=np.float64) - 0.5 * (n_seg - 1)) * T_seg)
    cf = np.ascontiguousarray(np.linspace(-2e-9, 2e-9, n_col) if n_col > 1 else np.zeros(1), dtype=np.float64)
    cfdd = np.zeros(n_col, dtype=np.float64)
    sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, n_seg), dtype=np.float64)
    k0 = np.zeros(n_seg, dtype=np.int64)
    act = np.ones(n_seg, dtype=np.uint8)
    if with_gaps and n_seg > 4:
        act[::6] = 0
    abc = np.ascontiguousarray(np.tile(np.array([1.15, 0.92, 0.14], dtype=np.float64), (n_seg, 1)))
    data = np.ascontiguousarray((rng.standard_normal((1, n_seg, n_col, stride, 4)) * 0.7).astype(np.float32))

    sp = ffi.new("vn_segspectra *")
    sp.emit = 1  # VN_EMIT_COMPLEX
    sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = n_seg, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    sp.t_mid = ffi.cast("double *", ffi.from_buffer(tm))
    sp.col_fd = ffi.cast("double *", ffi.from_buffer(cf))
    sp.col_fdd = ffi.cast("double *", ffi.from_buffer(cfdd))
    sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
    sp.abc = ffi.cast("double *", ffi.from_buffer(abc))
    sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
    sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    sp.data = ffi.cast("float *", ffi.from_buffer(data))
    return sp, (tm, cf, cfdd, sub, abc, k0, act, data)


@pytest.mark.gpu
@pytest.mark.parametrize(
    "N,Nf,n1,d_minus,d_plus,J,J_cells,f_mult,gaps",
    [
        (1, 256, 1, 1, 1, 0, 0, 1.0, False),       # N=1 edge case
        (16, 512, 2, 0, 0, 0, 0, 1.0, False),      # rigid delta=(0,0)
        (15, 4096, 1, 1, 1, 0, 0, 1.0, False),     # panel SHV shape (single-launch temporal tile)
        (160, 1024, 1, 1, 1, 0, 0, 1.0, True),     # multi-superstep temporal tile + gaps
        (32, 600, 3, 2, 1, 0, 0, 1.0, False),      # asymmetric delta=(2,1)
        (24, 512, 2, 1, 4, 0, 0, 1.35, True),      # asymmetric delta=(1,4), fractional f_step + gaps
        (16, 800, 1, 20, 20, 0, 0, 1.0, False),    # large delta -> GPU van Herk J=0
        (24, 600, 2, 1, 1, 1, 8, 1.0, False),      # J=1 small jump (smem J=1)
        (20, 700, 1, 2, 1, 1, 64, 1.0, True),      # J=1 wider jump + gaps (smem J=1)
        (12, 900, 1, 2, 3, 1, 300, 1.0, False),    # J=1 huge jump >256 -> GPU van Herk J=1
    ],
)
@pytest.mark.gpu
def test_gpu_maxplus_power_matches_cpu(N, Nf, n1, d_minus, d_plus, J, J_cells, f_mult, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        P, T_seg, pad = 2, 100.0, 32
        df = 1.0 / (P * T_seg)
        n_bins = int(Nf * f_mult) + 64
        sp, _keep = _make_power_spectra(
            ll, N, 1, n_bins, pad, P, T_seg,
            seed=500 + N + 7 * d_minus + 13 * J + J_cells,
            with_gaps=gaps, subbin=True,
        )
        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = 0, 2  # fftgrid
        bank.gen[0][0] = df * f_mult
        bank.gen[1][1] = -1e-9
        bank.origin[0] = 16.0 * df
        bank.lo[0], bank.hi[0] = 0, Nf
        bank.lo[1], bank.hi[1] = 0, n1

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend = 4, 40, 0  # MAXPLUS_TRACK, vanherk
        c_cpu.N, c_cpu.G = N, 1
        c_cpu.delta_minus, c_cpu.delta_plus, c_cpu.J, c_cpu.J_cells = d_minus, d_plus, J, J_cells

        c_gpu = ffi.new("vn_combine_spec *")
        c_gpu[0] = c_cpu[0]
        c_gpu.backend = 3
        c_gpu.impl = lib.vn_impl_id(b"MAXPLUS_TRACK", b"vanherk", b"cuda_maxplus")
        assert c_gpu.impl > 0

        sel = ffi.new("vn_select_spec *")
        sel.x = 0.0  # check EVERY SINGLE CELL in the bank!

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")

        lib.vn_gpu_set_active_backend(0)
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu mp")
        lib.vn_gpu_tile_begin()
        try:
            ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu mp")
        finally:
            lib.vn_gpu_tile_end()

        assert cnt_gpu.u[15] == cnt_cpu.u[15]  # VN_U_TEMPLATE
        assert cnt_gpu.u[14] == cnt_cpu.u[14]  # VN_U_MAXPLUS_CELL
        _check_survivors_close(ffi, out_cpu, out_gpu, rtol=1e-6, atol=1e-5, check_aux=True)

        # Verify traceback on first survivor matches CPU exactly
        if out_gpu.t.n > 0 and N > 1:
            p_cpu = np.zeros(N, dtype=np.int32)
            p_gpu = np.zeros(N, dtype=np.int32)
            ll.check(lib.vn_maxplus_traceback(c_cpu, sp, out_cpu, 0, ffi.cast("int32_t *", ffi.from_buffer(p_cpu)), ffi.NULL), "tb cpu")
            ll.check(lib.vn_maxplus_traceback(c_cpu, sp, out_gpu, 0, ffi.cast("int32_t *", ffi.from_buffer(p_gpu)), ffi.NULL), "tb gpu")
            np.testing.assert_array_equal(p_gpu, p_cpu)
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("P,N,G,d_minus,d_plus,J,J_cells", [
    (2, 8, 4, 3, 3, 1, 8),   # COH-HMM G=4 P=2 nearest-bin + J=1
    (1, 6, 4, 1, 1, 0, 0),   # COH-HMM G=4 P=1 D4 4-tap + J=0
])
@pytest.mark.gpu
def test_gpu_maxplus_cohhmm_complex_matches_cpu(P, N, G, d_minus, d_plus, J, J_cells):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        T_seg, n_bins, pad, Nf = 100.0, 128, 16, 128
        sp, _keep = _make_complex_spectra(ll, N * G, 1, n_bins, pad, P, T_seg, seed=700 + P + N, with_gaps=True)
        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = 0, 1
        bank.origin[0] = 8.0 / (P * T_seg)
        bank.gen[0][0] = 1.0 / (P * G * T_seg)
        bank.lo[0], bank.hi[0] = 0, Nf

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend = 4, 40, 0
        c_cpu.N, c_cpu.G = N, G
        c_cpu.delta_minus, c_cpu.delta_plus, c_cpu.J, c_cpu.J_cells = d_minus, d_plus, J, J_cells

        c_gpu = ffi.new("vn_combine_spec *")
        c_gpu[0] = c_cpu[0]
        c_gpu.backend = 3
        c_gpu.impl = lib.vn_impl_id(b"MAXPLUS_TRACK", b"vanherk", b"cuda_maxplus")
        assert c_gpu.impl > 0

        sel = ffi.new("vn_select_spec *")
        sel.x = 0.0

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")

        lib.vn_gpu_set_active_backend(0)
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu cohhmm")
        lib.vn_gpu_tile_begin()
        try:
            ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu cohhmm")
        finally:
            lib.vn_gpu_tile_end()

        assert cnt_gpu.u[15] == cnt_cpu.u[15]  # VN_U_TEMPLATE
        assert cnt_gpu.u[14] == cnt_cpu.u[14]  # VN_U_MAXPLUS_CELL
        assert cnt_gpu.u[13] == cnt_cpu.u[13]  # VN_U_CHILD_TERM
        assert cnt_gpu.u[12] == cnt_cpu.u[12]  # VN_U_SEGCOMB_FLOP
        _check_survivors_close(ffi, out_cpu, out_gpu, rtol=2e-4, atol=1e-3, check_aux=True)
    finally:
        lib.vn_arena_destroy(ar)


# ---- Lever 3: select/caps (compaction, 4096-bin radix histogram top-k, sort, full vn_select_apply) ---------------
@pytest.mark.gpu
@pytest.mark.parametrize("n,p_pass,with_oob", [
    (50000, 0.001, False),
    (200000, 0.01, True),
    (1024, 0.5, True),
])
@pytest.mark.gpu
def test_gpu_compact_threshold_matches_cpu(n, p_pass, with_oob):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    rng = np.random.default_rng(800 + n)
    stat = np.ascontiguousarray(rng.chisquare(16.0, size=n).astype(np.float32))
    thr = float(np.quantile(stat, 1.0 - p_pass))
    flags = np.zeros(n, dtype=np.uint32)
    if with_oob:
        flags[::7] = 4  # VN_SF_OUT_OF_BOX
    # Inject an exact guard boundary point (x * (1 - 0.5e-6))
    stat[13] = np.float32(thr * (1.0 - 0.5e-6))
    flags[13] = 0

    thr_guard = np.float32(thr) * np.float32(1.0 - 1.0e-6)
    pass_mask = stat >= thr_guard
    keep_mask = pass_mask & ((flags & 4) == 0)
    expected_idx = np.nonzero(keep_mask)[0].astype(np.int32)

    idx_out = np.empty(n, dtype=np.int32)
    n_pass = ffi.new("int64_t *")
    n_keep = ffi.new("int64_t *")
    lib.vn_gpu_tile_begin()
    try:
        ll.check(
            lib.vn_gpu_compact_threshold(
                ffi.cast("float *", ffi.from_buffer(stat)),
                ffi.cast("uint32_t *", ffi.from_buffer(flags)) if with_oob else ffi.NULL,
                n, thr,
                ffi.cast("int32_t *", ffi.from_buffer(idx_out)),
                n_pass, n_keep,
            ),
            "vn_gpu_compact_threshold",
        )
    finally:
        lib.vn_gpu_tile_end()

    assert n_pass[0] == int(pass_mask.sum())
    assert n_keep[0] == len(expected_idx)
    np.testing.assert_array_equal(np.sort(idx_out[: n_keep[0]]), expected_idx)


@pytest.mark.gpu
@pytest.mark.parametrize("n,K,mode", [
    (200000, 500, "chi2"),
    (100000, 10000, "signed"),
    (50000, 1000, "ties"),       # heavy ties: tests exact lowest-index tie-breaking!
    (20000, 250, "all_equal"),   # degenerate all-equal array!
    (4096, 1, "chi2"),
])
@pytest.mark.gpu
def test_gpu_topk_hist_matches_cpu(n, K, mode):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    rng = np.random.default_rng(900 + n + K)
    if mode == "chi2":
        stat = np.ascontiguousarray(rng.chisquare(8.0, size=n).astype(np.float32))
    elif mode == "signed":
        stat = np.ascontiguousarray(rng.standard_normal(n).astype(np.float32))
    elif mode == "ties":
        stat = np.ascontiguousarray(rng.integers(-5, 20, size=n).astype(np.float32))
    else:
        stat = np.full(n, 42.5, dtype=np.float32)

    # Exact reference: sort by (-stat, idx) matching CPU loud_cmp
    ref_order = np.lexsort((np.arange(n, dtype=np.int64), -stat.astype(np.float64)))
    ref_topk = np.sort(ref_order[:K].astype(np.int32))

    idx_out = np.empty(K, dtype=np.int32)
    lib.vn_gpu_tile_begin()
    try:
        ll.check(
            lib.vn_gpu_topk_hist(
                ffi.cast("float *", ffi.from_buffer(stat)), n, K,
                ffi.cast("int32_t *", ffi.from_buffer(idx_out)),
            ),
            "vn_gpu_topk_hist",
        )
    finally:
        lib.vn_gpu_tile_end()

    np.testing.assert_array_equal(np.sort(idx_out), ref_topk)


def _fill_survivors(ffi, lib, ar, n, c0, c1, c2, stat, flags, parent):
    s = ffi.new("vn_survivors *")
    assert lib.vn_survivors_alloc(ar, n, 1, s) == 0
    s.t.n = n
    np.frombuffer(ffi.buffer(s.t.c[0], n * 4), dtype=np.int32)[:] = c0
    np.frombuffer(ffi.buffer(s.t.c[1], n * 4), dtype=np.int32)[:] = c1
    np.frombuffer(ffi.buffer(s.t.c[2], n * 4), dtype=np.int32)[:] = c2
    np.frombuffer(ffi.buffer(s.t.c[3], n * 4), dtype=np.int32)[:] = 0
    for d in range(3):
        np.frombuffer(ffi.buffer(s.t.lam[d], n * 8), dtype=np.float64)[:] = 1e-3 * c0 + d
    np.frombuffer(ffi.buffer(s.t.parent, n * 8), dtype=np.int64)[:] = parent
    np.frombuffer(ffi.buffer(s.t.shift_id, n * 4), dtype=np.uint32)[:] = 0
    np.frombuffer(ffi.buffer(s.stat, n * 4), dtype=np.float32)[:] = stat
    np.frombuffer(ffi.buffer(s.flags, n * 4), dtype=np.uint32)[:] = flags
    np.frombuffer(ffi.buffer(s.cluster, n * 4), dtype=np.uint32)[:] = 0
    np.frombuffer(ffi.buffer(s.aux, n * 4), dtype=np.int32)[:] = 0
    return s


@pytest.mark.gpu
@pytest.mark.parametrize("overflow,cap_cluster,cap_tile,n", [
    (0, 0, 0, 10000),         # declare, no caps
    (0, 20, 4000, 15000),     # declare, cluster + tile caps
    (1, 20, 4000, 15000),     # drop_lowest, cluster + tile caps (uses GPU 4096-bin histogram top-K!)
    (1, 0, 1000, 25000),      # drop_lowest, tile cap only (25K -> top-1000)
    (2, 15, 0, 5000),         # error (VN_ECAP)
])
@pytest.mark.gpu
def test_gpu_select_apply_bit_exact_vs_cpu(overflow, cap_cluster, cap_tile, n):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        rng = np.random.default_rng(1100 + overflow * 100 + n)
        # Include dense cluster islands + isolated points + out-of-box + sub-threshold
        c0 = rng.integers(0, 1500, size=n, dtype=np.int32)
        c1 = rng.integers(0, 40, size=n, dtype=np.int32)
        c2 = rng.integers(0, 4, size=n, dtype=np.int32)
        stat = rng.uniform(0.0, 25.0, size=n).astype(np.float32)
        flags = np.zeros(n, dtype=np.uint32)
        flags[::17] = 4  # VN_SF_OUT_OF_BOX
        parent = (np.arange(n, dtype=np.int64) % 7)

        # Permute GPU input randomly to verify determinism matches CPU bit-for-bit!
        perm = rng.permutation(n)
        s_cpu = _fill_survivors(ffi, lib, ar, n, c0, c1, c2, stat, flags, parent)
        s_gpu = _fill_survivors(ffi, lib, ar, n, c0[perm], c1[perm], c2[perm], stat[perm], flags[perm], parent[perm])

        spec = ffi.new("vn_select_spec *")
        spec.kind = 1
        spec.x = 5.0
        spec.cap_per_cluster = cap_cluster
        spec.cap_per_tile = cap_tile
        spec.overflow = overflow

        st_cpu, st_gpu = ffi.new("vn_select_stats *"), ffi.new("vn_select_stats *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")

        lib.vn_gpu_set_active_backend(0)
        rc_cpu = lib.vn_select_apply(spec, s_cpu, ar, st_cpu, cnt_cpu)

        lib.vn_gpu_tile_begin()
        lib.vn_gpu_set_active_backend(3)
        try:
            rc_gpu = lib.vn_select_apply(spec, s_gpu, ar, st_gpu, cnt_gpu)
        finally:
            lib.vn_gpu_set_active_backend(0)
            lib.vn_gpu_tile_end()

        assert rc_gpu == rc_cpu
        assert st_gpu.n_in == st_cpu.n_in
        assert st_gpu.n_out == st_cpu.n_out
        assert st_gpu.n_clusters == st_cpu.n_clusters
        assert st_gpu.n_declared == st_cpu.n_declared
        assert st_gpu.n_overflows == st_cpu.n_overflows
        assert cnt_gpu.u[17] == cnt_cpu.u[17]  # VN_U_SURVIVOR
        assert cnt_gpu.u[18] == cnt_cpu.u[18]  # VN_U_CAP_OVERFLOW

        m = s_cpu.t.n
        assert s_gpu.t.n == m
        if m > 0:
            for d in range(4):
                np.testing.assert_array_equal(
                    np.frombuffer(ffi.buffer(s_gpu.t.c[d], m * 4), dtype=np.int32),
                    np.frombuffer(ffi.buffer(s_cpu.t.c[d], m * 4), dtype=np.int32),
                )
            np.testing.assert_array_equal(
                np.frombuffer(ffi.buffer(s_gpu.stat, m * 4), dtype=np.float32),
                np.frombuffer(ffi.buffer(s_cpu.stat, m * 4), dtype=np.float32),
            )
            np.testing.assert_array_equal(
                np.frombuffer(ffi.buffer(s_gpu.flags, m * 4), dtype=np.uint32),
                np.frombuffer(ffi.buffer(s_cpu.flags, m * 4), dtype=np.uint32),
            )
            np.testing.assert_array_equal(
                np.frombuffer(ffi.buffer(s_gpu.cluster, m * 4), dtype=np.uint32),
                np.frombuffer(ffi.buffer(s_cpu.cluster, m * 4), dtype=np.uint32),
            )
    finally:
        lib.vn_arena_destroy(ar)


# ---- Lever 4: Sorted Child Gathers (INCOH_TREE/MAXPLUS_TRACK list) & GPU Children Enumeration -------------------
@pytest.mark.gpu
@pytest.mark.parametrize("N,n_bins,n_tpl,n_col,gaps", [
    (32, 4096, 5000, 1, False),
    (256, 8192, 4000, 1, True),     # exercises 2D segment-chunked coalesced gather + gaps
    (64, 2048, 3000, 3, True),      # multi-column lookup
])
@pytest.mark.gpu
def test_gpu_child_gather_incoh_tree_list_matches_cpu(N, n_bins, n_tpl, n_col, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    T_seg = 1000.0
    P = 2
    df = 1.0 / (P * T_seg)
    S = SynthSpectra(ll, "power", N, n_col, n_bins, 16, P, T_seg, seed=1300 + N + n_col)
    if gaps:
        act = np.ones(N, dtype=np.uint8)
        act[::5] = 0
        S._act = act
        S.sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    if n_col > 1:
        col_fd = np.linspace(-2e-9, 2e-9, n_col, dtype=np.float64)
        S._col_fd = col_fd
        S.sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))

    rng = np.random.default_rng(1400 + N + n_tpl)
    lam_f = np.ascontiguousarray(rng.uniform(20 * df, (n_bins - 20) * df, size=n_tpl))
    lam_fd = np.ascontiguousarray(rng.uniform(-2e-9, 2e-9, size=n_tpl))
    lam_fdd = np.ascontiguousarray(rng.uniform(-1e-16, 1e-16, size=n_tpl))

    tpl = ffi.new("vn_templates *")
    tpl.n = n_tpl
    tpl.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f))
    tpl.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd))
    tpl.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd))

    spec = ffi.new("vn_combine_spec *")
    spec.kind = 1  # VN_COMB_INCOH_TREE
    spec.variant = 0
    spec.N = N

    stat_cpu = np.empty(n_tpl, dtype=np.float32)
    stat_gpu_sorted = np.empty(n_tpl, dtype=np.float32)
    stat_gpu_unsorted = np.empty(n_tpl, dtype=np.float32)
    cnt_cpu, cnt_gpu, cnt_uns = ffi.new("vn_counters *"), ffi.new("vn_counters *"), ffi.new("vn_counters *")

    spec.backend = 1  # CPU
    ll.check(lib.vn_combine_list(spec, S.sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_cpu)), cnt_cpu), "cpu list")

    lib.vn_gpu_tile_begin()
    try:
        spec.backend = 3  # GPU -> vn_gpu_incoh_tree_list (sorted)
        ll.check(
            lib.vn_combine_list(spec, S.sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu_sorted)), cnt_gpu),
            "gpu incoh_tree_list",
        )
        # Direct A/B unsorted call (do_sort=0)
        ll.check(
            lib.vn_gpu_child_gather_power_ex(
                spec, S.sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu_unsorted)), 0, cnt_uns
            ),
            "gpu unsorted",
        )
    finally:
        lib.vn_gpu_tile_end()

    assert cnt_gpu.u[15] == cnt_cpu.u[15]  # VN_U_TEMPLATE
    assert cnt_gpu.u[11] == cnt_cpu.u[11]  # VN_U_TREE_NODE
    np.testing.assert_allclose(stat_gpu_sorted, stat_cpu, rtol=1e-5, atol=1e-4)
    np.testing.assert_allclose(stat_gpu_unsorted, stat_cpu, rtol=1e-5, atol=1e-4)


@pytest.mark.gpu
@pytest.mark.parametrize("N,dm,dp,J,Jc,n_col,gaps", [
    (15, 1, 1, 0, 0, 1, False),
    (12, 2, 1, 0, 0, 2, True),
    (10, 1, 1, 1, 8, 1, True),
])
@pytest.mark.gpu
def test_gpu_maxplus_list_matches_cpu(N, dm, dp, J, Jc, n_col, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    T_seg = 1800.0
    P = 2
    n_bins = 2048
    n_tpl = 600
    df = 1.0 / (P * T_seg)
    S = SynthSpectra(ll, "power", N, n_col, n_bins, 16, P, T_seg, seed=1500 + N + J * 10)
    if gaps:
        act = np.ones(N, dtype=np.uint8)
        act[2] = 0
        S._act = act
        S.sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    if n_col > 1:
        col_fd = np.linspace(-1e-9, 1e-9, n_col, dtype=np.float64)
        S._col_fd = col_fd
        S.sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))

    rng = np.random.default_rng(1600 + N + J)
    lam_f = np.ascontiguousarray(rng.uniform(100 * df, (n_bins - 100) * df, size=n_tpl))
    lam_fd = np.ascontiguousarray(rng.uniform(-5e-10, 5e-10, size=n_tpl))
    lam_fdd = np.zeros(n_tpl, dtype=np.float64)

    tpl = ffi.new("vn_templates *")
    tpl.n = n_tpl
    tpl.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f))
    tpl.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd))
    tpl.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd))

    spec = ffi.new("vn_combine_spec *")
    spec.kind = 4  # VN_COMB_MAXPLUS_TRACK
    spec.variant = 0
    spec.N = N
    spec.delta_minus = dm
    spec.delta_plus = dp
    spec.J = J
    spec.J_cells = Jc

    stat_cpu = np.empty(n_tpl, dtype=np.float32)
    stat_gpu = np.empty(n_tpl, dtype=np.float32)
    cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")

    spec.backend = 1
    ll.check(lib.vn_combine_list(spec, S.sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_cpu)), cnt_cpu), "cpu mp list")

    lib.vn_gpu_tile_begin()
    try:
        spec.backend = 3
        ll.check(lib.vn_combine_list(spec, S.sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu)), cnt_gpu), "gpu mp list")
    finally:
        lib.vn_gpu_tile_end()

    assert cnt_gpu.u[15] == cnt_cpu.u[15]  # VN_U_TEMPLATE
    assert cnt_gpu.u[14] == cnt_cpu.u[14]  # VN_U_MAXPLUS_CELL
    np.testing.assert_allclose(stat_gpu, stat_cpu, rtol=1e-5, atol=1e-4)


@pytest.mark.gpu
@pytest.mark.parametrize("mode,use_box", [
    ("rect_fftgrid", False),
    ("rect_fftgrid", True),
    ("ellip_a3star", False),
    ("ellip_a3star", True),
    ("ellip_a2star", True),
])
@pytest.mark.gpu
def test_gpu_children_box_bit_exact_vs_cpu(mode, use_box):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        box = ffi.new("vn_box *")
        box.ref_time_gps = 1371567618.0
        box.f[0], box.f[1] = 100.0, 100.01
        box.fd_rule = 0
        box.fd[0], box.fd[1] = -2e-9, 0.0
        box.fdd_rule = 0
        box.fdd[0], box.fdd[1] = 0.0, 2e-16 if mode != "ellip_a2star" else 0.0
        box.pad_r2 = 1

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1] = 100.0, 100.01
        tile.fd[0], tile.fd[1] = -2e-9, 0.0
        tile.fdd[0], tile.fdd[1] = 0.0, box.fdd[1]
        tile.f_c = 100.005
        tile.fd_c = -1e-9
        tile.fdd_c = 0.5 * box.fdd[1]

        ps = ffi.new("vn_stage_spec *")
        cs = ffi.new("vn_stage_spec *")
        ps.T, ps.N, ps.L = 2000.0, 16, 32000.0
        cs.T, cs.N, cs.L = 4000.0, 16, 64000.0

        if mode == "rect_fftgrid":
            ps.bank.kind = 0  # fftgrid
            ps.bank.f_bin_hz = 1.0 / (2.0 * ps.T)
            ps.bank.step[0], ps.bank.step[1], ps.bank.step[2] = ps.bank.f_bin_hz, 5e-11, 2e-17
            cs.bank.kind = 0
            cs.bank.f_bin_hz = 1.0 / (2.0 * cs.T)
            cs.bank.step[0], cs.bank.step[1], cs.bank.step[2] = cs.bank.f_bin_hz, 2.5e-11, 1e-17
            cs.bank.enclosure = 2  # VN_ENCL_RECT_WINDOW
            cs.bank.win[0], cs.bank.win[1], cs.bank.win[2] = 3, 2, 1
        elif mode == "ellip_a3star":
            ps.bank.kind = 1  # a3star
            ps.bank.mu = 0.3
            ps.bank.metric = 1  # semi
            cs.bank.kind = 1
            cs.bank.mu = 0.2
            cs.bank.metric = 1
            cs.bank.enclosure = 1  # VN_ENCL_MINKOWSKI_ELLIPSOID
        else:
            ps.bank.kind = 2  # a2star
            ps.bank.mu = 0.3
            ps.bank.metric = 1
            cs.bank.kind = 2
            cs.bank.mu = 0.2
            cs.bank.metric = 1
            cs.bank.enclosure = 1

        cb = ffi.new("vn_bank_tile *")
        ll.check(lib.vn_bank_realise(cs, box, tile, ffi.NULL, cb), "vn_bank_realise")

        # Create 400 parents, including overlapping clusters (dedup test) and declared parents (skip test)
        rng = np.random.default_rng(1700 + len(mode) + int(use_box))
        np_cnt = 400
        P = ffi.new("vn_survivors *")
        ll.check(lib.vn_survivors_alloc(ar, np_cnt, 0, P), "alloc P")
        P.t.n = np_cnt
        l0 = rng.uniform(-0.004, 0.004, size=np_cnt)
        l1 = rng.uniform(-8e-10, 8e-10, size=np_cnt)
        l2 = rng.uniform(-5e-17, 5e-17, size=np_cnt) if mode != "ellip_a2star" else np.zeros(np_cnt)
        # Force duplicate parents so first-parent-wins dedup is strongly exercised
        l0[1::5] = l0[0::5]
        l1[1::5] = l1[0::5]
        l2[1::5] = l2[0::5]
        np.frombuffer(ffi.buffer(P.t.lam[0], np_cnt * 8), dtype=np.float64)[:] = l0
        np.frombuffer(ffi.buffer(P.t.lam[1], np_cnt * 8), dtype=np.float64)[:] = l1
        np.frombuffer(ffi.buffer(P.t.lam[2], np_cnt * 8), dtype=np.float64)[:] = l2
        flags = np.zeros(np_cnt, dtype=np.uint32)
        flags[::11] = 2  # VN_SF_CAP_DECLARED -> must be skipped
        np.frombuffer(ffi.buffer(P.flags, np_cnt * 4), dtype=np.uint32)[:] = flags

        out_cpu, out_gpu = ffi.new("vn_templates *"), ffi.new("vn_templates *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        mx_cpu, mx_gpu = ffi.new("int64_t *"), ffi.new("int64_t *")

        lib.vn_gpu_set_active_backend(0)
        if use_box:
            ll.check(lib.vn_children_box(cs, cb, ps, P, 10, np_cnt - 5, box, tile, ar, out_cpu, cnt_cpu, mx_cpu), "cpu ch")
        else:
            ll.check(lib.vn_children(cs, cb, ps, P, 10, np_cnt - 5, ar, out_cpu, cnt_cpu), "cpu ch")

        lib.vn_gpu_tile_begin()
        lib.vn_gpu_set_active_backend(3)
        try:
            if use_box:
                ll.check(lib.vn_children_box(cs, cb, ps, P, 10, np_cnt - 5, box, tile, ar, out_gpu, cnt_gpu, mx_gpu), "gpu ch")
            else:
                ll.check(lib.vn_children(cs, cb, ps, P, 10, np_cnt - 5, ar, out_gpu, cnt_gpu), "gpu ch")
        finally:
            lib.vn_gpu_set_active_backend(0)
            lib.vn_gpu_tile_end()

        assert out_gpu.n == out_cpu.n
        assert out_gpu.n > 0
        if use_box:
            assert mx_gpu[0] == mx_cpu[0]
        assert cnt_gpu.u[16] == cnt_cpu.u[16]  # VN_U_CHILD

        m = out_cpu.n
        for d in range(4):
            np.testing.assert_array_equal(
                np.frombuffer(ffi.buffer(out_gpu.c[d], m * 4), dtype=np.int32),
                np.frombuffer(ffi.buffer(out_cpu.c[d], m * 4), dtype=np.int32),
            )
        np.testing.assert_array_equal(
            np.frombuffer(ffi.buffer(out_gpu.parent, m * 8), dtype=np.int64),
            np.frombuffer(ffi.buffer(out_cpu.parent, m * 8), dtype=np.int64),
        )
        np.testing.assert_array_equal(
            np.frombuffer(ffi.buffer(out_gpu.shift_id, m * 4), dtype=np.uint32),
            np.frombuffer(ffi.buffer(out_cpu.shift_id, m * 4), dtype=np.uint32),
        )
        for d in range(3):
            np.testing.assert_allclose(
                np.frombuffer(ffi.buffer(out_gpu.lam[d], m * 8), dtype=np.float64),
                np.frombuffer(ffi.buffer(out_cpu.lam[d], m * 8), dtype=np.float64),
                rtol=1e-13,
                atol=1e-15,
            )
    finally:
        lib.vn_arena_destroy(ar)


# ---- Lever 5: End-to-End Multi-Stage GPU Pipeline Tests (Stage0 -> select/caps -> children -> Stage1 list) -----
@pytest.mark.gpu
@pytest.mark.parametrize("stage0_kind", ["INCOH_TREE", "MAXPLUS_TRACK"])
@pytest.mark.gpu
def test_gpu_e2e_multistage_pipeline_matches_cpu(stage0_kind):
    """Full 2-stage GPU pipeline: Stage 0 combiner -> vn_select_apply -> vn_children_box -> Stage 1 sorted gather."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        N0, N1 = 16, 16
        T0, T1 = 1000.0, 2000.0
        P = 2
        df0 = 1.0 / (P * T0)
        df1 = 1.0 / (P * T1)
        nb0, nb1 = 1024, 2048

        S0 = SynthSpectra(ll, "power", N0, 1, nb0, 32, P, T0, seed=1901)
        S1 = SynthSpectra(ll, "power", N1, 1, nb1, 32, P, T1, seed=1902)

        box = ffi.new("vn_box *")
        box.ref_time_gps = 1371567618.0
        box.f[0], box.f[1] = 100.0, 100.0 + nb0 * df0
        box.fd_rule = 0
        box.fd[0], box.fd[1] = 0.0, (16.0 * df0 / (N0 * T0)) if stage0_kind == "INCOH_TREE" else 0.0
        box.fdd_rule = 0
        box.fdd[0], box.fdd[1] = 0.0, 0.0
        box.pad_r2 = 1

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1] = box.f[0], box.f[1]
        tile.fd[0], tile.fd[1] = box.fd[0], box.fd[1]
        tile.fdd[0], tile.fdd[1] = 0.0, 0.0
        tile.f_c = 0.5 * (box.f[0] + box.f[1])
        tile.fd_c = 0.5 * (box.fd[0] + box.fd[1])
        tile.fdd_c = 0.0

        ps = ffi.new("vn_stage_spec *")
        ps.T, ps.N, ps.L = T0, N0, N0 * T0
        ps.bank.kind = 0
        ps.bank.f_bin_hz = df0
        ps.bank.step[0] = df0
        ps.bank.step[1] = (df0 / (N0 * T0)) if stage0_kind == "INCOH_TREE" else 0.0

        cs = ffi.new("vn_stage_spec *")
        cs.T, cs.N, cs.L = T1, N1, N1 * T1
        cs.bank.kind = 0
        cs.bank.f_bin_hz = df1
        cs.bank.step[0] = df1
        cs.bank.step[1] = (0.5 * df1 / (N1 * T1)) if stage0_kind == "INCOH_TREE" else 0.0
        cs.bank.enclosure = 2  # VN_ENCL_RECT_WINDOW
        cs.bank.win[0] = 2
        cs.bank.win[1] = 1 if stage0_kind == "INCOH_TREE" else 0
        cs.bank.win[2] = 0

        b0 = ffi.new("vn_bank_tile *")
        b1 = ffi.new("vn_bank_tile *")
        ll.check(lib.vn_bank_realise(ps, box, tile, ffi.NULL, b0), "realise b0")
        ll.check(lib.vn_bank_realise(cs, box, tile, ffi.NULL, b1), "realise b1")
        # Align bank0 origin to spectra frequency band [0, nb0*df0)
        b0.origin[0], b0.origin[1], b0.origin[2] = 0.5 * nb0 * df0, 0.0, 0.0
        b1.origin[0], b1.origin[1], b1.origin[2] = 0.5 * nb1 * df1, 0.0, 0.0

        comb0 = ffi.new("vn_combine_spec *")
        comb1 = ffi.new("vn_combine_spec *")
        if stage0_kind == "INCOH_TREE":
            comb0.kind, comb0.variant, comb0.N, comb0.tree_L = 1, 0, N0, 4
            comb1.kind, comb1.variant, comb1.N = 1, 0, N1
            thr0 = 22.0
            ovf = 1  # drop_lowest
        else:
            comb0.kind, comb0.variant, comb0.N, comb0.delta_minus, comb0.delta_plus = 4, 0, N0, 1, 1
            comb1.kind, comb1.variant, comb1.N, comb1.delta_minus, comb1.delta_plus = 4, 0, N1, 1, 1
            thr0 = 118.0
            ovf = 0  # declare

        sel0 = ffi.new("vn_select_spec *")
        sel0.kind = 1
        sel0.x = thr0
        sel0.cap_per_cluster = 12
        sel0.cap_per_tile = 80
        sel0.overflow = ovf

        def run_pipeline(use_gpu):
            if use_gpu:
                lib.vn_gpu_tile_begin()
                lib.vn_gpu_set_active_backend(3)
                comb0.backend = 3
                comb1.backend = 3
            else:
                lib.vn_gpu_set_active_backend(0)
                comb0.backend = 1
                comb1.backend = 1
            try:
                surv = ffi.new("vn_survivors *")
                cnt = ffi.new("vn_counters *")
                ll.check(lib.vn_combine_full_bank_x(comb0, S0.sp, b0, ffi.NULL, ffi.NULL, sel0, ar, surv, cnt), "s0")
                st = ffi.new("vn_select_stats *")
                ll.check(lib.vn_select_apply(sel0, surv, ar, st, cnt), "sel0")
                ch = ffi.new("vn_templates *")
                ll.check(lib.vn_children(cs, b1, ps, surv, 0, surv.t.n, ar, ch, cnt), "children")
                stat1 = np.empty(ch.n, dtype=np.float32)
                if ch.n > 0:
                    ll.check(lib.vn_combine_list(comb1, S1.sp, ch, ffi.cast("float *", ffi.from_buffer(stat1)), cnt), "s1")
                c0_arr = np.frombuffer(ffi.buffer(ch.c[0], ch.n * 4), dtype=np.int32).copy() if ch.n else np.empty(0, np.int32)
                return surv.t.n, ch.n, c0_arr, stat1
            finally:
                if use_gpu:
                    lib.vn_gpu_set_active_backend(0)
                    lib.vn_gpu_tile_end()

        ns_c, nc_c, c0_c, st1_c = run_pipeline(False)
        ns_g, nc_g, c0_g, st1_g = run_pipeline(True)

        assert ns_c > 0 and nc_c > 0
        assert ns_g == ns_c
        assert nc_g == nc_c
        np.testing.assert_array_equal(c0_g, c0_c)
        np.testing.assert_allclose(st1_g, st1_c, rtol=2e-5, atol=1e-4)
    finally:
        lib.vn_arena_destroy(ar)
