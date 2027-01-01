# SPDX-License-Identifier: GPL-3.0-or-later
"""GPU backend verification suite (workstream G, package G1):
- P1 impl registry (vn_impl_id / count / name / device)
- VRAM 4 GB budget guard & tile residency
- CPU-vs-GPU numerical equality at fp32 tolerance for every ported GPU kernel
- Tier-0 end-to-end agreement with LAL and with CPU on the GPU backend.

All GPU tests skip cleanly on CPU-only builds (GPU=0) so `make test` stays green without a GPU.
"""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, lowlevel

T0_DIR = accept.T0_DIR
T0_PLANS = Path(__file__).resolve().parents[1] / "t0" / "plans"


def _gpu_ll():
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _make_bandseries(ll, arena, n_det=2, n_chan=2, merged=1, n_samp=4096, dt=0.25, seed=7, with_gaps=False):
    rng = np.random.default_rng(seed)
    stride = ((n_samp + 15) // 16) * 16
    re_rows = n_det * n_chan
    w_rows = 3 if merged else 2 * n_det
    n_words = (n_samp + 63) // 64

    re = np.ascontiguousarray(rng.standard_normal((re_rows, stride)).astype(np.float32))
    im = np.ascontiguousarray(rng.standard_normal((re_rows, stride)).astype(np.float32))
    if merged:
        a = rng.uniform(0.2, 0.8, size=stride).astype(np.float32)
        b = rng.uniform(0.2, 0.8, size=stride).astype(np.float32)
        w = np.ascontiguousarray(np.vstack([a * a, b * b, 0.1 * a * b]).astype(np.float32))
    else:
        w = np.ascontiguousarray(rng.uniform(0.2, 0.9, size=(w_rows, stride)).astype(np.float32))
    valid = np.full((n_det, n_words), np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)
    if with_gaps:
        valid[:, 0] = np.uint64(0x00FF00FF00FF00FF)
        if n_words > 4:
            valid[:, 3] = np.uint64(0)

    bs = ll.ffi.new("vn_bandseries *")
    bs.n_det, bs.n_chan, bs.merged = n_det, n_chan, merged
    bs.n_samp, bs.stride = n_samp, stride
    bs.t0_gps = 1368975618.0
    bs.dt = dt
    bs.f_het = 200.0
    bs.ref_time_gps = 1368975618.0 + 0.5 * n_samp * dt
    bs.re = ll.ffi.cast("float *", ll.ffi.from_buffer(re))
    bs.im = ll.ffi.cast("float *", ll.ffi.from_buffer(im))
    bs.weight = ll.ffi.cast("float *", ll.ffi.from_buffer(w))
    bs.valid = ll.ffi.cast("uint64_t *", ll.ffi.from_buffer(valid)) if with_gaps else ll.ffi.NULL
    return bs, (re, im, w, valid)


def test_p1_impl_registry():
    ll = lowlevel.load()
    assert ll.lib.vn_impl_id(b"spectra", b"fstat_seg", b"default") == 0
    cid = ll.lib.vn_impl_id(b"spectra", b"fstat_seg", b"cuda_fstat_seg")
    assert cid > 0
    assert ll.lib.vn_impl_device(b"spectra", b"fstat_seg", 0) == 0
    assert ll.lib.vn_impl_device(b"spectra", b"fstat_seg", cid) == 1
    assert ll.ffi.string(ll.lib.vn_impl_name(b"spectra", b"fstat_seg", cid)) == b"cuda_fstat_seg"
    assert ll.lib.vn_impl_id(b"COH_SEGCOMB", b"rec", b"cuda_segcomb") > 0
    assert ll.lib.vn_impl_id(b"INCOH_DIRECT", b"bcc", b"cuda_slide4") > 0
    assert ll.lib.vn_impl_id(b"INCOH_DIRECT", b"child_batch", b"cuda_child_sorted") > 0
    assert ll.lib.vn_impl_id(b"spectra", b"fstat_seg", b"nonexistent") == -1


@pytest.mark.gpu
def test_gpu_vram_budget():
    ll = _gpu_ll()
    b = ll.lib.vn_gpu_vram_budget()
    assert b >= 64 * (1 << 20)   # live cudaMemGetInfo budget (no 4 GB cap); env cap tested in test_exec_unified.py


@pytest.mark.gpu
@pytest.mark.parametrize("emit,merged,n_det,n_chan,n_col_fd,subbin,phase64,gaps", [
    (0, 1, 1, 2, 1, 0, 0, False),
    (0, 1, 1, 2, 5, 3, 0, True),
    (0, 0, 2, 1, 3, 3, 1, True),
    (1, 1, 1, 2, 1, 0, 0, False),
    (1, 1, 1, 2, 5, 3, 1, True),
    (1, 0, 2, 2, 3, 0, 0, False),
])
@pytest.mark.gpu
def test_gpu_fstat_seg_matches_cpu(emit, merged, n_det, n_chan, n_col_fd, subbin, phase64, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        bs, _keep = _make_bandseries(ll, ar, n_det=n_det, n_chan=n_chan, merged=merged,
                                     n_samp=8192, dt=0.125, seed=17 + emit + n_col_fd, with_gaps=gaps)
        spec = ffi.new("vn_spectra_spec *")
        spec.kind = 4  # VN_SPEC_FSTAT_SEG
        spec.emit = emit
        spec.T_seg = 256.0
        spec.n_seg = 4
        spec.segments.kind = 1  # ALL
        spec.segments.count = 4
        spec.P = 2 if emit == 0 else 4
        spec.n_col_fd = n_col_fd
        spec.n_col_fdd = 1
        spec.pad_bins = 4
        spec.subbin_shift = subbin
        spec.phase64 = phase64

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1] = 199.5, 200.5
        tile.f_c = 200.0
        tile.fd[0], tile.fd[1] = -2e-6, 1e-6
        tile.fd_c = 0.0
        tile.fdd[0], tile.fdd[1] = -1e-11, 1e-11
        tile.fdd_c = 0.0
        tile.band_hz = 1.0

        rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(4711, 0, 0xFFFFFFFF, 2, 0))

        sp_cpu = ffi.new("vn_segspectra *")
        cnt_cpu = ffi.new("vn_counters *")
        lib.vn_gpu_set_active_backend(0)
        lib.vn_gpu_set_resident_mode(0)
        ll.check(lib.vn_spectra(spec, bs, tile, rng, ar, sp_cpu, cnt_cpu), "cpu vn_spectra")

        sp_gpu = ffi.new("vn_segspectra *")
        cnt_gpu = ffi.new("vn_counters *")
        lib.vn_gpu_set_active_backend(3)  # VN_BACKEND_GPU
        lib.vn_gpu_set_resident_mode(0)   # sync back to host for direct comparison
        try:
            ll.check(lib.vn_spectra(spec, bs, tile, rng, ar, sp_gpu, cnt_gpu), "gpu vn_spectra")
        finally:
            lib.vn_gpu_set_active_backend(0)

        assert sp_cpu.n_seg == sp_gpu.n_seg
        assert sp_cpu.n_col == sp_gpu.n_col
        assert sp_cpu.n_bins == sp_gpu.n_bins
        assert sp_cpu.stride == sp_gpu.stride
        assert cnt_cpu.u[5] == cnt_gpu.u[5]  # fft_call
        assert cnt_cpu.u[7] == cnt_gpu.u[7]  # demod_sample
        assert cnt_cpu.u[8] == cnt_gpu.u[8]  # fstat_bin

        n_seg = sp_cpu.n_seg
        abc_cpu = np.frombuffer(ffi.buffer(sp_cpu.abc, n_seg * 3 * 8), dtype=np.float64)
        abc_gpu = np.frombuffer(ffi.buffer(sp_gpu.abc, n_seg * 3 * 8), dtype=np.float64)
        np.testing.assert_allclose(abc_gpu, abc_cpu, rtol=1e-12, atol=1e-12)

        act_cpu = np.frombuffer(ffi.buffer(sp_cpu.seg_active, n_seg), dtype=np.uint8)
        act_gpu = np.frombuffer(ffi.buffer(sp_gpu.seg_active, n_seg), dtype=np.uint8)
        np.testing.assert_array_equal(act_gpu, act_cpu)

        n_floats = n_seg * sp_cpu.n_col * sp_cpu.stride * (4 if emit == 1 else 1)
        d_cpu = np.frombuffer(ffi.buffer(sp_cpu.data, n_floats * 4), dtype=np.float32)
        d_gpu = np.frombuffer(ffi.buffer(sp_gpu.data, n_floats * 4), dtype=np.float32)
        scale = max(1.0, float(np.max(np.abs(d_cpu))))
        max_err = float(np.max(np.abs(d_gpu - d_cpu)))
        assert max_err < 2e-5 * scale, f"max_err={max_err:.3e}, scale={scale:.3e}"
        assert lib.vn_gpu_vram_peak() <= 4000000000
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.skipif(not (T0_DIR / "check_t0.py").exists(), reason="benchmark/T0 not found")
@pytest.mark.gpu
def test_gpu_t0_fstat_seg_matches_cpu_and_lal():
    ll = _gpu_ll()
    refs = {s: accept._as_dict(T0_DIR / "ref" / f"twoF_{s}.npz") for s in ("C", "V")}
    plans = {s: json.loads((T0_PLANS / f"t0_fstat_seg_{s}.plan.json").read_text()) for s in ("C", "V")}
    out_cpu = accept.t0_engine_outputs(plans, run_kw={"lib": str(ll.path), "backend": "avx2"})
    out_gpu = accept.t0_engine_outputs(plans, run_kw={"lib": str(ll.path), "backend": "gpu"})

    rows = accept.t0_check(out_gpu, refs=refs)
    assert accept.all_pass(rows), accept.table_md(rows)

    for k in out_cpu:
        if not k.startswith("twoF_"):
            continue
        a, b = out_cpu[k], out_gpu[k]
        scale = max(1.0, float(np.max(np.abs(a))))
        rel = float(np.max(np.abs(a - b))) / scale
        assert rel < 1e-4, f"{k}: GPU vs CPU max rel diff = {rel:.3e}"


@pytest.mark.gpu
@pytest.mark.parametrize("var,N,G,P,n_col,n_tpl,irregular", [
    (20, 1, 64, 4, 1, 512, False),     # rec, single col, G=64 (coop_g)
    (21, 4, 32, 4, 5, 256, False),     # sincos, multi-col, N=4, G=32
    (20, 16, 8, 4, 3, 1024, False),    # rec, N=16, G=8 (coop_n)
    (20, 1, 128, 4, 1, 10000, False),  # rec, large batch (1t)
    (22, 2, 16, 1, 3, 256, False),     # d4 (P=1)
    (23, 2, 16, 4, 1, 512, False),     # xfft
    (20, 2, 16, 4, 3, 256, True),      # non-uniform t_mid + gaps
])
@pytest.mark.gpu
def test_gpu_coh_segcomb_matches_cpu(var, N, G, P, n_col, n_tpl, irregular):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    rng = np.random.default_rng(100 + var + N + G)
    n_seg = N * G
    n_bins, pad = 256, 16
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    T_seg = 5668.0
    df = 1.0 / (P * T_seg)

    t_mid = (np.arange(n_seg, dtype=np.float64) - 0.5 * (n_seg - 1)) * T_seg
    if irregular:
        t_mid = t_mid + rng.uniform(-0.15 * T_seg, 0.15 * T_seg, size=n_seg)
    col_fd = np.linspace(-2e-9, 2e-9, n_col, dtype=np.float64) if n_col > 1 else np.zeros(1, dtype=np.float64)
    col_fdd = np.zeros(n_col, dtype=np.float64)
    sub = rng.uniform(0.0, 1.0, size=n_seg).astype(np.float64)
    k0 = np.zeros(n_seg, dtype=np.int64)
    act = np.ones(n_seg, dtype=np.uint8)
    if irregular:
        act[::7] = 0
    abc = np.ascontiguousarray(np.tile(np.array([1.2, 0.9, 0.15], dtype=np.float64), (n_seg, 1)))
    data = np.ascontiguousarray((rng.standard_normal((1, n_seg, n_col, stride, 4)) * 0.7).astype(np.float32))

    sp = ffi.new("vn_segspectra *")
    sp.emit = 1  # COMPLEX
    sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = n_seg, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
    sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
    sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
    sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
    sp.abc = ffi.cast("double *", ffi.from_buffer(abc))
    sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
    sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    sp.data = ffi.cast("float *", ffi.from_buffer(data))

    lam_f = np.ascontiguousarray(rng.uniform(24, n_bins - 24, n_tpl) * df)
    lam_fd = np.ascontiguousarray(rng.uniform(-1e-9, 1e-9, n_tpl) if n_col > 1 else np.zeros(n_tpl))
    lam_fdd = np.ascontiguousarray(rng.uniform(-1e-16, 1e-16, n_tpl))
    tpl = ffi.new("vn_templates *")
    tpl.n = tpl.cap = n_tpl
    tpl.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f))
    tpl.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd))
    tpl.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd))

    stat_cpu = np.zeros(n_tpl, dtype=np.float32)
    stat_gpu = np.zeros(n_tpl, dtype=np.float32)
    c_cpu = ffi.new("vn_combine_spec *")
    c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N, c_cpu.G = 2, var, 0, N, G
    c_gpu = ffi.new("vn_combine_spec *")
    c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N, c_gpu.G = 2, var, 3, N, G

    cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
    ll.check(lib.vn_combine_list(c_cpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_cpu)), cnt_cpu), "cpu segcomb")
    ll.check(lib.vn_combine_list(c_gpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu)), cnt_gpu), "gpu segcomb")

    assert cnt_cpu.u[15] == cnt_gpu.u[15]  # template
    scale = max(1.0, float(np.max(np.abs(stat_cpu))))
    max_err = float(np.max(np.abs(stat_gpu - stat_cpu)))
    # xfft shares a block anchor bin across templates so exact bin matches rec (compare GPU against rec for xfft)
    tol = 2e-4 if var != 23 else 5e-2
    if var == 23:
        stat_rec = np.zeros(n_tpl, dtype=np.float32)
        c_rec = ffi.new("vn_combine_spec *")
        c_rec.kind, c_rec.variant, c_rec.backend, c_rec.N, c_rec.G = 2, 20, 0, N, G
        ll.check(lib.vn_combine_list(c_rec, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_rec)), ffi.NULL), "cpu rec")
        max_err = float(np.max(np.abs(stat_gpu - stat_rec)))
        tol = 2e-4
    assert max_err < tol * scale, f"var={var} max_err={max_err:.3e}, scale={scale:.3e}"


@pytest.mark.gpu
@pytest.mark.parametrize("N,G,n_tpl,fd_mode,n_col", [
    (4, 40, 10000, "zero", 1),    # 3-stream async pipeline + k_segcomb_fd0_1d
    (4, 40, 10000, "const", 3),   # 3-stream async pipeline + k_segcomb_1d_nofdd (all_fd_eq != 0)
    (39, 64, 1201, "zero", 1),    # k_segcomb_fd0_2d_n + 4K block sort
    (1, 720, 4500, "zero", 1),    # k_segcomb_fd0_2d_g + k_segcomb_reduce4_babc + 8K block sort
    (8, 90, 4500, "zero", 3),     # k_segcomb_fd0_2d_n + 8K block sort + multi-col cp_fd0
    (19, 120, 1315, "vary", 3),   # k_segcomb_2d_n_chunked (N>=8, G>=32) + dev_assemble_2f_f32
])
@pytest.mark.gpu
def test_gpu_coh_segcomb_fd0_and_pipeline_matches_cpu(N, G, n_tpl, fd_mode, n_col):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    rng = np.random.default_rng(700 + N * 13 + G + n_tpl)
    n_seg = N * G
    n_bins, pad, P = 128, 16, 4
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    T_seg = 5668.0
    df = 1.0 / (P * T_seg)

    t_mid = (np.arange(n_seg, dtype=np.float64) - 0.5 * (n_seg - 1)) * T_seg
    col_fd = np.linspace(-2e-9, 2e-9, n_col, dtype=np.float64) if n_col > 1 else np.zeros(1, dtype=np.float64)
    col_fdd = np.zeros(n_col, dtype=np.float64)
    sub = np.zeros(n_seg, dtype=np.float64)
    k0 = np.full(n_seg, 17, dtype=np.int64)
    act = np.ones(n_seg, dtype=np.uint8)
    abc = np.ascontiguousarray(np.tile(np.array([1.2, 0.9, 0.15], dtype=np.float64), (n_seg, 1)))
    data = np.ascontiguousarray((rng.standard_normal((1, n_seg, n_col, stride, 4)) * 0.5).astype(np.float32))

    sp = ffi.new("vn_segspectra *")
    sp.emit = 1
    sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = n_seg, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
    sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
    sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
    sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
    sp.abc = ffi.cast("double *", ffi.from_buffer(abc))
    sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
    sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    sp.data = ffi.cast("float *", ffi.from_buffer(data))

    # Include out-of-bounds templates too to verify bounds guard on fast path!
    lam_f = np.ascontiguousarray((17 + rng.uniform(16, n_bins - 16, n_tpl)) * df)
    lam_f[0] = -1000.0 * df
    lam_f[-1] = 10000.0 * df
    if fd_mode == "zero":
        lam_fd = np.zeros(n_tpl, dtype=np.float64)
    elif fd_mode == "const":
        lam_fd = np.full(n_tpl, 5.5e-10, dtype=np.float64)
    else:
        lam_fd = np.ascontiguousarray(rng.uniform(-1e-9, 1e-9, n_tpl))
    lam_fdd = np.zeros(n_tpl, dtype=np.float64)

    tpl = ffi.new("vn_templates *")
    tpl.n = tpl.cap = n_tpl
    tpl.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f))
    tpl.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd))
    tpl.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd))

    stat_cpu = np.zeros(n_tpl, dtype=np.float32)
    stat_gpu = np.zeros(n_tpl, dtype=np.float32)
    c_cpu = ffi.new("vn_combine_spec *")
    c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N, c_cpu.G = 2, 20, 0, N, G
    c_gpu = ffi.new("vn_combine_spec *")
    c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N, c_gpu.G = 2, 20, 3, N, G

    ll.check(lib.vn_combine_list(c_cpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_cpu)), ffi.NULL), "cpu")
    ll.check(lib.vn_combine_list(c_gpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu)), ffi.NULL), "gpu")

    assert stat_gpu[0] == 0.0 and stat_gpu[-1] == 0.0
    scale = max(1.0, float(np.max(np.abs(stat_cpu))))
    max_err = float(np.max(np.abs(stat_gpu - stat_cpu)))
    assert max_err < 2e-4 * scale, f"N={N} G={G} mode={fd_mode} max_err={max_err:.3e}, scale={scale:.3e}"


@pytest.mark.gpu
@pytest.mark.skipif(not (T0_DIR / "check_t0.py").exists(), reason="benchmark/T0 not found")
@pytest.mark.gpu
def test_gpu_t0_segcomb_matches_cpu_and_lal():
    ll = _gpu_ll()
    refs = {s: accept._as_dict(T0_DIR / "ref" / f"twoF_{s}.npz") for s in ("C", "V")}
    plans = {s: json.loads((T0_PLANS / f"t0_segcomb_{s}.plan.json").read_text()) for s in ("C", "V")}
    out_cpu = accept.t0_engine_outputs(plans, run_kw={"lib": str(ll.path), "backend": "avx2"})
    out_gpu = accept.t0_engine_outputs(plans, run_kw={"lib": str(ll.path), "backend": "gpu"})

    rows = accept.t0_check(out_gpu, refs=refs)
    assert accept.all_pass(rows), accept.table_md(rows)

    for k in out_cpu:
        if not k.startswith("twoF_"):
            continue
        a, b = out_cpu[k], out_gpu[k]
        scale = max(1.0, float(np.max(np.abs(a))))
        rel = float(np.max(np.abs(a - b))) / scale
        assert rel < 1e-4, f"{k}: GPU vs CPU max rel diff = {rel:.3e}"


@pytest.mark.gpu
@pytest.mark.parametrize("kind_bank,var,N,n_col,f_step_mult,gaps", [
    (0, 1, 32, 4, 1.0, False),   # fftgrid, row, unit stride
    (0, 2, 64, 4, 1.0, True),    # fftgrid, blk64, unit stride + gaps
    (1, 3, 24, 4, 1.0, False),   # a3star, bcc, integer stride (2*0.5 = 1)
    (1, 3, 24, 4, 1.5, False),   # a3star, bcc, integer stride q0=3 (2*1.5 = 3)
    (1, 3, 32, 4, 0.54, True),   # a3star, bcc, fractional 1.08-bin stride (b1e20 style!)
])
@pytest.mark.gpu
def test_gpu_incoh_direct_full_matches_cpu(kind_bank, var, N, n_col, f_step_mult, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        rng = np.random.default_rng(200 + var + N + int(f_step_mult * 100))
        n_bins, pad, P, T_seg = 1024, 16, 2, 5668.0
        stride = ((n_bins + 2 * pad + 15) // 16) * 16
        df = 1.0 / (P * T_seg)

        t_mid = np.ascontiguousarray((np.arange(N, dtype=np.float64) - 0.5 * (N - 1)) * T_seg)
        col_fd = np.ascontiguousarray(np.linspace(-1e-9, 1e-9, n_col, dtype=np.float64))
        col_fdd = np.zeros(n_col, dtype=np.float64)
        sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, size=N).astype(np.float64))
        k0 = np.zeros(N, dtype=np.int64)
        act = np.ones(N, dtype=np.uint8)
        if gaps:
            act[::5] = 0
        data = np.ascontiguousarray(rng.chisquare(4.0, size=(N, n_col, stride)).astype(np.float32))

        sp = ffi.new("vn_segspectra *")
        sp.emit = 0  # POWER
        sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = N, n_col, n_bins, pad, P
        sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
        sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
        sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
        sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
        sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
        sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
        sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
        sp.data = ffi.cast("float *", ffi.from_buffer(data))

        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = kind_bank, 3
        bank.gen[0][0] = f_step_mult * df
        bank.gen[1][1] = 2e-10
        bank.gen[2][2] = 1e-16
        bank.origin[0] = 64.0 * df
        bank.lo[0], bank.hi[0] = 0, 500
        bank.lo[1], bank.hi[1] = 0, 12
        bank.lo[2], bank.hi[2] = 0, 3

        from scipy import stats
        M_act = int(np.sum(act))
        sel = ffi.new("vn_select_spec *")
        sel.kind = 1
        sel.x = float(stats.chi2.isf(5e-3, 4 * max(1, M_act)))

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N = 0, var, 0, N
        c_gpu = ffi.new("vn_combine_spec *")
        c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N = 0, var, 3, N

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu id")
        ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu id")

        assert cnt_cpu.u[15] == cnt_gpu.u[15]  # template
        assert cnt_cpu.u[10] == cnt_gpu.u[10]  # sum_term
        assert out_cpu.t.n == out_gpu.t.n and out_cpu.t.n > 0
        n = out_cpu.t.n
        for d in range(4):
            a = np.frombuffer(ffi.buffer(out_cpu.t.c[d], n * 4), dtype=np.int32)
            b = np.frombuffer(ffi.buffer(out_gpu.t.c[d], n * 4), dtype=np.int32)
            np.testing.assert_array_equal(b, a)
        sc = np.frombuffer(ffi.buffer(out_cpu.stat, n * 4), dtype=np.float32)
        sg = np.frombuffer(ffi.buffer(out_gpu.stat, n * 4), dtype=np.float32)
        np.testing.assert_allclose(sg, sc, rtol=2e-5, atol=1e-4)
    finally:
        lib.vn_arena_destroy(ar)



@pytest.mark.gpu
@pytest.mark.parametrize("N,n_col,n_tpl", [
    (135, 4, 4096),
    (512, 1, 16384),
])
@pytest.mark.gpu
def test_gpu_incoh_direct_list_sorted_matches_cpu(N, n_col, n_tpl):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    rng = np.random.default_rng(300 + N)
    n_bins, pad, P, T_seg = 2048, 16, 2, 5668.0
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    df = 1.0 / (P * T_seg)

    t_mid = np.ascontiguousarray((np.arange(N, dtype=np.float64) - 0.5 * (N - 1)) * T_seg)
    col_fd = np.ascontiguousarray(np.linspace(-2e-9, 2e-9, n_col, dtype=np.float64))
    col_fdd = np.zeros(n_col, dtype=np.float64)
    sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, size=N).astype(np.float64))
    k0 = np.zeros(N, dtype=np.int64)
    act = np.ones(N, dtype=np.uint8)
    data = np.ascontiguousarray(rng.chisquare(4.0, size=(N, n_col, stride)).astype(np.float32))

    sp = ffi.new("vn_segspectra *")
    sp.emit = 0
    sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = N, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
    sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
    sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
    sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
    sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
    sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    sp.data = ffi.cast("float *", ffi.from_buffer(data))

    # Deliberately unsorted random children across all f and fd classes
    lam_f = np.ascontiguousarray(rng.uniform(64, n_bins - 64, n_tpl) * df)
    lam_fd = np.ascontiguousarray(rng.choice(col_fd, size=n_tpl))
    lam_fdd = np.ascontiguousarray(rng.uniform(-1e-17, 1e-17, n_tpl))
    tpl = ffi.new("vn_templates *")
    tpl.n = tpl.cap = n_tpl
    tpl.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f))
    tpl.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd))
    tpl.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd))

    stat_cpu = np.zeros(n_tpl, dtype=np.float32)
    stat_gpu = np.zeros(n_tpl, dtype=np.float32)
    c_cpu = ffi.new("vn_combine_spec *")
    c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N = 0, 4, 0, N
    c_gpu = ffi.new("vn_combine_spec *")
    c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N = 0, 4, 3, N

    cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
    ll.check(lib.vn_combine_list(c_cpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_cpu)), cnt_cpu), "cpu id list")
    ll.check(lib.vn_combine_list(c_gpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu)), cnt_gpu), "gpu id list")

    assert cnt_cpu.u[15] == cnt_gpu.u[15]
    assert cnt_cpu.u[10] == cnt_gpu.u[10]
    np.testing.assert_allclose(stat_gpu, stat_cpu, rtol=3e-5, atol=1e-3)


@pytest.mark.gpu
@pytest.mark.parametrize("taps,merge,fs_over,noise,dechirp,with_gap", [
    (12, True,  1.25, "known",          "tile_centre", False),  # D=1, 12-tap, merged
    (16, False, 1.5,  "known",          "tile_centre", True),   # D=1, 16-tap, unmerged + gap
    (12, True,  1.25, "running_median", "tile_centre", False),  # D=1, running median noise
    (12, True,  1.25, "known",          "none",        False),  # D=1, no dechirp
    (12, False, 1.25, "known",          "tile_centre", False),  # D>1 Kaiser decimation (small band -> wider read halo)
])
@pytest.mark.gpu
def test_gpu_pass_wls_matches_cpu(taps, merge, fs_over, noise, dechirp, with_gap):
    from vernier import bench_probes, plan as planmod
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    # For the 5th case (merge=False, fs_over=1.25, taps=12), use narrow tile_df=0.05 Hz so read halo > fs_out -> D > 1
    tile_df = 0.05 if (taps == 12 and not merge) else 1.0
    T_read = 4 * 1800.0
    p = bench_probes.probe_plan(tile_df, fs_over, T_read, taps=taps, resampler="wls", merge=merge)
    p["data"]["noise"] = noise
    p["prep"]["dechirp"] = dechirp
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    g = cp.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * 1800.0)) - 64
    nb = int(math.ceil((hi - lo) * 1800.0)) + 128
    rng = np.random.default_rng(500 + taps + (1 if merge else 0))
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        t_starts = bench_probes.GPS0 + 1800.0 * np.array([0, 1, 3, 4] if with_gap else [0, 1, 2, 3], dtype=np.float64)
        n_sft = len(t_starts)
        z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * math.sqrt(1800.0 / 4.0)
        arrays.append({"detector": det, "T_sft": 1800.0, "k0": k0, "t_start": t_starts,
                       "bins": z.astype(np.complex64), "sqrt_sn": None})
        timing.append(bench_probes._timing(bench_probes.GPS0 - 600.0, bench_probes.GPS0 + 5 * 1800.0 + 600.0, 10 + X))
    data = lowlevel.Data(ll, {"source": "arrays", "arrays": arrays, "timing": timing, "noise": noise,
                              "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"]})
    prep_cpu = ffi.new("vn_prep_spec *", cp.prep())
    prep_gpu = ffi.new("vn_prep_spec *", cp.prep())
    prep_gpu.resampler_impl = lib.vn_impl_id(b"pass", b"wls", b"cuda_wls")
    assert prep_gpu.resampler_impl > 0
    box = ffi.new("vn_box *", cp.box())
    tile = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(cp.ptr, data.ptr, 0, tile), "vn_plan_tile")

    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        bs_cpu, bs_gpu = ffi.new("vn_bandseries *"), ffi.new("vn_bandseries *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_prep_bandseries(data.ptr, prep_cpu, box, tile, ar, bs_cpu, cnt_cpu), "cpu prep")
        ll.check(lib.vn_prep_bandseries(data.ptr, prep_gpu, box, tile, ar, bs_gpu, cnt_gpu), "gpu prep")

        assert bs_cpu.n_det == bs_gpu.n_det and bs_cpu.n_chan == bs_gpu.n_chan
        assert bs_cpu.n_samp == bs_gpu.n_samp and bs_cpu.stride == bs_gpu.stride
        assert cnt_cpu.u[3] == cnt_gpu.u[3]  # pass_sample

        re_n = bs_cpu.n_det * bs_cpu.n_chan * bs_cpu.stride
        w_n = (3 if bs_cpu.merged else 2 * bs_cpu.n_det) * bs_cpu.stride
        v_n = bs_cpu.n_det * ((bs_cpu.n_samp + 63) // 64)

        re_c = np.frombuffer(ffi.buffer(bs_cpu.re, re_n * 4), dtype=np.float32)
        re_g = np.frombuffer(ffi.buffer(bs_gpu.re, re_n * 4), dtype=np.float32)
        im_c = np.frombuffer(ffi.buffer(bs_cpu.im, re_n * 4), dtype=np.float32)
        im_g = np.frombuffer(ffi.buffer(bs_gpu.im, re_n * 4), dtype=np.float32)
        w_c = np.frombuffer(ffi.buffer(bs_cpu.weight, w_n * 4), dtype=np.float32)
        w_g = np.frombuffer(ffi.buffer(bs_gpu.weight, w_n * 4), dtype=np.float32)
        v_c = np.frombuffer(ffi.buffer(bs_cpu.valid, v_n * 8), dtype=np.uint64)
        v_g = np.frombuffer(ffi.buffer(bs_gpu.valid, v_n * 8), dtype=np.uint64)

        np.testing.assert_array_equal(v_g, v_c)
        np.testing.assert_allclose(w_g, w_c, rtol=1e-5, atol=1e-6)
        scale = max(1.0, float(np.max(np.abs(re_c))), float(np.max(np.abs(im_c))))
        assert float(np.max(np.abs(re_g - re_c))) < 2e-4 * scale
        assert float(np.max(np.abs(im_g - im_c))) < 2e-4 * scale
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("mode", [0, 1])
def test_gpu_pass_wls_span_decim_matches_cpu(mode):
    """GPU D > 1 Kaiser decimation on base_sliced/zoom spans matches CPU vn_x_prep_bandseries_span_mode."""
    from vernier import bench_probes, plan as planmod
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    tile_df = 0.05  # narrow band => D > 1 Kaiser decimation
    T_read = 6 * 1800.0
    p = bench_probes.probe_plan(tile_df, 1.25, T_read, taps=12, resampler="wls", merge=True)
    p["data"]["noise"] = "known"
    p["prep"]["dechirp"] = "tile_centre"
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    g = cp.tile(0)
    lo, hi = g["read_lo_hz"], g["read_hi_hz"]
    k0 = int(math.floor(lo * 1800.0)) - 64
    nb = int(math.ceil((hi - lo) * 1800.0)) + 128
    rng = np.random.default_rng(777 + mode)
    arrays, timing = [], []
    for X, det in enumerate(("H1", "L1")):
        t_starts = bench_probes.GPS0 + 1800.0 * np.arange(6, dtype=np.float64)
        z = (rng.standard_normal((6, nb)) + 1j * rng.standard_normal((6, nb))) * math.sqrt(1800.0 / 4.0)
        arrays.append({"detector": det, "T_sft": 1800.0, "k0": k0, "t_start": t_starts,
                       "bins": z.astype(np.complex64), "sqrt_sn": None})
        timing.append(bench_probes._timing(bench_probes.GPS0 - 1200.0, bench_probes.GPS0 + 7 * 1800.0 + 1200.0, 20 + X))
    data = lowlevel.Data(ll, {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
                              "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"]})
    prep_cpu = ffi.new("vn_prep_spec *", cp.prep())
    prep_gpu = ffi.new("vn_prep_spec *", cp.prep())
    prep_gpu.resampler_impl = lib.vn_impl_id(b"pass", b"wls", b"cuda_wls")
    assert prep_gpu.resampler_impl > 0
    box = ffi.new("vn_box *", cp.box())
    tile = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(cp.ptr, data.ptr, 0, tile), "vn_plan_tile")

    import ctypes, os
    cdll = ctypes.CDLL(os.environ.get("VERNIER_LIB") or str(ROOT / "build" / "libvernier.so"))
    fn_span = cdll.vn_x_prep_bandseries_span_mode
    fn_span.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
                        ctypes.c_double, ctypes.c_double, ctypes.c_int,
                        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    fn_span.restype = ctypes.c_int

    def _p(x):
        return int(ffi.cast("uintptr_t", x))

    # Mode 0: sub-span inside data; Mode 1: span extending slightly outside data
    t_lo = bench_probes.GPS0 + (1800.0 if mode == 0 else -600.0)
    t_hi = bench_probes.GPS0 + (5 * 1800.0 if mode == 0 else 6 * 1800.0 + 600.0)
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        bs_cpu, bs_gpu = ffi.new("vn_bandseries *"), ffi.new("vn_bandseries *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(fn_span(_p(data.ptr), _p(prep_cpu), _p(box), _p(tile), t_lo, t_hi, mode, _p(ar), _p(bs_cpu), _p(cnt_cpu)), "cpu span")
        ll.check(fn_span(_p(data.ptr), _p(prep_gpu), _p(box), _p(tile), t_lo, t_hi, mode, _p(ar), _p(bs_gpu), _p(cnt_gpu)), "gpu span")
        assert bs_cpu.n_samp == bs_gpu.n_samp and bs_cpu.t0_gps == bs_gpu.t0_gps
        re_n = bs_cpu.n_det * bs_cpu.n_chan * bs_cpu.stride
        v_n = bs_cpu.n_det * ((bs_cpu.n_samp + 63) // 64)
        np.testing.assert_array_equal(
            np.frombuffer(ffi.buffer(bs_gpu.valid, v_n * 8), dtype=np.uint64),
            np.frombuffer(ffi.buffer(bs_cpu.valid, v_n * 8), dtype=np.uint64),
        )
        re_c = np.frombuffer(ffi.buffer(bs_cpu.re, re_n * 4), dtype=np.float32)
        re_g = np.frombuffer(ffi.buffer(bs_gpu.re, re_n * 4), dtype=np.float32)
        im_c = np.frombuffer(ffi.buffer(bs_cpu.im, re_n * 4), dtype=np.float32)
        im_g = np.frombuffer(ffi.buffer(bs_gpu.im, re_n * 4), dtype=np.float32)
        scale = max(1.0, float(np.max(np.abs(re_c))), float(np.max(np.abs(im_c))))
        assert float(np.max(np.abs(re_g - re_c))) < 2e-4 * scale
        assert float(np.max(np.abs(im_g - im_c))) < 2e-4 * scale
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("kind,impl_name,n_col_fd,P,pad_bins,subbin,sc_R,gaps", [
    (0, b"cuda_fft_seg", 1, 2, 4, 3, 0, False),  # fft_seg
    (0, b"cuda_fft_seg", 3, 2, 4, 0, 0, True),   # fft_seg + multi-col + gaps
    (1, b"cuda_dib",     1, 2, 4, 0, 0, False),  # dib even pad
    (1, b"cuda_dib",     1, 2, 5, 3, 0, True),   # dib odd pad + subbin + gaps
    (2, b"cuda_h4",      1, 2, 4, 3, 0, False),  # h4 even pad
    (2, b"cuda_h4",      1, 2, 3, 0, 0, True),   # h4 odd pad + gaps
    (3, b"cuda_sc_a",    4, 2, 4, 3, 0, False),  # sc_a auto R, 4 cols
    (3, b"cuda_sc_a",    3, 2, 5, 3, 2, True),   # sc_a fixed R=2, odd pad + gaps
])
@pytest.mark.gpu
def test_gpu_spectra_pow_matches_cpu(kind, impl_name, n_col_fd, P, pad_bins, subbin, sc_R, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        bs, _keep = _make_bandseries(ll, ar, n_det=2, n_chan=1, merged=0,
                                     n_samp=8192, dt=0.125, seed=70 + kind + pad_bins, with_gaps=gaps)
        k_names = [b"fft_seg", b"dib", b"h4", b"sc_a"]
        spec_cpu = ffi.new("vn_spectra_spec *")
        spec_cpu.kind, spec_cpu.emit = kind, 0
        spec_cpu.T_seg, spec_cpu.n_seg = 256.0, 4
        spec_cpu.segments.kind, spec_cpu.segments.count = 1, 4
        spec_cpu.P, spec_cpu.n_col_fd, spec_cpu.n_col_fdd = P, n_col_fd, 1
        spec_cpu.pad_bins, spec_cpu.sc_R, spec_cpu.subbin_shift = pad_bins, sc_R, subbin

        spec_gpu = ffi.new("vn_spectra_spec *", spec_cpu[0])
        spec_gpu.impl = lib.vn_impl_id(b"spectra", k_names[kind], impl_name)
        assert spec_gpu.impl > 0

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1], tile.f_c = 199.0, 201.0, 200.0
        tile.band_hz = 2.0
        tile.fd[0], tile.fd[1], tile.fd_c = -1e-6, 1e-6, 0.0
        rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(1234, 0, 0xFFFFFFFF, 2, 0))

        sp_cpu, sp_gpu = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_spectra(spec_cpu, bs, tile, rng, ar, sp_cpu, cnt_cpu), "cpu pow spec")
        ll.check(lib.vn_spectra(spec_gpu, bs, tile, rng, ar, sp_gpu, cnt_gpu), "gpu pow spec")

        assert sp_cpu.n_seg == sp_gpu.n_seg and sp_cpu.n_col == sp_gpu.n_col
        assert sp_cpu.n_bins == sp_gpu.n_bins and sp_cpu.stride == sp_gpu.stride
        assert cnt_cpu.u[7] == cnt_gpu.u[7]  # fft_call or sc_tap
        n_floats = sp_cpu.n_seg * sp_cpu.n_col * sp_cpu.stride
        a = np.frombuffer(ffi.buffer(sp_cpu.data, n_floats * 4), dtype=np.float32)
        b = np.frombuffer(ffi.buffer(sp_gpu.data, n_floats * 4), dtype=np.float32)
        scale = max(1.0, float(np.max(np.abs(a))))
        max_err = float(np.max(np.abs(a - b)))
        assert max_err < 2e-5 * scale, f"kind={kind} max_err={max_err:.3e}, scale={scale:.3e}"
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("var,L,G_inc,Ms,n_fd,n_fdd,gaps", [
    (10, 2, 1, 0, 6,   1, False),  # fdmt L=2
    (10, 6, 1, 0, 128, 1, True),   # fdmt L=6 + gaps
    (11, 5, 2, 0, 64,  1, False),  # mc_fdmt L=5 G_inc=2
    (12, 6, 1, 1, 80,  5, False),  # cs_fdmt L=6 Ms=1 (3 fine fdd per coarse layer)
    (12, 6, 1, 2, 80,  7, True),   # cs_fdmt L=6 Ms=2 + wraps + gaps
])
@pytest.mark.gpu
def test_gpu_incoh_tree_matches_cpu(var, L, G_inc, Ms, n_fd, n_fdd, gaps):
    from scipy import stats
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        M_seg = (1 << L) * G_inc
        n_bins, pad, P, T_seg = 2048, 64, 2, 5668.0
        stride = ((n_bins + 2 * pad + 15) // 16) * 16
        df = 1.0 / (P * T_seg)
        dt_leaf = G_inc * T_seg
        rng = np.random.default_rng(700 + var + L + Ms)

        t_mid = np.ascontiguousarray(np.array([(s // G_inc) * dt_leaf for s in range(M_seg)], dtype=np.float64))
        col_fd = np.zeros(1, dtype=np.float64)
        col_fdd = np.zeros(1, dtype=np.float64)
        sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, size=M_seg).astype(np.float64))
        k0 = np.zeros(M_seg, dtype=np.int64)
        act = np.ones(M_seg, dtype=np.uint8)
        if gaps:
            act[::9] = 0
        data = np.ascontiguousarray(rng.chisquare(4.0, size=(M_seg, 1, stride)).astype(np.float32))

        sp = ffi.new("vn_segspectra *")
        sp.emit = 0
        sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = M_seg, 1, n_bins, pad, P
        sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
        sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
        sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
        sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
        sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
        sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
        sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
        sp.data = ffi.cast("float *", ffi.from_buffer(data))

        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = 3, 3  # rect_fmean
        bank.gen[0][0] = df
        bank.gen[1][1] = -df / max(1, (1 << L) - 1) / dt_leaf
        bank.gen[2][2] = 1e-16
        bank.origin[0] = 64.0 * df
        bank.lo[0], bank.hi[0] = 0, 1500
        bank.lo[1], bank.hi[1] = 0, n_fd
        bank.lo[2], bank.hi[2] = 0, n_fdd

        M_act = int(np.sum(act))
        sel = ffi.new("vn_select_spec *")
        sel.kind = 1
        sel.x = float(stats.chi2.isf(5e-3, 4 * max(1, M_act)))

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N = 1, var, 0, M_seg
        c_cpu.tree_L, c_cpu.tree_G_inc, c_cpu.tree_Ms, c_cpu.tree_TF = L, G_inc, Ms, 512
        c_gpu = ffi.new("vn_combine_spec *", c_cpu[0])
        c_gpu.backend = 3
        c_gpu.impl = lib.vn_impl_id(b"INCOH_TREE", b"cs_fdmt" if var == 12 else b"fdmt",
                                    b"cuda_cs_fdmt" if var == 12 else b"cuda_fdmt")
        assert c_gpu.impl > 0

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu tree")
        ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu tree")

        assert cnt_cpu.u[15] == cnt_gpu.u[15]  # template
        assert out_cpu.t.n == out_gpu.t.n and out_cpu.t.n > 0
        n = out_cpu.t.n
        for d in range(4):
            a = np.frombuffer(ffi.buffer(out_cpu.t.c[d], n * 4), dtype=np.int32)
            b = np.frombuffer(ffi.buffer(out_gpu.t.c[d], n * 4), dtype=np.int32)
            np.testing.assert_array_equal(b, a)
        sc = np.frombuffer(ffi.buffer(out_cpu.stat, n * 4), dtype=np.float32)
        sg = np.frombuffer(ffi.buffer(out_gpu.stat, n * 4), dtype=np.float32)
        np.testing.assert_allclose(sg, sc, rtol=2e-5, atol=1e-4)
    finally:
        lib.vn_arena_destroy(ar)



@pytest.mark.gpu
@pytest.mark.parametrize("N,d_minus,d_plus,J,J_cells,gaps", [
    (15, 1, 1, 0, 0, False),  # SHV fast path (b1e08 panel shape style)
    (12, 2, 3, 0, 0, True),   # asymmetric window + gaps
    (10, 1, 2, 1, 12, False), # J=1 single glitch jump (GPU van Herk path)
])
@pytest.mark.gpu
def test_gpu_maxplus_matches_cpu(N, d_minus, d_plus, J, J_cells, gaps):
    from scipy import stats
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        n_bins, pad, P, T_seg = 4096, 32, 2, 25860.0
        stride = ((n_bins + 2 * pad + 15) // 16) * 16
        df = 1.0 / (P * T_seg)
        rng = np.random.default_rng(900 + N + d_minus + J * 10)

        t_mid = np.ascontiguousarray((np.arange(N, dtype=np.float64) - 0.5 * (N - 1)) * T_seg)
        col_fd = np.zeros(1, dtype=np.float64)
        col_fdd = np.zeros(1, dtype=np.float64)
        sub = np.zeros(N, dtype=np.float64)
        k0 = np.zeros(N, dtype=np.int64)
        act = np.ones(N, dtype=np.uint8)
        if gaps:
            act[4] = 0
        data = np.ascontiguousarray(rng.chisquare(4.0, size=(N, 1, stride)).astype(np.float32))

        sp = ffi.new("vn_segspectra *")
        sp.emit = 0
        sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = N, 1, n_bins, pad, P
        sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
        sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
        sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
        sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
        sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
        sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
        sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
        sp.data = ffi.cast("float *", ffi.from_buffer(data))

        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = 0, 1
        bank.gen[0][0] = df
        bank.origin[0] = 32.0 * df
        bank.lo[0], bank.hi[0] = 0, 3800

        M_act = int(np.sum(act))
        sel = ffi.new("vn_select_spec *")
        sel.kind = 1
        sel.x = float(stats.chi2.isf(1e-2, 4 * max(1, M_act))) + 10.0 * (d_minus + d_plus + J * 2)

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N = 4, 40, 0, N
        c_cpu.delta_minus, c_cpu.delta_plus, c_cpu.J, c_cpu.J_cells = d_minus, d_plus, J, J_cells
        c_gpu = ffi.new("vn_combine_spec *", c_cpu[0])
        c_gpu.backend = 3
        c_gpu.impl = lib.vn_impl_id(b"MAXPLUS_TRACK", b"vanherk", b"cuda_maxplus")
        assert c_gpu.impl > 0

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu mp")
        ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu mp")

        assert cnt_cpu.u[15] == cnt_gpu.u[15]  # template
        assert out_cpu.t.n == out_gpu.t.n and out_cpu.t.n > 0
        n = out_cpu.t.n
        for d in range(4):
            a = np.frombuffer(ffi.buffer(out_cpu.t.c[d], n * 4), dtype=np.int32)
            b = np.frombuffer(ffi.buffer(out_gpu.t.c[d], n * 4), dtype=np.int32)
            np.testing.assert_array_equal(b, a)
        sc = np.frombuffer(ffi.buffer(out_cpu.stat, n * 4), dtype=np.float32)
        sg = np.frombuffer(ffi.buffer(out_gpu.stat, n * 4), dtype=np.float32)
        np.testing.assert_allclose(sg, sc, rtol=2e-5, atol=1e-4)
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("emit,wide,merged,gaps", [
    (1, False, 1, True),   # complex narrow survivor requests (mb<=4096), merged + gaps
    (1, False, 1, False),  # complex narrow survivor requests (mb<=4096), merged gap-free fused B=4
    (0, False, 1, False),  # power narrow survivor requests (mb<=4096), merged gap-free fused B=4
    (0, False, 0, False),  # power narrow requests, 2 detectors unmerged
    (1, True,  1, False),  # complex wide full-band request (mb>4096, wide_1to1 + extract_c4)
])
@pytest.mark.gpu
def test_gpu_zoom_lazy_matches_cpu(emit, wide, merged, gaps):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        n_det = 1 if merged else 2
        n_samp = 16384 if wide else 32768
        stride = ((n_samp + 15) // 16) * 16
        dt = 0.05
        T_seg = n_samp * dt
        P = 2
        rng = np.random.default_rng(1200 + emit * 10 + int(wide) * 5 + merged)

        re = np.ascontiguousarray(rng.normal(size=(n_det * 2, stride)).astype(np.float32))
        im = np.ascontiguousarray(rng.normal(size=(n_det * 2, stride)).astype(np.float32))
        if merged:
            a2 = np.abs(rng.normal(1.0, 0.2, size=stride)).astype(np.float32) + 0.5
            b2 = np.abs(rng.normal(1.0, 0.2, size=stride)).astype(np.float32) + 0.5
            ab = (rng.normal(0.0, 0.2, size=stride)).astype(np.float32)
            weight = np.ascontiguousarray(np.vstack([a2, b2, ab]))
        else:
            weight = np.ascontiguousarray((rng.normal(0.8, 0.2, size=(n_det * 2, stride)) + 0.5).astype(np.float32))
        n_words = (n_samp + 63) // 64
        valid = np.full((n_det, n_words), np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)
        if gaps:
            valid[:, 5:12] = np.uint64(0)

        bs = ffi.new("vn_bandseries *")
        bs.n_det, bs.n_chan, bs.merged = n_det, 2, merged
        bs.n_samp, bs.stride = n_samp, stride
        bs.dt, bs.f_het = dt, 200.0
        bs.t0_gps, bs.ref_time_gps = 1000000.0, 1000000.0 + 0.5 * T_seg
        bs.re = ffi.cast("float *", ffi.from_buffer(re))
        bs.im = ffi.cast("float *", ffi.from_buffer(im))
        bs.weight = ffi.cast("float *", ffi.from_buffer(weight))
        bs.valid = ffi.cast("uint64_t *", ffi.from_buffer(valid))

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1], tile.f_c = 199.0, 201.0, 200.0
        tile.fd[0], tile.fd[1], tile.fd_c = -1e-9, 1e-9, 0.0
        tile.fdd[0], tile.fdd[1], tile.fdd_c = 0.0, 0.0, 0.0

        spec_cpu = ffi.new("vn_spectra_spec *")
        spec_cpu.kind = 5  # VN_SPEC_ZOOM
        spec_cpu.emit = emit
        spec_cpu.T_seg = T_seg
        spec_cpu.P = P
        spec_cpu.n_seg = 1
        spec_cpu.n_col_fd = 1
        spec_cpu.n_col_fdd = 1
        spec_cpu.pad_bins = 8
        spec_cpu.lazy = 1
        spec_gpu = ffi.new("vn_spectra_spec *", spec_cpu[0])
        spec_gpu.impl = lib.vn_impl_id(b"spectra", b"zoom", b"cuda_zoom")
        assert spec_gpu.impl > 0

        if wide:
            n_req = 1
            reqs = ffi.new("vn_spectra_request[]", 1)
            reqs[0].seg, reqs[0].col, reqs[0].bin_lo, reqs[0].bin_hi = 0, 0, -2500, 2500
        else:
            n_req = 4
            reqs = ffi.new("vn_spectra_request[]", n_req)
            for i, c in enumerate([-800, -120, 45, 720]):
                reqs[i].seg, reqs[i].col, reqs[i].bin_lo, reqs[i].bin_hi = 0, 0, c - 8, c + 8

        sp_cpu, sp_gpu = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_spectra_lazy(spec_cpu, bs, tile, reqs, n_req, ar, sp_cpu, cnt_cpu), "cpu zoom")
        ll.check(lib.vn_spectra_lazy(spec_gpu, bs, tile, reqs, n_req, ar, sp_gpu, cnt_gpu), "gpu zoom")

        assert sp_cpu.n_bins == sp_gpu.n_bins and sp_cpu.stride == sp_gpu.stride
        assert sp_cpu.seg_active[0] == sp_gpu.seg_active[0] == 1
        np.testing.assert_allclose(
            [sp_gpu.abc[0], sp_gpu.abc[1], sp_gpu.abc[2]],
            [sp_cpu.abc[0], sp_cpu.abc[1], sp_cpu.abc[2]],
            rtol=1e-10, atol=1e-10,
        )
        n_floats = sp_cpu.n_seg * sp_cpu.n_col * sp_cpu.stride * (4 if emit == 1 else 1)
        ac = np.frombuffer(ffi.buffer(sp_cpu.data, n_floats * 4), dtype=np.float32)
        ag = np.frombuffer(ffi.buffer(sp_gpu.data, n_floats * 4), dtype=np.float32)
        scale = float(np.max(np.abs(ac)))
        assert scale > 0.0
        np.testing.assert_allclose(ag, ac, rtol=2e-4, atol=1e-4 * scale)
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("plan_rel", [
    "tests/t1/i10/lf128.plan.json",
    "tests/t1/i40k/p6.plan.json",
])
@pytest.mark.gpu
def test_gpu_e2e_t1_wls_tile_matches_cpu(tmp_path, plan_rel):
    """End-to-end GPU-resident tile execution (prep/wls -> spectra -> multi-stage combine) vs CPU AVX2."""
    import json as _json
    import math as _math
    from vernier import bench_probes as bp, plan as planmod
    from vernier.run import run as _run

    ll = _gpu_ll()
    plan_path = Path(__file__).resolve().parents[2] / plan_rel
    if not plan_path.exists():
        pytest.skip(f"{plan_rel} not available")
    plan = _json.loads(plan_path.read_text())
    plan["prep"]["resampler"] = {"kind": "wls", "taps": 12}
    # Lower intermediate/final thresholds on pure noise so candidates flow through every stage without cap saturation
    if len(plan["stages"]) == 3:
        plan["stages"][0]["select"]["kind"] = "fixed"
        plan["stages"][0]["select"]["x"] = 610.0
        plan["stages"][0]["select"].pop("q", None)
        plan["stages"][1]["select"]["x"] = 80.0
        plan["stages"][2]["select"]["x"] = 45.0

    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    tile_id = cp.n_tiles() // 2
    T_read = float(plan["data"]["T_read"])
    w = plan["data"]["window_gps"]
    w0 = 0.5 * (float(w[0]) + float(w[1])) - 0.5 * T_read - bp.T_SFT
    tg = cp.tile(tile_id)
    k0 = int(_math.floor(tg["read_lo_hz"] * bp.T_SFT)) - 2
    nb = int(_math.ceil((tg["read_hi_hz"] - tg["read_lo_hz"]) * bp.T_SFT)) + 5
    n_sft = int(_math.ceil(T_read / bp.T_SFT)) + 2

    rng = np.random.default_rng(17)
    arrays, timing = [], []
    for X, det in enumerate(plan["data"]["detectors"]):
        z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * _math.sqrt(bp.T_SFT / 4.0)
        arrays.append({"detector": det, "T_sft": bp.T_SFT, "k0": k0,
                       "t_start": w0 + bp.T_SFT * np.arange(n_sft),
                       "bins": z.astype(np.complex64), "sqrt_sn": None})
        timing.append(bp._timing(w0 - 1200.0, w0 + n_sft * bp.T_SFT + 1200.0, 3 + X))
    data = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": list(plan["data"]["detectors"])}

    res_cpu = _run(plan, data, uncertified=True, nthreads=1, out_dir=tmp_path / "cpu",
                   tiles=[tile_id], lib=str(ll.path), backend="avx2")
    res_gpu = _run(plan, data, uncertified=True, nthreads=1, out_dir=tmp_path / "gpu",
                   tiles=[tile_id], lib=str(ll.path), backend="gpu")

    assert res_gpu.tiles[0]["counters"]["prep"]["ns"]["resample"] > 0.0
    cc = np.sort(np.asarray(res_cpu.candidates["stat"], dtype=np.float64))[::-1]
    cg = np.sort(np.asarray(res_gpu.candidates["stat"], dtype=np.float64))[::-1]
    assert len(cc) > 0 and len(cg) > 0
    # Top candidates match within fp32 tolerance (boundary candidates right at threshold may differ by <=1%)
    k_cmp = min(5, len(cc), len(cg))
    np.testing.assert_allclose(cg[:k_cmp], cc[:k_cmp], rtol=2e-4, atol=1e-3)


@pytest.mark.gpu
@pytest.mark.parametrize("N,G,n_col,n_tpl", [
    (69, 2, 3, 2048),    # k_segcomb_2d_n_chunked_unif_g2
    (32, 3, 3, 2048),    # k_segcomb_2d_n_chunked_gen_g234<3>
    (16, 4, 3, 2048),    # k_segcomb_2d_n_chunked_gen_g234<4>
    (12, 12, 3, 2048),   # k_segcomb_2d_n_chunked_unif_gen (G=12)
    (9, 16, 3, 2048),    # k_segcomb_2d_n_chunked_unif_gen (G=16)
    (4, 36, 3, 2048),    # k_segcomb_2d_n_chunked_unif_gen (G=36, cubic phase drift guard)
    (1, 144, 1, 131072), # k_segcomb_2d_n_chunked_unif_gen (G=144, n_chunks=1)
])
def test_gpu_coh_segcomb_uniform_fdd_matches_cpu(N, G, n_col, n_tpl):
    """Verify uniform-time G=2,3,4 and G>=5 fdd!=0 coherent-combine kernels match CPU within ROUNDING."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    rng = np.random.default_rng(2000 + N * 13 + G * 7)
    n_seg = N * G
    n_bins, pad, P = 256, 16, 4
    stride = ((n_bins + 2 * pad + 15) // 16) * 16
    T_seg = 5668.0
    df = 1.0 / (P * T_seg)

    t_mid = (np.arange(n_seg, dtype=np.float64) - 0.5 * (n_seg - 1)) * T_seg
    col_fd = np.linspace(-2e-9, 2e-9, n_col, dtype=np.float64) if n_col > 1 else np.zeros(1, dtype=np.float64)
    col_fdd = np.zeros(n_col, dtype=np.float64)
    sub = rng.uniform(0.0, 1.0, size=n_seg).astype(np.float64)
    k0 = np.zeros(n_seg, dtype=np.int64)
    act = np.ones(n_seg, dtype=np.uint8)
    abc = np.ascontiguousarray(np.tile(np.array([1.2, 0.9, 0.15], dtype=np.float64), (n_seg, 1)))
    data = np.ascontiguousarray((rng.standard_normal((1, n_seg, n_col, stride, 4)) * 0.7).astype(np.float32))

    sp = ffi.new("vn_segspectra *")
    sp.emit = 1
    sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = n_seg, n_col, n_bins, pad, P
    sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
    sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
    sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
    sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
    sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
    sp.abc = ffi.cast("double *", ffi.from_buffer(abc))
    sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
    sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
    sp.data = ffi.cast("float *", ffi.from_buffer(data))

    lam_f = np.ascontiguousarray(rng.uniform(24, n_bins - 24, n_tpl) * df)
    lam_fd = np.ascontiguousarray(rng.uniform(-1e-9, 1e-9, n_tpl) if n_col > 1 else np.zeros(n_tpl))
    lam_fdd = np.ascontiguousarray(rng.uniform(-1e-15, 1e-15, n_tpl))
    tpl = ffi.new("vn_templates *")
    tpl.n = tpl.cap = n_tpl
    tpl.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f))
    tpl.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd))
    tpl.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd))

    stat_gpu = np.zeros(n_tpl, dtype=np.float32)
    c_gpu = ffi.new("vn_combine_spec *")
    c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N, c_gpu.G = 2, 20, 3, N, G
    ll.check(lib.vn_combine_list(c_gpu, sp, tpl, ffi.cast("float *", ffi.from_buffer(stat_gpu)), ffi.NULL), "gpu")

    n_chk = min(n_tpl, 2048)
    tpl_c = ffi.new("vn_templates *")
    tpl_c.n = tpl_c.cap = n_chk
    tpl_c.lam[0] = ffi.cast("double *", ffi.from_buffer(lam_f[:n_chk]))
    tpl_c.lam[1] = ffi.cast("double *", ffi.from_buffer(lam_fd[:n_chk]))
    tpl_c.lam[2] = ffi.cast("double *", ffi.from_buffer(lam_fdd[:n_chk]))
    stat_cpu = np.zeros(n_chk, dtype=np.float32)
    c_cpu = ffi.new("vn_combine_spec *")
    c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N, c_cpu.G = 2, 20, 0, N, G
    ll.check(lib.vn_combine_list(c_cpu, sp, tpl_c, ffi.cast("float *", ffi.from_buffer(stat_cpu)), ffi.NULL), "cpu")

    scale = max(1.0, float(np.max(np.abs(stat_cpu))))
    rel_scale = float(np.max(np.abs(stat_cpu - stat_gpu[:n_chk]))) / scale
    rel_pt = float(np.max(np.abs(stat_cpu - stat_gpu[:n_chk]) / np.maximum(np.abs(stat_cpu), 1.0)))
    assert rel_scale < 5e-5, f"N={N} G={G}: rel_scale={rel_scale:.3e}"
    assert rel_pt < 1e-4, f"N={N} G={G}: rel_pt={rel_pt:.3e}"


@pytest.mark.gpu
def test_gpu_a3star_orient111_matches_cpu():
    """Verify [111]-oriented A3* stage-0 bank (q0=1 and q0=3) executes identically on GPU vs CPU."""
    import math as _math
    from pathlib import Path
    from vernier import bench_probes as bp, plan as planmod
    root = Path(__file__).resolve().parents[2]
    ll = _gpu_ll()
    plan_base = json.loads((root / "examples/plans/i100_s24a.plan.json").read_text())
    for P, q0 in ((4, 1), (8, 3)):
        p = json.loads(json.dumps(plan_base))
        p["spectra"][0]["P"] = P
        p["stages"][0]["bank"]["orient"] = "111"
        p["stages"][0]["bank"]["f_stride_q0"] = q0
        p["stages"][0]["bank"].pop("contraction", None)
        p["prep"]["tile"] = {"df_hz": 0.01, "halo_hz": "auto"}
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        tid = cp.n_tiles() // 2
        tg = cp.tile(tid)
        T_read = float(p["data"]["T_read"])
        w = p["data"]["window_gps"]
        w0 = 0.5 * (float(w[0]) + float(w[1])) - 0.5 * T_read - bp.T_SFT
        k0 = int(_math.floor(tg["read_lo_hz"] * bp.T_SFT)) - 4
        nb = int(_math.ceil((tg["read_hi_hz"] - tg["read_lo_hz"]) * bp.T_SFT)) + 9
        n_sft = int(_math.ceil(T_read / bp.T_SFT)) + 2
        rng = np.random.default_rng(700 + q0)
        arrays, timing = [], []
        for X, det in enumerate(p["data"]["detectors"]):
            z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * _math.sqrt(bp.T_SFT / 4.0)
            arrays.append({"detector": det, "T_sft": bp.T_SFT, "k0": k0,
                           "t_start": w0 + bp.T_SFT * np.arange(n_sft),
                           "bins": z.astype(np.complex64), "sqrt_sn": None})
            timing.append(bp._timing(w0 - 1200.0, w0 + n_sft * bp.T_SFT + 1200.0, 11 + X))
        desc = {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
                "sqrt_sn_known": [1.0] * len(arrays), "detectors": list(p["data"]["detectors"])}
        data = lowlevel.Data(ll, desc)
        flags = int(ll.lib.VN_EXEC_UNCERTIFIED)
        r_cpu = lowlevel.execute_tile(ll, cp, data, tile=tid, flags=flags, backend="avx2", nthreads=1)
        r_gpu = lowlevel.execute_tile(ll, cp, data, tile=tid, flags=flags, backend="gpu", nthreads=1)
        assert int(r_gpu["conformance"]["evaluated"][0]) == int(r_cpu["conformance"]["evaluated"][0])
        assert int(r_gpu["conformance"]["evaluated"][0]) > 0
        sv_c = int(r_cpu["conformance"]["survivors"][0])
        sv_g = int(r_gpu["conformance"]["survivors"][0])
        assert abs(sv_g - sv_c) <= max(2, int(1e-4 * sv_c))


@pytest.mark.gpu
def test_gpu_incoh_direct_deint_guard_q3_matches_cpu():
    """Verify q0_stride=3 de-interleave guard (n_cls >= 64) runs cleanly and matches CPU within fp32 rounding."""
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        rng = np.random.default_rng(929)
        N, n_col, n_bins, pad, P, T_seg = 48, 4, 2048, 16, 8, 5668.0
        stride = ((n_bins + 2 * pad + 15) // 16) * 16
        df = 1.0 / (P * T_seg)
        t_mid = np.ascontiguousarray((np.arange(N, dtype=np.float64) - 0.5 * (N - 1)) * T_seg)
        col_fd = np.ascontiguousarray(np.linspace(-1e-9, 1e-9, n_col, dtype=np.float64))
        col_fdd = np.zeros(n_col, dtype=np.float64)
        sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, size=N).astype(np.float64))
        k0 = np.zeros(N, dtype=np.int64)
        act = np.ones(N, dtype=np.uint8)
        data = np.ascontiguousarray(rng.chisquare(4.0, size=(N, n_col, stride)).astype(np.float32))

        sp = ffi.new("vn_segspectra *")
        sp.emit = 0
        sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = N, n_col, n_bins, pad, P
        sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
        sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
        sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
        sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
        sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
        sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
        sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
        sp.data = ffi.cast("float *", ffi.from_buffer(data))

        # n_cls = (17 * 5) = 85 >= 64 triggers GPU q0_stride=3 de-interleave path (k_incoh_deint_sp + k_incoh_slide4)
        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = 1, 3
        bank.gen[0][0] = 1.5 * df  # 2 * 1.5 = q0_stride 3
        bank.gen[1][1] = 1e-10
        bank.gen[2][2] = 5e-17
        bank.origin[0] = 64.0 * df
        bank.lo[0], bank.hi[0] = 0, 500
        bank.lo[1], bank.hi[1] = 0, 16
        bank.lo[2], bank.hi[2] = 0, 4

        from scipy import stats
        sel = ffi.new("vn_select_spec *")
        sel.kind = 1
        sel.x = float(stats.chi2.isf(5e-3, 4 * N))

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N = 0, 3, 0, N
        c_gpu = ffi.new("vn_combine_spec *")
        c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N = 0, 3, 3, N

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu q3")
        ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu q3")
        assert cnt_cpu.u[15] == cnt_gpu.u[15] and cnt_cpu.u[15] > 0
        assert abs(out_gpu.t.n - out_cpu.t.n) <= max(2, int(1e-4 * out_cpu.t.n))
        assert out_gpu.t.n > 0
    finally:
        lib.vn_arena_destroy(ar)


@pytest.mark.gpu
@pytest.mark.parametrize("with_sat", [False, True])
def test_gpu_incoh_direct_u8_screen_exact(monkeypatch, with_sat):
    """Exact bit-identical GPU uint8 screen tier (both CHECK_SAT=0 and CHECK_SAT=1) vs CPU on q0=3 blk_full4."""
    monkeypatch.setenv("VERNIER_GPU_U8_SCREEN", "1")
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        rng = np.random.default_rng(1042 + int(with_sat))
        N, n_col, n_bins, pad, P, T_seg = 48, 4, 8192, 16, 8, 5668.0
        stride = ((n_bins + 2 * pad + 15) // 16) * 16
        df = 1.0 / (P * T_seg)
        t_mid = np.ascontiguousarray((np.arange(N, dtype=np.float64) - 0.5 * (N - 1)) * T_seg)
        col_fd = np.ascontiguousarray(np.linspace(-1e-9, 1e-9, n_col, dtype=np.float64))
        col_fdd = np.zeros(n_col, dtype=np.float64)
        sub = np.ascontiguousarray(rng.uniform(0.0, 1.0, size=N).astype(np.float64))
        k0 = np.zeros(N, dtype=np.int64)
        act = np.ones(N, dtype=np.uint8)
        data = np.ascontiguousarray(rng.chisquare(4.0, size=(N, n_col, stride)).astype(np.float32))
        if with_sat:
            # Inject huge spikes (> 63.75) that saturate uint8 to 255 and trigger CHECK_SAT=1 replay
            data[5, 1, 1500] = 200.0
            data[20, 2, 3000] = 350.0

        sp = ffi.new("vn_segspectra *")
        sp.emit = 0
        sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = N, n_col, n_bins, pad, P
        sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
        sp.t_mid = ffi.cast("double *", ffi.from_buffer(t_mid))
        sp.col_fd = ffi.cast("double *", ffi.from_buffer(col_fd))
        sp.col_fdd = ffi.cast("double *", ffi.from_buffer(col_fdd))
        sp.subbin_u = ffi.cast("double *", ffi.from_buffer(sub))
        sp.k0 = ffi.cast("int64_t *", ffi.from_buffer(k0))
        sp.seg_active = ffi.cast("uint8_t *", ffi.from_buffer(act))
        sp.data = ffi.cast("float *", ffi.from_buffer(data))

        # nk_col = 2048 -> exercises blk_full4 (1024-bin tiles) + q0_stride=3 deint + k_incoh_slide4_u8
        bank = ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = 1, 3
        bank.gen[0][0] = 1.5 * df  # 2 * 1.5 = q0_stride 3
        bank.gen[1][1] = 1e-10
        bank.gen[2][2] = 5e-17
        bank.origin[0] = 64.0 * df
        bank.lo[0], bank.hi[0] = 0, 4096
        bank.lo[1], bank.hi[1] = 0, 16
        bank.lo[2], bank.hi[2] = 0, 4

        from scipy import stats
        sel = ffi.new("vn_select_spec *")
        sel.kind = 1
        sel.x = float(stats.chi2.isf(1e-3, 4 * N))

        c_cpu = ffi.new("vn_combine_spec *")
        c_cpu.kind, c_cpu.variant, c_cpu.backend, c_cpu.N = 0, 3, 0, N
        c_gpu = ffi.new("vn_combine_spec *")
        c_gpu.kind, c_gpu.variant, c_gpu.backend, c_gpu.N = 0, 3, 3, N

        out_cpu, out_gpu = ffi.new("vn_survivors *"), ffi.new("vn_survivors *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_combine_full_bank_x(c_cpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_cpu, cnt_cpu), "cpu")
        ll.check(lib.vn_combine_full_bank_x(c_gpu, sp, bank, ffi.NULL, ffi.NULL, sel, ar, out_gpu, cnt_gpu), "gpu u8")
        assert cnt_cpu.u[15] == cnt_gpu.u[15] and out_cpu.t.n > 0
        assert out_gpu.t.n == out_cpu.t.n, f"u8 screen mismatch (with_sat={with_sat}): GPU={out_gpu.t.n} vs CPU={out_cpu.t.n}"
        n = out_cpu.t.n
        for d in range(3):
            np.testing.assert_array_equal(
                np.frombuffer(ffi.buffer(out_gpu.t.c[d], n * 4), dtype=np.int32),
                np.frombuffer(ffi.buffer(out_cpu.t.c[d], n * 4), dtype=np.int32),
            )
        sg = np.frombuffer(ffi.buffer(out_gpu.stat, n * 4), dtype=np.float32)
        sc = np.frombuffer(ffi.buffer(out_cpu.stat, n * 4), dtype=np.float32)
        np.testing.assert_allclose(sg, sc, rtol=1e-6, atol=1e-5)
    finally:
        lib.vn_arena_destroy(ar)
