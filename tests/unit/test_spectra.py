# SPDX-License-Identifier: GPL-3.0-or-later
"""Unit tests for coherent spectra providers (C kernels + Python model twins).

Validates:
  1. All 7 twins registered in vernier.twins.REGISTRY, null_tail & miss_law (float + 160-bit arb).
  2. Exact integer agreement: C kernel vn_counters == Python twin counts() for all 7 kinds.
  3. AVX2 (libvernier.so) == scalar (libvernier_scalar.so) across all 7 kinds.
  4. SC-A capture >= 0.988 (bins) and >= 0.759 (half-bins), plus C vs numpy reference.
  5. Exact Exp(1) (1-det stat/2) and chi2_4 (2-det / F-stat) null KS tests WITH GAPS.
  6. Tier-0 checks 1-3 against LAL reference (bandseries_s0.npz + twoF_{C,V}.npz) for coh_span and fstat_seg.
"""
import ctypes
import json
import math
import os
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

from vernier import twins
import vernier.twins_spectra as ts  # registers all 7 spectra twins

ROOT = Path(__file__).resolve().parents[2]
T0_DIR = Path(os.environ.get("VERNIER_T0_DIR", "benchmark/T0"))

VN_NUNITS = 19
VN_FFT_NCLASS = 160
VN_NPRIM = 10
VN_MAX_DET = 8
VN_ROW_PAD_FLOATS = 16

VN_SPEC_FFT_SEG = 0
VN_SPEC_DIB = 1
VN_SPEC_H4 = 2
VN_SPEC_SC_A = 3
VN_SPEC_FSTAT_SEG = 4
VN_SPEC_ZOOM = 5
VN_SPEC_COH_SPAN = 6

VN_EMIT_POWER = 0
VN_EMIT_COMPLEX = 1

VN_SHIFT_NONE = 0
VN_SHIFT_PER_SEGMENT = 3

VN_SEGSEL_CENTRAL = 0
VN_SEGSEL_ALL = 1
VN_SEGSEL_LIST = 2

VN_U_FFT_CALL = 5
VN_U_SC_TAP = 6
VN_U_DEMOD_SAMPLE = 7
VN_U_FSTAT_BIN = 8
VN_U_ZOOM_SAMPLE = 9

VN_RNG_SUBBIN_SHIFT = 2
VN_RNG_TILE_BOX = 0xFFFFFFFF


class _VnCounters(ctypes.Structure):
    _fields_ = [
        ("u", ctypes.c_uint64 * VN_NUNITS),
        ("fft_calls", ctypes.c_uint64 * VN_FFT_NCLASS),
        ("ns", ctypes.c_double * VN_NPRIM),
    ]


class _VnRngStream(ctypes.Structure):
    _fields_ = [
        ("key", ctypes.c_uint32 * 2),
        ("ctr2", ctypes.c_uint32),
        ("ctr3", ctypes.c_uint32),
    ]


class _VnSegSel(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int32),
        ("count", ctypes.c_int32),
        ("list", ctypes.POINTER(ctypes.c_int32)),
    ]


class _VnSpectraSpec(ctypes.Structure):
    _fields_ = [
        ("index", ctypes.c_int32),
        ("kind", ctypes.c_int32),
        ("emit", ctypes.c_int32),
        ("T_seg", ctypes.c_double),
        ("n_seg", ctypes.c_int32),
        ("segments", _VnSegSel),
        ("P", ctypes.c_int32),
        ("n_col_fd", ctypes.c_int32),
        ("n_col_fdd", ctypes.c_int32),
        ("pad_bins", ctypes.c_int32),
        ("sc_R", ctypes.c_int32),
        ("storage", ctypes.c_int32),
        ("subbin_shift", ctypes.c_int32),
        ("rng_stream", ctypes.c_uint32),
        ("lazy", ctypes.c_int32),
        ("read_factor", ctypes.c_double),
        ("phase64", ctypes.c_int32),
        ("impl", ctypes.c_int32),
        ("min_valid_frac", ctypes.c_double),   # ABI 4 (full struct: the C side reads these fields)
        ("antenna", ctypes.c_int32),           # ABI 5 detector combination
        ("keep_n", ctypes.c_int32),            # ABI 5 additive keep mask
        ("keep_mask", ctypes.POINTER(ctypes.c_int32)),
        ("weight_n", ctypes.c_int32),          # ABI 5 additive per-term weights
        ("term_weight", ctypes.POINTER(ctypes.c_float)),
        ("col_shift", ctypes.c_int32),         # ABI 5 additive per-segment fd-column shift
    ]


class _VnTileGeom(ctypes.Structure):
    _fields_ = [
        ("id", ctypes.c_int64),
        ("f", ctypes.c_double * 2),
        ("fd", ctypes.c_double * 2),
        ("fdd", ctypes.c_double * 2),
        ("f_c", ctypes.c_double),
        ("fd_c", ctypes.c_double),
        ("fdd_c", ctypes.c_double),
        ("band_hz", ctypes.c_double),
        ("read_lo_hz", ctypes.c_double),
        ("read_hi_hz", ctypes.c_double),
        ("sky_patch", ctypes.c_int32),
    ]


class _VnBandseries(ctypes.Structure):
    _fields_ = [
        ("n_det", ctypes.c_int32),
        ("n_chan", ctypes.c_int32),
        ("merged", ctypes.c_int32),
        ("n_samp", ctypes.c_int64),
        ("stride", ctypes.c_int64),
        ("t0_gps", ctypes.c_double),
        ("dt", ctypes.c_double),
        ("f_het", ctypes.c_double),
        ("ref_time_gps", ctypes.c_double),
        ("scale", ctypes.c_double * VN_MAX_DET),
        ("re", ctypes.c_void_p),
        ("im", ctypes.c_void_p),
        ("weight", ctypes.c_void_p),
        ("valid", ctypes.c_void_p),
    ]


class _VnSegspectra(ctypes.Structure):
    _fields_ = [
        ("emit", ctypes.c_int32),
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
        ("t_mid", ctypes.c_void_p),
        ("col_fd", ctypes.c_void_p),
        ("col_fdd", ctypes.c_void_p),
        ("subbin_u", ctypes.c_void_p),
        ("abc", ctypes.c_void_p),
        ("k0", ctypes.c_void_p),
        ("seg_active", ctypes.c_void_p),
        ("data", ctypes.c_void_p),
        ("col_fd_u", ctypes.c_void_p),
        ("col_dfd", ctypes.c_double),
    ]


class _VnSpectraRequest(ctypes.Structure):
    _fields_ = [
        ("seg", ctypes.c_int32),
        ("col", ctypes.c_int32),
        ("bin_lo", ctypes.c_int64),
        ("bin_hi", ctypes.c_int64),
    ]


def _load_lib(name="libvernier.so"):
    env_lib = os.environ.get("VERNIER_LIB")
    if env_lib:
        p = Path(env_lib)
        lib_path = p if name == "libvernier.so" else (p.parent / name)
    else:
        lib_path = ROOT / "build" / name
    lib = ctypes.CDLL(str(lib_path))
    lib.vn_arena_create.argtypes = [ctypes.c_size_t, ctypes.POINTER(ctypes.c_void_p)]
    lib.vn_arena_create.restype = ctypes.c_int
    lib.vn_arena_destroy.argtypes = [ctypes.c_void_p]
    lib.vn_arena_used.argtypes = [ctypes.c_void_p]
    lib.vn_arena_used.restype = ctypes.c_size_t
    lib.vn_rng_stream_make.argtypes = [
        ctypes.c_uint64, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_int, ctypes.c_uint32
    ]
    lib.vn_rng_stream_make.restype = _VnRngStream
    lib.vn_spectra.argtypes = [
        ctypes.POINTER(_VnSpectraSpec), ctypes.POINTER(_VnBandseries), ctypes.POINTER(_VnTileGeom),
        ctypes.POINTER(_VnRngStream), ctypes.c_void_p, ctypes.POINTER(_VnSegspectra),
        ctypes.POINTER(_VnCounters),
    ]
    lib.vn_spectra.restype = ctypes.c_int
    lib.vn_spectra_fft_size.argtypes = [
        ctypes.POINTER(_VnSpectraSpec), ctypes.POINTER(_VnTileGeom), ctypes.c_double
    ]
    lib.vn_spectra_fft_size.restype = ctypes.c_int64
    lib.vn_spectra_lazy.argtypes = [
        ctypes.POINTER(_VnSpectraSpec), ctypes.POINTER(_VnBandseries), ctypes.POINTER(_VnTileGeom),
        ctypes.POINTER(_VnSpectraRequest), ctypes.c_int64, ctypes.c_void_p,
        ctypes.POINTER(_VnSegspectra), ctypes.POINTER(_VnCounters),
    ]
    lib.vn_spectra_lazy.restype = ctypes.c_int
    return lib


@pytest.fixture(scope="module")
def libs():
    return _load_lib("libvernier.so"), _load_lib("libvernier_scalar.so")


def _pack_valid(mask_bool):
    """Pack boolean [n_det, n_samp] into uint64 bitmask [n_det, ceil(n_samp/64)]."""
    n_det, n_samp = mask_bool.shape
    n_words = (n_samp + 63) // 64
    out = np.zeros((n_det, n_words), dtype=np.uint64)
    for d in range(n_det):
        idx = np.flatnonzero(mask_bool[d])
        for bit in range(64):
            sel = idx[(idx & 63) == bit]
            if sel.size:
                out[d, sel >> 6] |= np.uint64(1) << np.uint64(bit)
    return np.ascontiguousarray(out)


def _make_bs_arrays(z, weight=None, valid_mask=None, t0_gps=0.0, dt=1.0, f_het=200.0, ref_time_gps=None):
    """Build _VnBandseries from complex64 array z of shape (n_det, n_chan, n_samp)."""
    z = np.asarray(z, dtype=np.complex64)
    n_det, n_chan, n_samp = z.shape
    stride = ((n_samp + VN_ROW_PAD_FLOATS - 1) // VN_ROW_PAD_FLOATS) * VN_ROW_PAD_FLOATS
    re = np.zeros((n_det, n_chan, stride), dtype=np.float32)
    im = np.zeros((n_det, n_chan, stride), dtype=np.float32)
    re[:, :, :n_samp] = z.real
    im[:, :, :n_samp] = z.imag
    re = np.ascontiguousarray(re)
    im = np.ascontiguousarray(im)

    w_arr = None
    if weight is not None:
        w_arr = np.zeros((n_det, 2, stride), dtype=np.float32)
        w_arr[:, :, :n_samp] = np.asarray(weight, dtype=np.float32)
        w_arr = np.ascontiguousarray(w_arr)

    v_arr = _pack_valid(valid_mask) if valid_mask is not None else None

    bs = _VnBandseries()
    bs.n_det = n_det
    bs.n_chan = n_chan
    bs.merged = 0
    bs.n_samp = n_samp
    bs.stride = stride
    bs.t0_gps = float(t0_gps)
    bs.dt = float(dt)
    bs.f_het = float(f_het)
    bs.ref_time_gps = float(t0_gps + 0.5 * n_samp * dt) if ref_time_gps is None else float(ref_time_gps)
    for i in range(n_det):
        bs.scale[i] = 1.0
    bs.re = re.ctypes.data
    bs.im = im.ctypes.data
    bs.weight = w_arr.ctypes.data if w_arr is not None else 0
    bs.valid = v_arr.ctypes.data if v_arr is not None else 0
    return bs, (re, im, w_arr, v_arr)


def _extract_segspectra(out):
    n_seg, n_col, stride = out.n_seg, out.n_col, out.stride
    if out.emit == VN_EMIT_COMPLEX:
        arr = np.ctypeslib.as_array((ctypes.c_float * (n_seg * n_col * stride * 4)).from_address(out.data))
        data = arr.reshape(n_seg, n_col, stride, 4).copy()
    else:
        arr = np.ctypeslib.as_array((ctypes.c_float * (n_seg * n_col * stride)).from_address(out.data))
        data = arr.reshape(n_seg, n_col, stride).copy()
    abc = np.ctypeslib.as_array((ctypes.c_double * (n_seg * 3)).from_address(out.abc)).reshape(n_seg, 3).copy()
    k0 = np.ctypeslib.as_array((ctypes.c_int64 * n_seg).from_address(out.k0)).copy()
    t_mid = np.ctypeslib.as_array((ctypes.c_double * n_seg).from_address(out.t_mid)).copy()
    subbin_u = np.ctypeslib.as_array((ctypes.c_double * n_seg).from_address(out.subbin_u)).copy()
    col_fd = np.ctypeslib.as_array((ctypes.c_double * n_col).from_address(out.col_fd)).copy()
    seg_active = np.ctypeslib.as_array((ctypes.c_uint8 * n_seg).from_address(out.seg_active)).copy()
    return {
        "data": data, "abc": abc, "k0": k0, "t_mid": t_mid,
        "subbin_u": subbin_u, "col_fd": col_fd, "seg_active": seg_active,
        "n_bins": out.n_bins, "pad_bins": out.pad_bins, "P": out.P, "T_seg": out.T_seg,
    }


def _counters_to_dict(cnt):
    units = {
        "fft_call": int(cnt.u[VN_U_FFT_CALL]),
        "sc_tap": int(cnt.u[VN_U_SC_TAP]),
        "demod_sample": int(cnt.u[VN_U_DEMOD_SAMPLE]),
        "fstat_bin": int(cnt.u[VN_U_FSTAT_BIN]),
        "zoom_sample": int(cnt.u[VN_U_ZOOM_SAMPLE]),
    }
    fft_calls = {cls: int(cnt.fft_calls[cls]) for cls in range(VN_FFT_NCLASS) if cnt.fft_calls[cls] > 0}
    return units, fft_calls


def _run_c(lib, sp, bs, tile, rng=None, reqs=None):
    arena = ctypes.c_void_p()
    assert lib.vn_arena_create(64 << 20, ctypes.byref(arena)) == 0
    out = _VnSegspectra()
    cnt = _VnCounters()
    try:
        if reqs is None:
            rc = lib.vn_spectra(
                ctypes.byref(sp), ctypes.byref(bs), ctypes.byref(tile),
                ctypes.byref(rng) if rng is not None else None,
                arena, ctypes.byref(out), ctypes.byref(cnt),
            )
        else:
            req_arr = (_VnSpectraRequest * len(reqs))(*(_VnSpectraRequest(*r) for r in reqs))
            rc = lib.vn_spectra_lazy(
                ctypes.byref(sp), ctypes.byref(bs), ctypes.byref(tile),
                req_arr, len(reqs), arena, ctypes.byref(out), ctypes.byref(cnt),
            )
        assert rc == 0, f"vn_spectra failed with rc={rc}"
        res = _extract_segspectra(out)
        used = int(lib.vn_arena_used(arena))
        units, fft_calls = _counters_to_dict(cnt)
    finally:
        lib.vn_arena_destroy(arena)
    return res, units, fft_calls, used


# -------------------------------------------------------------------------------------------------- 1. Twins registry
def test_twins_registered_and_laws():
    expected = ("fft_seg", "dib", "h4", "sc_a", "fstat_seg", "zoom", "coh_span")
    for k in expected:
        cls = twins.twin_for(k)
        assert cls.kind == k

    # Float vs 160-bit arb null_tail and miss_law
    spec = {
        "kind": "h4", "emit": "power", "T_seg": 4096.0,
        "segments": {"select": "all", "count": 4}, "P": 1, "cols": {"fd": 1, "fdd": 1}, "pad_bins": 2,
    }
    ctx = {"dt": 1.0, "n_det": 2, "x": 12.0, "tile": {"f": [199.9, 200.1], "fd": [0.0, 0.0], "fdd": [0.0, 0.0]}}
    tw = twins.twin_for("h4")(spec, ctx)
    p_f = tw.null_tail(12.0, exact=False)
    p_a = tw.null_tail(12.0, exact=True)
    assert float(p_a.lower()) <= p_f <= float(p_a.upper()) or abs(float(p_a) - p_f) < 1e-14

    m_f = tw.miss_law(30.0, 0.5, exact=False)
    m_a = tw.miss_law(30.0, 0.5, exact=True)
    assert abs(float(m_a["miss_prob"]) - m_f["miss_prob"]) < 1e-10
    assert abs(m_f["half_peak"] - 80.0 / (9.0 * math.pi ** 2)) < 1e-6
    assert m_f["worst_m1"] >= 0.783  # N1 Lemma FI H4_DET worst-case M=1 capture 0.7833

    dib_cap = twins.twin_for("dib")({**spec, "kind": "dib"}, ctx).capture_bounds()
    assert abs(dib_cap["half_peak"] - 8.0 / (math.pi ** 2)) < 1e-6
    assert abs(dib_cap["worst_m1"] - 0.7478) < 0.001


def test_abi2_fft_size_matches_twin(libs):
    """ABI 2 (B4): C vn_spectra_fft_size matches Python twins_spectra.spectra_fft_size and prefers 5-smooth sizes."""
    lib_avx2, lib_scal = libs
    cases = [
        ("fft_seg", VN_SPEC_FFT_SEG, 2601.0, 1, 1.0, 3072),    # 9*17^2 -> 3*2^10
        ("fft_seg", VN_SPEC_FFT_SEG, 10000.0, 1, 1.0, 10240),  # -> 5*2^11
        ("fstat_seg", VN_SPEC_FSTAT_SEG, 25920.0, 2, 1.0, 65536),  # 51840 -> 2^16
        ("sc_a", VN_SPEC_SC_A, 4608.0, 2, 1.0, 4608),          # exact 9*2^9 preserved, internal P_fft=1
        ("dib", VN_SPEC_DIB, 4096.0, 1, 1.0, 4096),
        ("h4", VN_SPEC_H4, 3543.0, 1, 1.0, 4096),
        ("coh_span", VN_SPEC_COH_SPAN, 86400.0, 2, 512.0 / 1800.0, 49152),  # 3*2^14 exact
        ("zoom", VN_SPEC_ZOOM, 1024.0, 4, 1.0, 4096),
    ]
    for kind_name, kind_c, T_seg, P, fs, expected_n in cases:
        sp = _VnSpectraSpec()
        sp.kind = kind_c
        sp.T_seg = T_seg
        sp.P = P
        n_a = int(lib_avx2.vn_spectra_fft_size(ctypes.byref(sp), None, fs))
        n_s = int(lib_scal.vn_spectra_fft_size(ctypes.byref(sp), None, fs))
        n_py = ts.spectra_fft_size({"kind": kind_name, "T_seg": T_seg, "P": P}, fs)
        assert n_a == expected_n and n_s == expected_n and n_py == expected_n
    assert int(lib_avx2.vn_spectra_fft_size(None, None, 1.0)) == -1


# -------------------------------------------------------------------------------------------------- 2. AVX2 == scalar + Twin counts
@pytest.mark.parametrize(
    "kind_name,kind_c,emit_c,n_chan,P,n_col_fd,subbin,lazy",
    [
        ("fft_seg", VN_SPEC_FFT_SEG, VN_EMIT_POWER, 1, 2, 1, True, False),
        ("dib", VN_SPEC_DIB, VN_EMIT_POWER, 1, 1, 1, True, False),
        ("h4", VN_SPEC_H4, VN_EMIT_POWER, 1, 1, 1, True, False),
        ("sc_a", VN_SPEC_SC_A, VN_EMIT_POWER, 1, 1, 4, True, False),
        ("fstat_seg", VN_SPEC_FSTAT_SEG, VN_EMIT_POWER, 2, 2, 3, False, False),
        ("fstat_seg", VN_SPEC_FSTAT_SEG, VN_EMIT_COMPLEX, 2, 4, 2, False, False),
        ("coh_span", VN_SPEC_COH_SPAN, VN_EMIT_POWER, 2, 2, 3, False, False),
        ("coh_span", VN_SPEC_COH_SPAN, VN_EMIT_POWER, 2, 2, 2, False, True),
        ("zoom", VN_SPEC_ZOOM, VN_EMIT_POWER, 1, 2, 2, False, True),
        ("zoom", VN_SPEC_ZOOM, VN_EMIT_POWER, 2, 2, 2, False, True),
    ],
)
def test_avx2_vs_scalar_and_twin_counts(libs, kind_name, kind_c, emit_c, n_chan, P, n_col_fd, subbin, lazy):
    lib_avx2, lib_scal = libs
    rng_np = np.random.default_rng(101 + kind_c * 17 + emit_c)
    n_seg = 1 if kind_c == VN_SPEC_COH_SPAN else 4
    Nseg = 1024
    Ntot = n_seg * Nseg
    dt = 1.0
    z = ((rng_np.standard_normal((2, n_chan, Ntot)) + 1j * rng_np.standard_normal((2, n_chan, Ntot))) / math.sqrt(2)).astype(np.complex64)
    w = None
    if n_chan == 2:
        t = np.arange(Ntot, dtype=np.float64)
        w = np.zeros((2, 2, Ntot), dtype=np.float32)
        for d in range(2):
            w[d, 0] = 0.7 * np.cos(2 * np.pi * t / 1024.0 + d) + 0.2
            w[d, 1] = 0.6 * np.sin(2 * np.pi * t / 1024.0 + d) - 0.1
            z[d, 0] *= w[d, 0]
            z[d, 1] *= w[d, 1]

    bs, _keep = _make_bs_arrays(z, weight=w, dt=dt, f_het=200.0)
    fd_hi = 0.0
    fd_lo = -3.0 / (Nseg * Nseg) if n_col_fd > 1 else 0.0
    tile = _VnTileGeom()
    tile.f[:] = (199.85, 200.15)
    tile.fd[:] = (fd_lo, fd_hi)
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = 200.0

    sp = _VnSpectraSpec()
    sp.kind = kind_c
    sp.emit = emit_c
    sp.T_seg = float(Nseg) * dt
    sp.n_seg = n_seg
    sp.segments.kind = VN_SEGSEL_ALL
    sp.segments.count = n_seg
    sp.P = P
    sp.n_col_fd = n_col_fd
    sp.n_col_fdd = 1
    sp.pad_bins = 4
    sp.subbin_shift = VN_SHIFT_PER_SEGMENT if (subbin and not lazy) else VN_SHIFT_NONE
    sp.lazy = 1 if lazy else 0

    c_rng = lib_avx2.vn_rng_stream_make(4711, 0, VN_RNG_TILE_BOX, VN_RNG_SUBBIN_SHIFT, 0) if (subbin and not lazy) else None
    reqs = [(0, 0, -16, 16), (0, n_col_fd - 1, -12, 12)] if lazy else None

    res_a, u_a, fft_a, used_a = _run_c(lib_avx2, sp, bs, tile, rng=c_rng, reqs=reqs)
    res_s, u_s, fft_s, used_s = _run_c(lib_scal, sp, bs, tile, rng=c_rng, reqs=reqs)

    # 1) AVX2 == scalar
    assert u_a == u_s
    assert fft_a == fft_s
    assert used_a == used_s
    denom = np.maximum(np.abs(res_s["data"]), 1.0)
    max_rel = float(np.max(np.abs(res_a["data"] - res_s["data"]) / denom))
    assert max_rel < 5e-5, f"{kind_name}: AVX2 vs scalar max_rel={max_rel}"

    # 2) Counted C units == Python twin counts (exact!)
    spec_dict = {
        "kind": kind_name,
        "emit": "complex" if emit_c == VN_EMIT_COMPLEX else "power",
        "T_seg": float(Nseg) * dt,
        "segments": {"select": "all", "count": n_seg},
        "P": P,
        "cols": {"fd": n_col_fd, "fdd": 1},
        "pad_bins": 4,
        "subbin_shift": "per_segment" if (subbin and not lazy) else "none",
        "lazy": lazy,
    }
    # Pass realized u_fft so bin span matches C exactly when subbin shifts are active
    u_fft_realized = None
    if subbin and not lazy:
        if kind_name in ("dib", "h4", "sc_a"):
            u_fft_realized = [0.5 * (float(res_a["subbin_u"][s]) + (int(res_a["k0"][s]) & 1)) for s in range(n_seg)]
        else:
            u_fft_realized = [float(res_a["subbin_u"][s]) for s in range(n_seg)]
    ctx = {
        "dt": dt, "n_det": 2, "n_samp": Ntot, "t0_gps": 0.0, "ref_time_gps": 0.5 * Ntot * dt,
        "tile": {"f": [199.85, 200.15], "fd": [fd_lo, fd_hi], "fdd": [0.0, 0.0], "f_het": 200.0},
        "is_fstat": (n_chan == 2),
    }
    if u_fft_realized is not None:
        ctx["u_fft"] = u_fft_realized
    if reqs is not None:
        ctx["requests"] = reqs
    tw = twins.twin_for(kind_name)(spec_dict, ctx)
    tw_cnt = tw.counts()
    assert u_a == tw_cnt["units"], f"{kind_name}: C units {u_a} != twin {tw_cnt['units']}"
    assert fft_a == tw_cnt["fft_calls"], f"{kind_name}: C fft_calls {fft_a} != twin {tw_cnt['fft_calls']}"
    if not lazy:
        assert used_a <= tw.memory_bytes() + 512


# -------------------------------------------------------------------------------------------------- 3. SC-A capture + ref
def test_sc_a_capture_and_reference(libs):
    lib_avx2, _ = libs
    # (a) Certified SC-A capture bounds across I40K columns (h = 4608, ncol = 2; h = 9216, ncol = 4)
    tau = 330.0 * 365.25 * 86400.0
    fdmax = 500.5 / tau
    for T_seg, ncol in ((4608.0, 2), (9216.0, 4)):
        Dc = fdmax / ncol
        fdc = -fdmax + (np.arange(ncol) + 0.5) * Dc
        hw_y = 0.5 * Dc * T_seg * T_seg + 0.01
        N_eval = 1024
        dt_eval = T_seg / N_eval
        for c_idx, fd_c in enumerate(fdc):
            yc = fd_c * T_seg * T_seg
            ny = max(21, int(math.ceil(2.0 * hw_y / 0.02)) + 1)
            # Default plan rule (Rx = 1): rigorous certified lower bound >= 0.759 half-bin, >= 0.988 bin
            R1 = ts.sc_a_r_rule(yc, 0)
            b1 = ts.sc_a_capture_bounds(N_eval, fd_c, hw_y, R1, dt=dt_eval, nx=201, ny=ny)
            assert b1["bin_ratio_min"] >= 0.988, f"T={T_seg} c={c_idx} R={R1}: bin_ratio_min={b1['bin_ratio_min']}"
            assert b1["half_lb"] >= 0.759, f"T={T_seg} c={c_idx} R={R1}: half_lb={b1['half_lb']}"

    # (b) C vn_spectra(SC_A) matches numpy sc_a_taps reference to < 2e-5 relative
    N = 4608
    ncol = 2
    rng_np = np.random.default_rng(77)
    z = ((rng_np.standard_normal((2, 1, N)) + 1j * rng_np.standard_normal((2, 1, N))) / math.sqrt(2)).astype(np.complex64)
    mask = np.ones((2, N), dtype=bool)
    mask[0, 500:1200] = False
    mask[1, 2000:2600] = False
    z[0, 0, ~mask[0]] = 0.0
    z[1, 0, ~mask[1]] = 0.0
    bs, _keep = _make_bs_arrays(z, valid_mask=mask, dt=1.0, f_het=500.0)

    tile = _VnTileGeom()
    tile.f[:] = (500.0 - 0.05, 500.0 + 0.05)
    tile.fd[:] = (-fdmax, 0.0)
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = 500.0

    sp = _VnSpectraSpec()
    sp.kind = VN_SPEC_SC_A
    sp.emit = VN_EMIT_POWER
    sp.T_seg = float(N)
    sp.n_seg = 1
    sp.segments.kind = VN_SEGSEL_ALL
    sp.segments.count = 1
    sp.P = 1
    sp.n_col_fd = ncol
    sp.n_col_fdd = 1
    sp.pad_bins = 2

    res, _, _, _ = _run_c(lib_avx2, sp, bs, tile)
    XH = np.fft.fft(z[0, 0].astype(np.complex128))
    XL = np.fft.fft(z[1, 0].astype(np.complex128))
    k_fft_lo = int(res["k0"][0]) // 2
    nk = res["n_bins"] // 2
    ks = k_fft_lo + np.arange(nk)
    for c_idx in range(ncol):
        fd_c = float(res["col_fd"][c_idx])
        R = ts.sc_a_r_rule(fd_c * N * N, 0)
        g, h = ts.sc_a_taps(N, fd_c, R, dt=1.0)
        Wb, Wh = ts.sc_a_windows(N, g, h)
        ebH = float(np.sum(np.abs(Wb[mask[0]]) ** 2))
        ehH = float(np.sum(np.abs(Wh[mask[0]]) ** 2))
        ebL = float(np.sum(np.abs(Wb[mask[1]]) ** 2))
        ehL = float(np.sum(np.abs(Wh[mask[1]]) ** 2))

        def filt(X):
            Z = g[0] * X[ks % N] + sum(g[m] * (X[(ks - m) % N] + X[(ks + m) % N]) for m in range(1, R + 1))
            Y = sum(h[m] * (X[(ks - m) % N] - X[(ks + 1 + m) % N]) for m in range(R + 1))
            return np.abs(Z) ** 2, np.abs(Y) ** 2

        bH, hH = filt(XH)
        bL, hL = filt(XL)
        ref_b = (2.0 / ebH) * bH + (2.0 / ebL) * bL
        ref_h = (2.0 / ehH) * hH + (2.0 / ehL) * hL
        row = res["data"][0, c_idx, res["pad_bins"]:res["pad_bins"] + res["n_bins"]]
        rel_b = np.max(np.abs(row[0::2] - ref_b)) / np.mean(ref_b)
        rel_h = np.max(np.abs(row[1::2] - ref_h)) / np.mean(ref_h)
        assert rel_b < 2e-5 and rel_h < 2e-5, f"col {c_idx}: rel_b={rel_b}, rel_h={rel_h}"


# -------------------------------------------------------------------------------------------------- 4. Null KS with gaps
def test_null_ks_with_gaps(libs):
    lib_avx2, _ = libs
    rng_np = np.random.default_rng(2026)
    n_seg = 24
    Nseg = 1024
    Ntot = n_seg * Nseg
    # Realistic 25% Markov-block gaps (different per detector)
    mask = np.ones((2, Ntot), dtype=bool)
    for d in range(2):
        for blk in range(0, Ntot, 64):
            if rng_np.random() < 0.25:
                mask[d, blk:blk + 64] = False

    z1 = ((rng_np.standard_normal((1, 1, Ntot)) + 1j * rng_np.standard_normal((1, 1, Ntot))) / math.sqrt(2)).astype(np.complex64)
    z1[0, 0, ~mask[0]] = 0.0
    z2 = ((rng_np.standard_normal((2, 1, Ntot)) + 1j * rng_np.standard_normal((2, 1, Ntot))) / math.sqrt(2)).astype(np.complex64)
    z2[0, 0, ~mask[0]] = 0.0
    z2[1, 0, ~mask[1]] = 0.0

    # F-stat 2-channel data
    t = np.arange(Ntot, dtype=np.float64)
    w = np.zeros((2, 2, Ntot), dtype=np.float32)
    zf = np.zeros((2, 2, Ntot), dtype=np.complex64)
    for d in range(2):
        wa = np.where(mask[d], 0.7 * np.cos(2 * np.pi * t / 1024.0 + d * 1.1) + 0.2, 0.0).astype(np.float32)
        wb = np.where(mask[d], 0.6 * np.sin(2 * np.pi * t / 1024.0 + d * 1.1) - 0.1, 0.0).astype(np.float32)
        w[d, 0] = wa
        w[d, 1] = wb
        zf[d, 0] = z2[d, 0] * wa
        zf[d, 1] = z2[d, 0] * wb

    bs1, _k1 = _make_bs_arrays(z1, valid_mask=mask[:1], dt=1.0, f_het=200.0)
    bs2, _k2 = _make_bs_arrays(z2, valid_mask=mask, dt=1.0, f_het=200.0)
    bsf, _kf = _make_bs_arrays(zf, weight=w, valid_mask=mask, dt=1.0, f_het=200.0)

    tile = _VnTileGeom()
    tile.f[:] = (199.6, 200.4)
    tile.fd[:] = (-3.0 / (Nseg * Nseg), 0.0)
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = 200.0

    def check_law(samples, dist, label):
        n = samples.size
        mu, var = dist.mean(), dist.var()
        g2 = float(dist.stats(moments="k"))
        zm = (samples.mean() - mu) / math.sqrt(var / n)
        zv = (samples.var(ddof=1) - var) / (var * math.sqrt((g2 + 2.0) / n))
        p = float(stats.kstest(samples, dist.cdf).pvalue)
        assert p > 0.01 and abs(zm) < 4.0 and abs(zv) < 4.0, (
            f"{label}: n={n} mean={samples.mean():.4f} (z={zm:+.2f}) var={samples.var(ddof=1):.4f} (z={zv:+.2f}) p={p:.4g}"
        )

    for name, kind_c in (("fft_seg", VN_SPEC_FFT_SEG), ("dib", VN_SPEC_DIB), ("h4", VN_SPEC_H4), ("sc_a", VN_SPEC_SC_A)):
        sp = _VnSpectraSpec()
        sp.kind = kind_c
        sp.emit = VN_EMIT_POWER
        sp.T_seg = float(Nseg)
        sp.n_seg = n_seg
        sp.segments.kind = VN_SEGSEL_ALL
        sp.segments.count = n_seg
        sp.P = 1
        sp.n_col_fd = 2 if kind_c == VN_SPEC_SC_A else 1
        sp.n_col_fdd = 1
        sp.pad_bins = 2

        r1, _, _, _ = _run_c(lib_avx2, sp, bs1, tile)
        r2, _, _, _ = _run_c(lib_avx2, sp, bs2, tile)
        p1 = r1["data"][:, 0, r1["pad_bins"]:r1["pad_bins"] + r1["n_bins"]]
        p2 = r2["data"][:, 0, r2["pad_bins"]:r2["pad_bins"] + r2["n_bins"]]
        step = 16 if kind_c == VN_SPEC_SC_A else 10
        if kind_c in (VN_SPEC_DIB, VN_SPEC_H4, VN_SPEC_SC_A):
            # Test integer bins AND half-bins separately
            check_law(p1[:, 0::step].ravel() * 0.5, stats.expon(), f"{name}_1det_bin_exp1")
            check_law(p1[:, 1::step].ravel() * 0.5, stats.expon(), f"{name}_1det_half_exp1")
            check_law(p2[:, 0::step].ravel(), stats.chi2(4), f"{name}_2det_bin_chi2_4")
            check_law(p2[:, 1::step].ravel(), stats.chi2(4), f"{name}_2det_half_chi2_4")
        else:
            check_law(p1[:, ::step].ravel() * 0.5, stats.expon(), f"{name}_1det_exp1")
            check_law(p2[:, ::step].ravel(), stats.chi2(4), f"{name}_2det_chi2_4")

    # F-stat null with gaps
    sp_f = _VnSpectraSpec()
    sp_f.kind = VN_SPEC_FSTAT_SEG
    sp_f.emit = VN_EMIT_POWER
    sp_f.T_seg = float(Nseg)
    sp_f.n_seg = n_seg
    sp_f.segments.kind = VN_SEGSEL_ALL
    sp_f.segments.count = n_seg
    sp_f.P = 2
    sp_f.n_col_fd = 2
    sp_f.n_col_fdd = 1
    sp_f.pad_bins = 2
    rf, _, _, _ = _run_c(lib_avx2, sp_f, bsf, tile)
    pf = rf["data"][:, 0, rf["pad_bins"]:rf["pad_bins"] + rf["n_bins"]]
    check_law(pf[:, ::12].ravel(), stats.chi2(4), "fstat_seg_gapped_chi2_4")


# -------------------------------------------------------------------------------------------------- 4b. antenna 'ab' (2-dof)
def _ab_data(rng_np, n_seg, Nseg, gaps=True):
    Ntot = n_seg * Nseg
    mask = np.ones((2, Ntot), dtype=bool)
    if gaps:
        for d in range(2):
            for blk in range(0, Ntot, 64):
                if rng_np.random() < 0.25:
                    mask[d, blk:blk + 64] = False
    t = np.arange(Ntot, dtype=np.float64)
    w = np.zeros((2, 2, Ntot), dtype=np.float32)
    for d in range(2):
        w[d, 0] = np.where(mask[d], 0.7 * np.cos(2 * np.pi * t / 3000.0 + d * 0.3) + 0.2, 0.0)
        w[d, 1] = np.where(mask[d], 0.6 * np.sin(2 * np.pi * t / 3000.0 + d * 0.3) - 0.1, 0.0)
    z = ((rng_np.standard_normal((2, 1, Ntot)) + 1j * rng_np.standard_normal((2, 1, Ntot))) / math.sqrt(2)).astype(np.complex64)
    z[0, 0, ~mask[0]] = 0.0
    z[1, 0, ~mask[1]] = 0.0
    return z, w, mask


def _ab_project_ref(z, w, mask, n_seg, Nseg):
    """numpy reference of spectra.c project_ab: (y [1, 1, n], valid [1, n])."""
    Ntot = n_seg * Nseg
    y = np.zeros((1, 1, Ntot), dtype=np.complex64)
    v = np.zeros((1, Ntot), dtype=bool)
    for s in range(n_seg):
        sl = slice(s * Nseg, (s + 1) * Nseg)
        A = B = C = 0.0
        for d in range(2):
            m = mask[d, sl]
            wa, wb = w[d, 0, sl].astype(np.float64)[m], w[d, 1, sl].astype(np.float64)[m]
            A += wa @ wa
            B += wb @ wb
            C += wa @ wb
        th = 0.5 * math.atan2(2 * C, A - B)
        u0, u1 = math.cos(th), math.sin(th)
        p = np.zeros(Nseg)
        acc = np.zeros(Nseg, dtype=np.complex128)
        for d in range(2):
            m = mask[d, sl]
            wx = np.where(m, u0 * w[d, 0, sl].astype(np.float64) + u1 * w[d, 1, sl].astype(np.float64), 0.0)
            p += wx * wx
            acc += wx * z[d, 0, sl].astype(np.complex128)
        ok = p > 1e-30
        y[0, 0, sl][ok] = (acc[ok] / np.sqrt(p[ok])).astype(np.complex64)
        v[0, sl] = ok
    return y, v


@pytest.mark.parametrize("kind_c", [VN_SPEC_FFT_SEG, VN_SPEC_SC_A])
def test_antenna_ab_projection_and_null(libs, kind_c):
    """antenna 'ab' == the per-detector provider on the numpy-projected single series (bit-level up to fp32 rounding),
    and the gapped null law is chi2_2 per segment (Exp(1) after x 1/2)."""
    lib_avx2, _ = libs
    n_seg, Nseg = 24, 1024
    z, w, mask = _ab_data(np.random.default_rng(77), n_seg, Nseg)
    bs2, _k2 = _make_bs_arrays(z, weight=w, valid_mask=mask, dt=1.0, f_het=200.0)
    y, vy = _ab_project_ref(z, w, mask, n_seg, Nseg)
    bs1, _k1 = _make_bs_arrays(y, valid_mask=vy, dt=1.0, f_het=200.0)
    tile = _VnTileGeom()
    tile.f[:] = (199.6, 200.4)
    tile.fd[:] = (-3.0 / (Nseg * Nseg), 0.0)
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = 200.0
    sp = _VnSpectraSpec()
    sp.kind = kind_c
    sp.emit = VN_EMIT_POWER
    sp.T_seg = float(Nseg)
    sp.n_seg = n_seg
    sp.segments.kind = VN_SEGSEL_ALL
    sp.segments.count = n_seg
    sp.P = 1
    sp.n_col_fd = 2 if kind_c == VN_SPEC_SC_A else 1
    sp.n_col_fdd = 1
    sp.pad_bins = 2
    ref, _, fft_ref, _ = _run_c(lib_avx2, sp, bs1, tile)
    sp.antenna = 1
    got, _, fft_ab, _ = _run_c(lib_avx2, sp, bs2, tile)
    assert fft_ab == fft_ref                         # one FFT per segment (the projected series)
    a = got["data"][:, :, got["pad_bins"]:got["pad_bins"] + got["n_bins"]]
    b = ref["data"][:, :, ref["pad_bins"]:ref["pad_bins"] + ref["n_bins"]]
    assert np.max(np.abs(a - b)) <= 1e-4 * np.mean(b)
    x = a[:, 0, ::(16 if kind_c == VN_SPEC_SC_A else 10)].ravel() * 0.5
    p = float(stats.kstest(x, stats.expon().cdf).pvalue)
    assert p > 0.01 and abs(x.mean() - 1.0) < 4.0 / math.sqrt(x.size), (p, x.mean())


def test_antenna_ab_plan_rules():
    """Plan rules: antenna 'ab' only on fft_seg / sc_a power providers, stage dof = 2 N, no adapt_dof; twins count
    one FFT per segment and dof 2 N."""
    from vernier import plan as planmod
    plan = json.loads((ROOT / "tests" / "data" / "plans" / "b1e12.plan.json").read_text())
    for sp in plan["spectra"]:
        if sp["id"] == "coarse":
            sp["antenna"] = "ab"
    errs = planmod.check_semantics(plan)
    assert any("antenna 'ab' stage needs dof = 2 N" in e for e in errs)
    for st in plan["stages"][:2]:
        st["select"]["dof"] = 2 * int(st["N"])
    assert planmod.check_semantics(plan) == []
    assert twins.stage_dof(plan["stages"][0], plan) == 2 * int(plan["stages"][0]["N"])
    assert twins.stage_dof(plan["stages"][2], plan) == 4 * int(plan["stages"][2]["N"])
    bad = json.loads(json.dumps(plan))
    bad["spectra"][0]["antenna"] = "ab"                 # fstat_seg complex provider
    assert any("antenna 'ab' needs an fft_seg / sc_a power provider" in e for e in planmod.check_semantics(bad))
    sp = [s for s in plan["spectra"] if s["id"] == "coarse"][0]
    tw_ab = ts.FftSegTwin(sp, {"n_det": 2, "dt": 0.08})
    tw_pd = ts.FftSegTwin({k: v for k, v in sp.items() if k != "antenna"}, {"n_det": 2, "dt": 0.08})
    assert 2 * tw_ab.counts()["units"]["fft_call"] == tw_pd.counts()["units"]["fft_call"]
    assert tw_ab._null_dof() == 2 and tw_pd._null_dof() == 4


def test_antenna_ab_retained_bound():
    """Bin-centre retained fraction of b1e12's stage 0 with antenna 'ab' (Cas A, 5.7 ks): lambda_min(M^-1 Q) is a
    lower bound of the retained fraction AT THE BIN CENTRE for every orientation, checked on random orientations;
    0.90 < bound < 1.  It is a diagnostic only: certification of 'ab' stages fails closed, and off the bin
    centre the every-orientation ratio is much lower (stage_offset_grid)."""
    from vernier import antenna_ab as ab
    plan = json.loads((ROOT / "tests" / "data" / "plans" / "b1e12.plan.json").read_text())
    for sp in plan["spectra"]:
        if sp["id"] == "coarse":
            sp["antenna"] = "ab"
    M, Q, used = ab.stage_matrices(plan, 0)
    assert used == int(plan["stages"][0]["N"])
    lo = ab.retained_lower(M, Q)
    assert 0.90 < lo < 1.0
    rng = np.random.default_rng(3)
    for _ in range(2000):
        ci, psi = rng.uniform(-1, 1), rng.uniform(0, math.pi)
        Ap, Ax = 0.5 * (1 + ci * ci), ci
        e = np.array([math.cos(2 * psi), math.sin(2 * psi)])
        ep = np.array([-e[1], e[0]])
        ratio = (Ap ** 2 * e @ Q @ e + Ax ** 2 * ep @ Q @ ep) / (Ap ** 2 * e @ M @ e + Ax ** 2 * ep @ M @ ep)
        assert ratio >= lo - 1e-12
    r, rec = ab.stage_retained_bin_centre(plan, 0)
    assert r == pytest.approx(lo - ab.ABS_MARGIN) and rec["segments"] == used
    with pytest.raises(ab.NotCertifiable):
        ab.stage_retained(plan, 0)
    # off-bin: the grid reproduces the bin-centre value at x = y = 0 and loses much more at x = 1/2 bin
    w, lam_c, used2, Y = ab.stage_offset_grid(plan, 0, nx=5, ny=1, y_max=0.0)
    assert used2 == used and lam_c == pytest.approx(lo, abs=2e-3)
    assert w[0, 2, 0] == pytest.approx(lam_c, abs=2e-3)
    assert w[0, 0, 0] < lam_c - 0.15 and w[0, 4, 0] < lam_c - 0.15


# -------------------------------------------------------------------------------------------------- 5. Tier-0 vs LAL
@pytest.mark.external_data
@pytest.mark.skipif(not (T0_DIR / "ref" / "bandseries_s0.npz").exists(), reason="T0 reference data absent")
def test_t0_checks_against_lal(libs):
    """Tier-0 checks 1-3 against LAL (bandseries_s0.npz + twoF_{C,V}.npz) for coh_span and fstat_seg."""
    lib_avx2, _ = libs
    bs_npz = np.load(T0_DIR / "ref" / "bandseries_s0.npz")
    G = json.loads((T0_DIR / "grid.json").read_text())
    INJ = json.loads((T0_DIR / "inj.json").read_text())

    def lal_bs_to_vn(sky, kind):
        fa0 = bs_npz[f"{sky}_{kind}_Fa_0_H1"]
        fb0 = bs_npz[f"{sky}_{kind}_Fb_0_H1"]
        fa1 = bs_npz[f"{sky}_{kind}_Fa_1_L1"]
        fb1 = bs_npz[f"{sky}_{kind}_Fb_1_L1"]
        ep0 = float(bs_npz[f"{sky}_{kind}_epoch_0"])
        ep1 = float(bs_npz[f"{sky}_{kind}_epoch_1"])
        dt = float(bs_npz[f"{sky}_{kind}_dt_0"])
        fhet = float(bs_npz[f"{sky}_{kind}_f0het_0"])
        chk = bs_npz[f"{sky}_{kind}_twoF_fd0_check"]

        n = len(fa0)
        alt = ((-1.0) ** np.arange(n)).astype(np.float32)
        kap = np.complex64(np.exp(-2j * np.pi * fhet * (ep1 - ep0)))
        xa0, xb0 = fa0 * alt, fb0 * alt
        xa1, xb1 = (fa1 * alt) * kap, (fb1 * alt) * kap

        # Recover exact (A, B, C) of LAL's 2F normalization from fd=0 reference check
        Nf = 32768
        df = 1.0 / (Nf * dt)
        k0 = int(round((G["Freq"] - fhet) / df))
        ks = (k0 + np.arange(G["nF"])) % Nf
        Fa = np.fft.fft(xa0 + xa1, Nf)[ks]
        Fb = np.fft.fft(xb0 + xb1, Nf)[ks]
        M = np.column_stack([np.abs(Fa) ** 2, np.abs(Fb) ** 2, (Fa * Fb.conj()).real])
        cB, cA, c2C = np.linalg.lstsq(M, chk, rcond=None)[0]
        # Inverse of [[cB, c2C/2], [c2C/2, cA]] * 2 gives [[A, C], [C, B]]
        det_c = cB * cA - 0.25 * c2C * c2C
        A_tot = 2.0 * cA / det_c
        B_tot = 2.0 * cB / det_c
        C_tot = -c2C / det_c
        # Factor SPD [[A, C], [C, B]] = L L^T into 2-detector constant weights over the n samples
        L00 = math.sqrt(A_tot / n)
        L10 = (C_tot / n) / L00
        L11 = math.sqrt(max(B_tot / n - L10 * L10, 0.0))

        z = np.zeros((2, 2, n), dtype=np.complex64)
        z[0, 0] = xa0
        z[0, 1] = xb0
        z[1, 0] = xa1
        z[1, 1] = xb1
        w = np.zeros((2, 2, n), dtype=np.float32)
        w[0, 0, :] = L00
        w[0, 1, :] = L10
        w[1, 0, :] = 0.0
        w[1, 1, :] = L11
        return _make_bs_arrays(z, weight=w, t0_gps=ep0, dt=dt, f_het=fhet, ref_time_gps=float(G["refTime"]))

    f_lo = G["Freq"]
    f_hi = G["Freq"] + (G["nF"] - 1) * G["dFreq"]
    fd_lo = G["f1dot"] - 0.5 * G["df1dot"]
    fd_hi = G["f1dot"] + (G["nFd"] - 0.5) * G["df1dot"]

    for sky in ("C", "V"):
        ref_npz = np.load(T0_DIR / "ref" / f"twoF_{sky}.npz")
        inj = INJ["injections"][f"loud{sky}"]

        for kind_name, kind_c in (("coh_span", VN_SPEC_COH_SPAN), ("fstat_seg", VN_SPEC_FSTAT_SEG)):
            # Loud injection: checks 2 (2F vs LAL) and 3 (recovered within 1 bin)
            bs_l, _kl = lal_bs_to_vn(sky, f"loud{sky}")
            tile = _VnTileGeom()
            tile.f[:] = (f_lo, f_hi)
            tile.fd[:] = (fd_lo, fd_hi)
            tile.fdd[:] = (0.0, 0.0)
            tile.f_c = bs_l.f_het

            sp = _VnSpectraSpec()
            sp.kind = kind_c
            sp.emit = VN_EMIT_POWER
            sp.T_seg = 86400.0
            sp.n_seg = 1
            sp.segments.kind = VN_SEGSEL_ALL
            sp.segments.count = 1
            sp.P = 2
            sp.n_col_fd = G["nFd"]
            sp.n_col_fdd = 1
            sp.pad_bins = 0

            res_l, _, _, _ = _run_c(lib_avx2, sp, bs_l, tile)
            k_lal_0 = int(round((G["Freq"] - bs_l.f_het) / G["dFreq"]))
            off_l = k_lal_0 - int(res_l["k0"][0]) + res_l["pad_bins"]
            M_got = res_l["data"][0, :, off_l:off_l + G["nF"]].T  # (nF, nFd)
            L_ref = np.asarray(ref_npz[f"loud{sky}_s0"], dtype=np.float64)
            assert M_got.shape == L_ref.shape

            iL = np.unravel_index(int(np.argmax(L_ref)), L_ref.shape)
            iM = np.unravel_index(int(np.argmax(M_got)), M_got.shape)
            assert iM == iL, f"{sky} {kind_name}: peak bin {iM} != LAL {iL}"
            rel_peak = abs(float(M_got[iL]) - float(L_ref[iL])) / float(L_ref[iL])
            assert rel_peak < 2e-2, f"{sky} {kind_name}: rel_peak={rel_peak}"
            if kind_c == VN_SPEC_COH_SPAN:
                reg = L_ref >= 0.25 * L_ref[iL]
                rel_reg = float(np.max(np.abs(M_got[reg] - L_ref[reg]) / L_ref[reg]))
                assert rel_reg < 1e-3, f"{sky} {kind_name}: rel_reg={rel_reg}"

            # Check 3: recovered within 1 bin of injected (f, fd)
            fp = G["Freq"] + iM[0] * G["dFreq"]
            fdp = G["f1dot"] + iM[1] * G["df1dot"]
            assert abs(fp - inj["Freq"]) / G["dFreq"] <= 1.0 + 1e-9
            assert abs(fdp - inj["f1dot"]) / G["df1dot"] <= 1.0 + 1e-9

            # Noise: check 1 (null law chi2_4, thinned every 12 bins) + rms vs LAL noise
            bs_n, _kn = lal_bs_to_vn(sky, "noise")
            res_n, _, _, _ = _run_c(lib_avx2, sp, bs_n, tile)
            off_n = k_lal_0 - int(res_n["k0"][0]) + res_n["pad_bins"]
            M_nz = res_n["data"][0, :, off_n:off_n + G["nF"]].T
            L_nz = np.asarray(ref_npz["noise_s0"], dtype=np.float64)
            if kind_c == VN_SPEC_COH_SPAN:
                rms_nz = float(np.sqrt(np.mean((M_nz - L_nz) ** 2)))
                assert rms_nz < 1e-3, f"{sky} {kind_name}: noise rms diff {rms_nz}"
            samp = M_nz[::12, 2].astype(np.float64)
            p_ks = float(stats.kstest(samp, stats.chi2(4).cdf).pvalue)
            zm = (samp.mean() - 4.0) / math.sqrt(8.0 / samp.size)
            assert p_ks > 0.01 and abs(zm) < 4.0, f"{sky} {kind_name}: null KS p={p_ks}, zm={zm}"

        # Also test multi-segment fstat_seg COMPLEX (8 x 3h = 1d, P = 16) coherently combined vs LAL 1d 2F!
        bs_l, _kl = lal_bs_to_vn(sky, f"loud{sky}")
        tile_m = _VnTileGeom()
        tile_m.f[:] = (f_lo, f_hi)
        tile_m.fd[:] = (0.0, 0.0)
        tile_m.fdd[:] = (0.0, 0.0)
        tile_m.f_c = bs_l.f_het
        sp_m = _VnSpectraSpec()
        sp_m.kind = VN_SPEC_FSTAT_SEG
        sp_m.emit = VN_EMIT_COMPLEX
        sp_m.T_seg = 10800.0
        sp_m.n_seg = 8
        sp_m.segments.kind = VN_SEGSEL_ALL
        sp_m.segments.count = 8
        sp_m.P = 16
        sp_m.n_col_fd = 1
        sp_m.n_col_fdd = 1
        sp_m.pad_bins = 4

        res_m, _, _, _ = _run_c(lib_avx2, sp_m, bs_l, tile_m)
        df_m = 1.0 / (res_m["P"] * res_m["T_seg"])
        Atot, Btot, Ctot = res_m["abc"].sum(axis=0)
        Dtot = Atot * Btot - Ctot * Ctot
        fgrid = G["Freq"] + np.arange(G["nF"]) * G["dFreq"]
        fds = G["f1dot"] + np.arange(G["nFd"]) * G["df1dot"]
        M_comb = np.empty((G["nF"], G["nFd"]), dtype=np.float64)
        for j_fd, fd in enumerate(fds):
            sfa = np.zeros(G["nF"], dtype=np.complex128)
            sfb = np.zeros(G["nF"], dtype=np.complex128)
            for s in range(8):
                ts_m = float(res_m["t_mid"][s])
                f_loc = (fgrid - bs_l.f_het) + fd * ts_m
                ks = np.rint(f_loc / df_m).astype(np.int64) - int(res_m["k0"][s]) + res_m["pad_bins"]
                f4 = res_m["data"][s, 0, ks]
                fa_s = f4[:, 0] + 1j * f4[:, 1]
                fb_s = f4[:, 2] + 1j * f4[:, 3]
                ph = np.exp(-2j * np.pi * ((fgrid - bs_l.f_het) * ts_m + 0.5 * fd * ts_m * ts_m))
                sfa += fa_s * ph
                sfb += fb_s * ph
            M_comb[:, j_fd] = (2.0 / Dtot) * (
                Btot * (sfa.real ** 2 + sfa.imag ** 2)
                + Atot * (sfb.real ** 2 + sfb.imag ** 2)
                - 2.0 * Ctot * (sfa.real * sfb.real + sfa.imag * sfb.imag)
            )
        L_ref = np.asarray(ref_npz[f"loud{sky}_s0"], dtype=np.float64)
        iL = np.unravel_index(int(np.argmax(L_ref)), L_ref.shape)
        iM = np.unravel_index(int(np.argmax(M_comb)), M_comb.shape)
        assert iM == iL, f"{sky} fstat_seg 8x3h COMPLEX: peak bin {iM} != LAL {iL}"
        rel_peak = abs(float(M_comb[iL]) - float(L_ref[iL])) / float(L_ref[iL])
        assert rel_peak < 2e-2, f"{sky} fstat_seg 8x3h COMPLEX: rel_peak={rel_peak}"


def test_w3_fft_seg_complex_and_twin(libs):
    """W3: fft_seg VN_EMIT_COMPLEX matches FftSegTwin counts/memory, AVX2==scalar, and coherent recombination."""
    lib_avx2, lib_scal = libs
    dt = 1.0 / 32.0
    T_seg = 16.0  # 512 samples/seg
    n_seg = 4
    n_samp = n_seg * 512
    f_het = 100.0
    t0 = 1000000000.0
    tref = t0 + 0.5 * n_samp * dt
    t = (t0 + np.arange(n_samp) * dt) - tref
    f_sig = 103.5

    for n_det in (1, 2):
        z = np.empty((n_det, 1, n_samp), dtype=np.complex64)
        for d in range(n_det):
            z[d, 0] = np.exp(2j * np.pi * (f_sig - f_het) * t + 0.4j * d).astype(np.complex64)
        bs, _keep = _make_bs_arrays(z, dt=dt, t0_gps=t0, f_het=f_het, ref_time_gps=tref)

        tile = _VnTileGeom()
        tile.f[:] = (101.0, 106.0)
        tile.fd[:] = (0.0, 0.0)
        tile.fdd[:] = (0.0, 0.0)
        tile.f_c = f_het

        sp = _VnSpectraSpec()
        sp.kind = VN_SPEC_FFT_SEG
        sp.emit = VN_EMIT_COMPLEX
        sp.T_seg = T_seg
        sp.n_seg = n_seg
        sp.segments.kind = VN_SEGSEL_ALL
        sp.segments.count = n_seg
        sp.P = 4
        sp.n_col_fd = 1
        sp.n_col_fdd = 1
        sp.pad_bins = 4

        res_a, u_a, fc_a, mem_a = _run_c(lib_avx2, sp, bs, tile)
        res_s, u_s, fc_s, _ = _run_c(lib_scal, sp, bs, tile)
        assert u_a == u_s and fc_a == fc_s
        peak = float(np.max(np.abs(res_s["data"])))
        assert float(np.max(np.abs(res_a["data"] - res_s["data"]))) / max(peak, 1.0) < 1e-5

        spec_dict = {
            "kind": "fft_seg", "emit": "complex", "T_seg": T_seg,
            "segments": {"select": "all", "count": n_seg}, "P": 4,
            "cols": {"fd": 1, "fdd": 1}, "pad_bins": 4,
        }
        ctx = {
            "dt": dt, "n_det": n_det, "n_samp": n_samp, "t0_gps": t0, "f_het": f_het, "ref_time_gps": tref,
            "tile": {"f": [101.0, 106.0], "fd": [0.0, 0.0], "fdd": [0.0, 0.0]},
        }
        tw = twins.twin_for("fft_seg")(spec_dict, ctx)
        tw_c = tw.counts()
        assert tw_c["units"]["fft_call"] == u_a["fft_call"]
        assert tw_c["fft_calls"] == fc_a
        assert abs(tw.memory_bytes() - mem_a) <= 4096

        # Coherent 4-segment sum at f_sig recovers exact unweighted 2 * n_det * n_samp
        df = 1.0 / (res_a["P"] * res_a["T_seg"])
        sfa = 0j
        sfb = 0j
        for s in range(n_seg):
            ts = float(res_a["t_mid"][s])
            k_idx = int(round((f_sig - f_het) / df)) - int(res_a["k0"][s]) + res_a["pad_bins"]
            f4 = res_a["data"][s, 0, k_idx]
            ph = np.exp(-2j * np.pi * (f_sig - f_het) * ts)
            sfa += (float(f4[0]) + 1j * float(f4[1])) * ph
            sfb += (float(f4[2]) + 1j * float(f4[3])) * ph
        Atot, Btot, Ctot = res_a["abc"].sum(axis=0)
        Dtot = Atot * Btot - Ctot * Ctot
        coh_2f = (2.0 / Dtot) * (Btot * abs(sfa) ** 2 + Atot * abs(sfb) ** 2)
        expected = 2.0 * n_det * n_samp
        assert abs(coh_2f - expected) / expected < 1e-3



# ------------------------------------------------------------------- SC-A column at the de-chirp centre
def _sc_a_zero_column_capture(lib, sc_R, x_grid):
    """Mean (over tone offsets x in output half-bins) of the best output power of each fd column for a stationary
    unit tone; tile fd range [-fdmax, 0] with fd_c = -fdmax / 2, so the 3 columns sit at y_c = -1, 0, +1."""
    N = 4608
    fdmax = 3.0 / (N * N)
    caps = np.zeros(3)
    rows0 = None
    for x in x_grid:
        nu = (40.0 + 0.5 * x) / N                       # tone x output half-bins above bin 40 of the band series
        t = np.arange(N, dtype=np.float64)
        tone = np.exp(2j * np.pi * nu * t)
        z = np.stack([tone, tone])[:, None, :].astype(np.complex64)
        bs, _keep = _make_bs_arrays(z, dt=1.0, f_het=500.0)
        tile = _VnTileGeom()
        tile.f[:] = (500.0 - 0.05, 500.0 + 0.05)
        tile.fd[:] = (-fdmax, 0.0)
        tile.fdd[:] = (0.0, 0.0)
        tile.f_c = 500.0
        tile.fd_c = -0.5 * fdmax
        sp = _VnSpectraSpec()
        sp.kind = VN_SPEC_SC_A
        sp.emit = VN_EMIT_POWER
        sp.T_seg = float(N)
        sp.n_seg = 1
        sp.segments.kind = VN_SEGSEL_ALL
        sp.segments.count = 1
        sp.P = 1
        sp.n_col_fd = 3
        sp.n_col_fdd = 1
        sp.pad_bins = 2
        sp.sc_R = sc_R
        res, units, _, _ = _run_c(lib, sp, bs, tile)
        assert abs(res["col_fd"][1]) * N * N < 1e-12 < abs(res["col_fd"][0]) * N * N
        data = np.asarray(res["data"][0])
        caps += data.max(axis=1)
        rows0 = data if rows0 is None else rows0
    return caps / len(x_grid), units, rows0


def test_sc_a_zero_column_rule(libs):
    """Regression: the automatic rule (sc_R 0) gave the column at the de-chirp centre (y_c = 0) R = 0 (2-tap
    interbinning half bins, ~4.5 % less power than R >= 1, not in the N2 certificate model); it now takes its
    neighbours' R. Fails before the fix (centre column below forced R = 2 and below its neighbours)."""
    lib_avx2, _ = libs
    xs = np.linspace(0.0, 1.0, 21, endpoint=False)
    auto, u_auto, rows_auto = _sc_a_zero_column_capture(lib_avx2, 0, xs)
    ref, u_ref, rows_ref = _sc_a_zero_column_capture(lib_avx2, 2, xs)
    # neighbours (y_c = -1, +1) have R = 2 under the automatic rule: all three columns equal forced R = 2
    assert np.array_equal(rows_auto, rows_ref) and u_auto["sc_tap"] == u_ref["sc_tap"]
    assert auto[1] >= min(auto[0], auto[2]) * (1 - 1e-3)
    assert ts.sc_a_r_rule(0.0, 0) == 1 and ts.sc_a_r_rule(0.0, 0, w_y=1.0) == 2 and ts.sc_a_r_rule(1.0, 0, 1.0) == 2
    # the old R = 0 column would keep >= 3 % less (twin capture model, mean over the half-bin offset)
    N = 1024
    old = ts.sc_a_capture_bounds(N, 0.0, 0.5, 0, dt=1.0 / N, nx=41, ny=11)["mean_both"]
    new = ts.sc_a_capture_bounds(N, 0.0, 0.5, 2, dt=1.0 / N, nx=41, ny=11)["mean_both"]
    assert old < 0.97 * new
