# SPDX-License-Identifier: GPL-3.0-or-later
"""ctypes mirror of the prep structs of include/vernier.h and helpers for the prep tests (no tests in this file).

The main Python layer uses cffi (vernier.lowlevel); these definitions are local to the prep tests.
"""
import ctypes as C
import json
import os
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
T0DIR = Path(os.environ.get("VERNIER_T0", "benchmark/T0"))
FIXTURE = Path(__file__).resolve().parent / "data" / "t0_timing.npz"
MAX_DET = 8


class Timing(C.Structure):
    _fields_ = [("t0_gps", C.c_double), ("dt", C.c_double), ("n", C.c_int64), ("delay", C.POINTER(C.c_double)),
                ("ddelay", C.POINTER(C.c_double)), ("a", C.POINTER(C.c_double)), ("b", C.POINTER(C.c_double))]


class LineMask(C.Structure):
    _fields_ = [("det", C.c_int32), ("f_lo", C.c_double), ("f_hi", C.c_double), ("t_lo", C.c_double),
                ("t_hi", C.c_double)]


class SftBlock(C.Structure):
    _fields_ = [("detector", C.c_char * 4), ("n_sft", C.c_int64), ("T_sft", C.c_double), ("df", C.c_double),
                ("k0", C.c_int64), ("n_bins", C.c_int32), ("t_start", C.POINTER(C.c_double)),
                ("bins", C.c_void_p), ("sqrt_sn", C.POINTER(C.c_double))]


class DataDesc(C.Structure):
    _fields_ = [("source", C.c_int), ("n_det", C.c_int32), ("sft_paths", C.POINTER(C.c_char_p)),
                ("n_paths", C.c_int64), ("arrays", SftBlock * MAX_DET), ("timing", Timing * MAX_DET),
                ("noise", C.c_int), ("sqrt_sn_known", C.c_double * MAX_DET), ("masks", C.POINTER(LineMask)),
                ("n_masks", C.c_int64)]


class PrepSpec(C.Structure):
    _fields_ = [("resampler", C.c_int), ("taps", C.c_int32), ("fs_over_band", C.c_double), ("dechirp", C.c_int),
                ("merge_detectors", C.c_int32), ("noise", C.c_int), ("median_bins", C.c_int32),
                ("tile_df_hz", C.c_double), ("tile_dfd", C.c_double), ("tile_dfdd", C.c_double),
                ("halo_hz", C.c_double), ("resampler_impl", C.c_int32),
                # ABI 5 additive fields (zero-initialised): binary tile sizes, median_bias, mask fill
                ("tile_da_lts", C.c_double), ("tile_dtasc_s", C.c_double), ("median_bias", C.c_int32),
                ("mask_fill", C.c_int32), ("mask_fill_seed", C.c_uint64)]


class Box(C.Structure):
    _fields_ = [("sky", C.c_double * 2), ("ref_time_gps", C.c_double), ("f", C.c_double * 2), ("fd_rule", C.c_int),
                ("fd", C.c_double * 2), ("tau_s", C.c_double), ("fdd_rule", C.c_int), ("fdd", C.c_double * 2),
                ("fdd_k_hi", C.c_double), ("fdd_n", C.c_double * 2), ("rect_at_fmax", C.c_int32),
                ("pad_r2", C.c_int32), ("tau_fdd_s", C.c_double),
                # full vn_box (ABI 5 source / orbit, curved region, age-consistent cap): zero-initialised, so C never reads past the struct
                ("source", C.c_int), ("orb_a", C.c_double * 2), ("orb_tasc", C.c_double * 2),
                ("orb_porb", C.c_double * 2), ("fdd_curved", C.c_int32), ("fdd_age_tau_s", C.c_double)]


class TileGeom(C.Structure):
    _fields_ = [("id", C.c_int64), ("f", C.c_double * 2), ("fd", C.c_double * 2), ("fdd", C.c_double * 2),
                ("f_c", C.c_double), ("fd_c", C.c_double), ("fdd_c", C.c_double), ("band_hz", C.c_double),
                ("read_lo_hz", C.c_double), ("read_hi_hz", C.c_double), ("sky_patch", C.c_int32)]


class BandSeries(C.Structure):
    _fields_ = [("n_det", C.c_int32), ("n_chan", C.c_int32), ("merged", C.c_int32), ("n_samp", C.c_int64),
                ("stride", C.c_int64), ("t0_gps", C.c_double), ("dt", C.c_double), ("f_het", C.c_double),
                ("ref_time_gps", C.c_double), ("scale", C.c_double * MAX_DET), ("re", C.POINTER(C.c_float)),
                ("im", C.POINTER(C.c_float)), ("weight", C.POINTER(C.c_float)), ("valid", C.POINTER(C.c_uint64))]


class Counters(C.Structure):
    _fields_ = [("u", C.c_uint64 * 19), ("fft_calls", C.c_uint64 * 160), ("ns", C.c_double * 10)]


class PrepOpts(C.Structure):
    _fields_ = [("flags", C.c_uint32), ("t0_gps", C.c_double), ("n_samp", C.c_int64), ("lal_k_c", C.c_int64),
                ("lal_n_half", C.c_int32), ("lal_dterms", C.c_int32)]


class SftReadResult(C.Structure):
    _fields_ = [("block", SftBlock), ("path_sha256", C.c_char * 65)]


OPT_LAL, OPT_T0, OPT_N, OPT_CONST_AB, OPT_LAL_BAND = 1, 2, 4, 8, 16
U = {n: i for i, n in enumerate(["pass_sample", "sft_bin_read", "series_in", "resample_out", "dechirp_sample"])}


def load(path=None):
    p = path or os.environ.get("VERNIER_LIB") or str(ROOT / "build" / "libvernier.so")
    lib = C.CDLL(str(p))
    lib.vn_arena_create.argtypes = [C.c_size_t, C.POINTER(C.c_void_p)]
    lib.vn_arena_destroy.argtypes = [C.c_void_p]
    lib.vn_arena_peak.argtypes = [C.c_void_p]
    lib.vn_arena_peak.restype = C.c_size_t
    lib.vn_data_open.argtypes = [C.POINTER(DataDesc), C.POINTER(C.c_void_p)]
    lib.vn_data_free.argtypes = [C.c_void_p]
    lib.vn_data_layout_sha256.argtypes = [C.c_void_p, C.c_char_p]
    lib.vn_prep_bandseries.argtypes = [C.c_void_p, C.POINTER(PrepSpec), C.POINTER(Box), C.POINTER(TileGeom),
                                       C.c_void_p, C.POINTER(BandSeries), C.POINTER(Counters)]
    lib.vn__prep_bandseries_opts.argtypes = [C.c_void_p, C.POINTER(PrepSpec), C.POINTER(Box), C.POINTER(TileGeom),
                                             C.POINTER(PrepOpts), C.c_void_p, C.POINTER(BandSeries),
                                             C.POINTER(Counters)]
    lib.vn_sft_read.argtypes = [C.POINTER(C.c_char_p), C.c_int64, C.c_char_p, C.c_double, C.c_double, C.c_void_p,
                                C.POINTER(SftReadResult), C.POINTER(Counters)]
    lib.vn__sft_check_crc.argtypes = [C.c_char_p, C.c_int64]
    lib.vn__timing_eval.argtypes = [C.POINTER(Timing), C.c_double] + [C.POINTER(C.c_double)] * 4
    lib.vn__timing_det_time.argtypes = [C.POINTER(Timing), C.c_double]
    lib.vn__timing_det_time.restype = C.c_double
    lib.vn__running_median.argtypes = [C.POINTER(C.c_double), C.c_int64, C.c_int32, C.POINTER(C.c_double),
                                       C.POINTER(C.c_double)]
    lib.vn__rngmed_bias.argtypes = [C.c_int32]
    lib.vn__rngmed_bias.restype = C.c_double
    lib.vn__sha256_buf_hex.argtypes = [C.c_void_p, C.c_size_t, C.c_char_p]
    return lib


def dptr(a):
    return a.ctypes.data_as(C.POINTER(C.c_double))


def timing_struct(tab, keep):
    arrs = tab.as_arrays()
    keep.extend(arrs)
    return Timing(tab.t0_gps, tab.dt, tab.n, *[dptr(x) for x in arrs])


class Data:
    """Owns the numpy buffers behind a vn_data handle."""

    def __init__(self, lib, dets, tables, noise=0, sqrt_sn=None, per_sft_sqrt_sn=None, masks=(), paths=None,
                 names=None):
        """dets: list of (name, X complex64 [n_sft, n_bins], ts float64 [n_sft], f0 [Hz], T_sft), or paths for
        SFT files with names = detector names (same order as tables)."""
        self.lib, self.keep = lib, []
        d = DataDesc()
        if paths is not None:
            d.source = 0
            arr = (C.c_char_p * len(paths))(*[p.encode() for p in paths])
            self.keep.append(arr)
            d.sft_paths = arr
            d.n_paths = len(paths)
            d.n_det = len(names)
            for X, nm in enumerate(names):
                d.arrays[X].detector = nm.encode()
        else:
            d.source = 1
            d.n_det = len(dets)
            for X, (nm, Xb, ts, f0, T) in enumerate(dets):
                Xb = np.ascontiguousarray(Xb, dtype=np.complex64)
                ts = np.ascontiguousarray(ts, dtype=np.float64)
                self.keep += [Xb, ts]
                b = d.arrays[X]
                b.detector = nm.encode()
                b.n_sft, b.T_sft, b.df = Xb.shape[0], T, 1.0 / T
                b.k0 = int(round(f0 * T))
                b.n_bins = Xb.shape[1]
                b.t_start = dptr(ts)
                b.bins = Xb.ctypes.data
                if per_sft_sqrt_sn is not None:
                    s = np.ascontiguousarray(per_sft_sqrt_sn[X], dtype=np.float64)
                    self.keep.append(s)
                    b.sqrt_sn = dptr(s)
        for X, tab in enumerate(tables):
            d.timing[X] = timing_struct(tab, self.keep)
        d.noise = noise
        for X in range(d.n_det):
            d.sqrt_sn_known[X] = 1.0 if sqrt_sn is None else sqrt_sn[X]
        if masks:
            m = (LineMask * len(masks))(*[LineMask(*mm) for mm in masks])
            self.keep.append(m)
            d.masks = C.cast(m, C.POINTER(LineMask))
            d.n_masks = len(masks)
        self.desc = d
        self.h = C.c_void_p()
        self.status = lib.vn_data_open(C.byref(d), C.byref(self.h))

    def layout_sha256(self):
        out = C.create_string_buffer(65)
        st = self.lib.vn_data_layout_sha256(self.h, out)
        assert st == 0
        return out.value.decode()

    def close(self):
        if self.h:
            self.lib.vn_data_free(self.h)
            self.h = C.c_void_p()


def prep(lib, data, f_c, band_hz, ref_time, fd_c=0.0, fdd_c=0.0, fs_over_band=1.25, taps=12, resampler=0,
         dechirp=1, merge=0, noise=0, median_bins=101, halo_hz=-1.0, opts=None, arena_bytes=0, resampler_impl=0,
         median_bias=0, mask_fill=0, mask_fill_seed=0):
    """Runs the pass; returns (status, dict of numpy copies, counters dict)."""
    spec = PrepSpec(resampler, taps, fs_over_band, dechirp, merge, noise, median_bins, 0.0, 0.0, 0.0, halo_hz,
                    resampler_impl, 0.0, 0.0, median_bias, mask_fill, mask_fill_seed)
    box = Box()
    box.ref_time_gps = ref_time
    tile = TileGeom()
    tile.f_c, tile.fd_c, tile.fdd_c, tile.band_hz = f_c, fd_c, fdd_c, band_hz
    ar = C.c_void_p()
    assert lib.vn_arena_create(arena_bytes, C.byref(ar)) == 0
    bs = BandSeries()
    cnt = Counters()
    try:
        if opts is None:
            st = lib.vn_prep_bandseries(data.h, C.byref(spec), C.byref(box), C.byref(tile), ar, C.byref(bs),
                                        C.byref(cnt))
        else:
            st = lib.vn__prep_bandseries_opts(data.h, C.byref(spec), C.byref(box), C.byref(tile), C.byref(opts), ar,
                                              C.byref(bs), C.byref(cnt))
        res = None
        if st == 0:
            n, s = bs.n_samp, bs.stride
            nr = bs.n_det * bs.n_chan
            nw = bs.n_det * (3 if bs.merged else 2)
            re = np.ctypeslib.as_array(bs.re, shape=(nr * s,)).reshape(bs.n_det, bs.n_chan, s)[..., :n].copy()
            im = np.ctypeslib.as_array(bs.im, shape=(nr * s,)).reshape(bs.n_det, bs.n_chan, s)[..., :n].copy()
            w = np.ctypeslib.as_array(bs.weight, shape=(nw * s,)).reshape(bs.n_det, -1, s)[..., :n].copy()
            nwd = (n + 63) // 64
            v = np.ctypeslib.as_array(bs.valid, shape=(bs.n_det * nwd,)).reshape(bs.n_det, nwd).copy()
            bits = np.unpackbits(v.view(np.uint8).reshape(bs.n_det, nwd * 8), axis=-1, bitorder="little")
            valid = bits[:, :n].astype(bool)
            res = dict(z=re + 1j * im.astype(np.complex64), w=w, valid=valid, t0=bs.t0_gps, dt=bs.dt, n=n,
                       f_het=bs.f_het, scale=np.array(bs.scale[:bs.n_det if not bs.merged else 8]),
                       n_det=bs.n_det, n_chan=bs.n_chan, merged=bs.merged, stride=s,
                       peak=lib.vn_arena_peak(ar))
        counts = {k: int(cnt.u[i]) for k, i in U.items()}
        counts["ns"] = list(cnt.ns)
        return st, res, counts
    finally:
        lib.vn_arena_destroy(ar)


def t0_available():
    return (T0DIR / "ref" / "bandseries_s0.npz").exists() and FIXTURE.exists()


def t0_inj():
    return json.load(open(T0DIR / "inj.json"))


def t0_grid():
    return json.load(open(T0DIR / "grid.json"))
