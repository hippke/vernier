# SPDX-License-Identifier: GPL-3.0-or-later
"""Kernel probes: run ONE library kernel at a panel shape on synthetic inputs and return ns per unit.

Every probe calls the real public entry point of libvernier (vn_prep_bandseries, vn_spectra, vn_spectra_lazy,
vn_combine_full_bank_x, vn_combine_list) through vernier.lowlevel (cffi), so a change in src/ shows up in the price.
Per-call dimensions of the shape (T_seg, P, N, G, tree levels, delta, tile band / sample rate) are kept; count
dimensions (segments, columns, templates, row length) are cut to keep one call between ~5 ms and ~0.5 s. Where a
per-call dimension itself had to be capped (very long zoom spans), the result carries `capped: {...}` and the price is
per unit at the capped size (linear extrapolation). Inputs are noise (chi2_4 powers / Gaussian F-statistic
components), so thresholds pass the designed fraction of templates.

Public: measure(ll, key, reps=5, min_ns=..., seed=...) -> {"ns_per_unit": [..], "unit": .., "units": {..}, ...}
"""
import math
import os
import time

import numpy as np

from . import bench_calls as _bc

CAP_SAMPLES = 1 << 22        # band series samples per channel (spectra probes)
CAP_ZOOM = 1 << 21           # zoom span samples (cost is linear in the span: price extrapolated)
CAP_FLOATS = 1 << 24         # synthetic spectra floats
CAP_LATTICE = 1 << 28        # synthetic spectra floats of the lattice INCOH_DIRECT probe (1 GiB: rows must stream)
MIN_CALL_NS = 5e6            # aim: one timed call >= 5 ms
PASS_SAMPLES = 1 << 21       # pass_sample units per pass probe call (wls); the fp64 reference resampler gets 2^15
PASS_SAMPLES_REF = 1 << 15
T_SFT = 1800.0
GPS0 = 1368975618.0

VN = dict(  # enum values of include/vernier.h used here
    SPEC={"fft_seg": 0, "dib": 1, "h4": 2, "sc_a": 3, "fstat_seg": 4, "zoom": 5, "coh_span": 6},
    EMIT={"power": 0, "complex": 1},
    COMB={"INCOH_DIRECT": 0, "INCOH_TREE": 1, "COH_SEGCOMB": 2, "COH_DIRECT": 3, "MAXPLUS_TRACK": 4},
    VAR={"auto": 0, "row": 1, "blk64": 2, "bcc": 3, "child_batch": 4, "shared": 5, "fdmt": 10, "mc_fdmt": 11, "cs_fdmt": 12,
         "rec": 20, "sincos": 21, "d4": 22, "xfft": 23, "span_fft": 30, "zoom": 31, "dft": 32, "vanherk": 40,
         "naive": 41},
    BANK={"fftgrid": 0, "a3star": 1, "a2star": 2, "rect_fmean": 3, "children": 4},
    SEGSEL_ALL=1, SHIFT_NONE=0, SHIFT_PER_SEGMENT=3, RNG_TILE_BOX=0xFFFFFFFF, RNG_SUBBIN_SHIFT=2,
)


class ProbeError(RuntimeError):
    pass


# ---- helpers -------------------------------------------------------------------------------------------------------
class _Arena:
    def __init__(self, ll, limit=0):
        self.ll = ll
        p = ll.ffi.new("vn_arena **")
        ll.check(ll.lib.vn_arena_create(int(limit), p), "vn_arena_create")
        self.ptr = p[0]

    def mark(self):
        return self.ll.lib.vn_arena_mark(self.ptr)

    def release(self, m):
        self.ll.lib.vn_arena_release(self.ptr, m)

    def close(self):
        if self.ptr is not None:
            self.ll.lib.vn_arena_destroy(self.ptr)
            self.ptr = None


def _ptr(ll, a, ctype):
    return ll.ffi.cast(ctype + " *", ll.ffi.from_buffer(a))


def _counters(ll):
    return ll.ffi.new("vn_counters *")


def _units(ll, c):
    return {name: int(c.u[i]) for i, name in enumerate(ll.unit_names) if c.u[i]}


def _timed(fn, n_inner=1):
    t0 = time.perf_counter_ns()
    for _ in range(n_inner):
        fn()
    return float(time.perf_counter_ns() - t0)


# ---- synthetic data: SFT arrays + timing -> vn_data, probe plan for prep structs ------------------------------------
def _timing(t0, t1, seed):
    dt = 60.0
    n = int(math.ceil((t1 - t0) / dt)) + 8
    t = t0 - 4 * dt + dt * np.arange(n)
    yr, day = 3.15581e7, 86164.09
    ph = np.random.default_rng(seed).uniform(0, 2 * np.pi, 2)
    delay = 495.0 * np.cos(2 * np.pi * t / yr + ph[0]) + 0.021 * np.cos(2 * np.pi * t / day + ph[1])
    ddelay = (-495.0 * 2 * np.pi / yr * np.sin(2 * np.pi * t / yr + ph[0])
              - 0.021 * 2 * np.pi / day * np.sin(2 * np.pi * t / day + ph[1]))
    a = 0.4 * np.cos(2 * np.pi * t / day + ph[1]) + 0.1
    b = 0.35 * np.sin(2 * np.pi * t / day + ph[1]) - 0.05
    return {"t0_gps": float(t[0]), "dt": dt, "delay": delay, "ddelay": ddelay, "a": a, "b": b}


INJ_TIMING_ENV = "VERNIER_INJ_TIMING"
INJ_TIMING_MODES = ("toy", "exact")


def inj_timing_mode(mode=None):
    """Timing-table mode of the synthetic injection data: `mode` if given, else $VERNIER_INJ_TIMING,
    else "toy" (the historical default: `_timing`, random-phase sinusoids, not detector physics).  "exact" = the
    analytic JKS (1998) / LAL-equivalent a(t), b(t) and Keplerian Roemer delay of the plan's sky
    (`vernier._data._analytic_timing_table`)."""
    m = str(mode if mode is not None else (os.environ.get(INJ_TIMING_ENV) or "toy")).strip().lower()
    if m not in INJ_TIMING_MODES:
        raise ValueError(f"injection timing mode {m!r}: expected one of {INJ_TIMING_MODES}")
    return m


def exact_timing(detector, ra, dec, t0, t1, dt=60.0):
    """Exact (analytic JKS / LAL-equivalent) timing table of `detector` for the sky (ra, dec) [rad] covering
    [t0, t1] GPS, in the dict format of `_timing` (t0_gps, dt, delay, ddelay, a, b)."""
    from ._data import _analytic_timing_table
    tab = _analytic_timing_table(str(detector), float(ra), float(dec), float(t0), float(t1), dt=float(dt))
    return {"t0_gps": float(tab.t0_gps), "dt": float(tab.dt), "delay": np.asarray(tab.delay, dtype=np.float64),
            "ddelay": np.asarray(tab.ddelay, dtype=np.float64), "a": np.asarray(tab.a, dtype=np.float64),
            "b": np.asarray(tab.b, dtype=np.float64)}


def synthetic_timing(detector, t0, t1, seed, sky=None, mode=None):
    """Timing table of synthetic test data: the toy `_timing(t0, t1, seed)` (default) or, in "exact" mode
    (`mode` or $VERNIER_INJ_TIMING), `exact_timing` of `detector` at `sky` ({"ra", "dec"} [rad], e.g. the plan's
    box sky).  Both cover [t0, t1]; workers that scale h0 from the data's own a, b stay self-consistent."""
    if inj_timing_mode(mode) == "exact":
        if sky is None:
            raise ValueError("exact injection timing needs the sky position")
        return exact_timing(detector, sky["ra"], sky["dec"], t0, t1)
    return _timing(t0, t1, seed)


def probe_plan(tile_df, fs_over_band, T_read, f0=200.0, taps=12, resampler="wls", merge=True):
    """A minimal valid one-tile plan whose prep/box/tile structs drive the pass probe."""
    T_seg = T_read / 2.0
    return {
        "schema": "vernier-plan/1", "meta": {"name": "bench-pass-probe"},
        "box": {"sky": {"ra": 6.1237, "dec": 1.0267}, "ref_time_gps": GPS0 + 0.5 * T_read, "f": [f0, f0 + tile_df],
                "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0}, "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [GPS0, GPS0 + T_read], "T_read": T_read,
                 "T_sft": T_SFT, "noise": "known"},
        "prep": {"resampler": {"kind": resampler, "taps": taps}, "fs_over_band": fs_over_band,
                 "dechirp": "tile_centre", "merge_detectors": bool(merge), "tile": {"df_hz": tile_df}},
        "spectra": [{"id": "s", "kind": "fstat_seg" if merge else "fft_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": 2}, "P": 1}],
        "stages": [{"k": 0, "T": T_seg, "L": T_read, "N": 2, "spectra": "s",
                    "combine": {"kind": "INCOH_DIRECT", "variant": "row"}, "bank": {"kind": "fftgrid"},
                    "select": {"kind": "union_final", "alpha": 0.01, "x": 1e9, "dof": 8}}],
        "rng": {"seed": 4711, "generator": "philox4x32-10"}}


_PS_CACHE = {}
_SYN = {}
_SEEN = set()
_W = [1]  # 1: one untimed warm-up call before the samples (first time a worker measures a key), else 0


def pass_setup(ll, tile_df, fs_over_band, T_read, **kw):
    """PassSetup cached per arguments (the synthetic data are the expensive part); keeps the last 3."""
    key = (id(ll), round(tile_df, 9), round(fs_over_band, 9), round(T_read, 3), tuple(sorted(kw.items())))
    ps = _PS_CACHE.get(key)
    if ps is None:
        while len(_PS_CACHE) >= 3:
            _PS_CACHE.pop(next(iter(_PS_CACHE)))
        ps = _PS_CACHE[key] = PassSetup(ll, tile_df, fs_over_band, T_read, **kw)
    return ps


class PassSetup:
    """Synthetic 2-detector data set + decoded prep/box/tile of a one-tile probe plan."""

    def __init__(self, ll, tile_df, fs_over_band, T_read, taps=12, resampler="wls", merge=True, seed=1):
        from . import lowlevel, plan as planmod
        T_read = max(2 * T_SFT, math.ceil(T_read / T_SFT) * T_SFT)
        self.ll, self.T_read = ll, T_read
        p = probe_plan(tile_df, fs_over_band, T_read, taps=taps, resampler=resampler, merge=merge)
        self.plan = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        g = self.plan.tile(0)
        lo, hi = g["read_lo_hz"], g["read_hi_hz"]
        k0 = int(math.floor(lo * T_SFT)) - 2
        nb = int(math.ceil((hi - lo) * T_SFT)) + 5
        n_sft = int(round(T_read / T_SFT))
        rng = np.random.default_rng(seed)
        arrays, timing = [], []
        for X, det in enumerate(("H1", "L1")):
            z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * math.sqrt(T_SFT / 4.0)
            arrays.append({"detector": det, "T_sft": T_SFT, "k0": k0, "t_start": GPS0 + T_SFT * np.arange(n_sft),
                           "bins": z.astype(np.complex64), "sqrt_sn": None})
            timing.append(_timing(GPS0 - 600.0, GPS0 + T_read + 600.0, seed + X))
        self.data = lowlevel.Data(ll, {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
                                       "sqrt_sn_known": [1.0, 1.0], "detectors": ["H1", "L1"]})
        ffi = ll.ffi
        self.prep = ffi.new("vn_prep_spec *", self.plan.prep())
        self.box = ffi.new("vn_box *", self.plan.box())
        self.tile = ffi.new("vn_tile_geom *")
        ll.check(ll.lib.vn_plan_tile(self.plan.ptr, self.data.ptr, 0, self.tile), "vn_plan_tile")

    def run(self, arena):
        bs = self.ll.ffi.new("vn_bandseries *")
        cnt = _counters(self.ll)
        self.ll.check(self.ll.lib.vn_prep_bandseries(self.data.ptr, self.prep, self.box, self.tile, arena.ptr, bs,
                                                     cnt), "vn_prep_bandseries")
        return bs, cnt


# ---- synthetic segment spectra ---------------------------------------------------------------------------------------
class SynthSpectra:
    def __init__(self, ll, emit, n_seg, n_col, n_bins, pad, P, T_seg, seed=7, t_mid=None, col_fd=None, fast=False):
        ffi = ll.ffi
        rng = np.random.default_rng(seed)
        stride = ((n_bins + 2 * pad + 15) // 16) * 16
        self.keep = []

        def keep(a):
            a = np.ascontiguousarray(a)
            self.keep.append(a)
            return a

        tm = keep(np.asarray(t_mid if t_mid is not None else (np.arange(n_seg) - 0.5 * (n_seg - 1)) * T_seg,
                             dtype=np.float64))
        cf = keep(np.asarray(col_fd if col_fd is not None else np.zeros(n_col), dtype=np.float64))
        cfdd = keep(np.zeros(n_col))
        sub = keep(np.zeros(n_seg))
        k0 = keep(np.zeros(n_seg, dtype=np.int64))
        act = keep(np.ones(n_seg, dtype=np.uint8))
        abc = keep(np.tile(np.array([1.0, 1.0, 0.05]), (n_seg, 1)))
        if emit == "power" and fast:   # chi2_4 = Exp(mean 2) + Exp(mean 2): float32 generation, ~10x faster
            data = keep(rng.standard_exponential((n_seg, n_col, stride), dtype=np.float32))
            data *= 2.0
            for _s in range(n_seg):
                _tmp = rng.standard_exponential((n_col, stride), dtype=np.float32)
                _tmp *= 2.0
                data[_s] += _tmp
            del _tmp
        elif emit == "power":
            data = keep(rng.chisquare(4.0, size=(n_seg, n_col, stride)).astype(np.float32))
        else:
            data = keep((rng.standard_normal((1, n_seg, n_col, stride, 4)) * math.sqrt(0.5)).astype(np.float32))
        sp = ffi.new("vn_segspectra *")
        sp.emit = VN["EMIT"][emit]
        sp.n_seg, sp.n_col, sp.n_bins, sp.pad_bins, sp.P = n_seg, n_col, n_bins, pad, P
        sp.n_det_out, sp.stride, sp.T_seg, sp.f_het = 1, stride, T_seg, 200.0
        sp.t_mid, sp.col_fd, sp.col_fdd = _ptr(ll, tm, "double"), _ptr(ll, cf, "double"), _ptr(ll, cfdd, "double")
        sp.subbin_u, sp.abc = _ptr(ll, sub, "double"), _ptr(ll, abc, "double")
        sp.k0, sp.seg_active = _ptr(ll, k0, "int64_t"), _ptr(ll, act, "uint8_t")
        sp.data = _ptr(ll, data, "float")
        self.sp, self.stride, self.df = sp, stride, 1.0 / (P * T_seg)


def _templates(ll, f, fd=None, fdd=None):
    n = len(f)
    arrs = [np.ascontiguousarray(f, dtype=np.float64),
            np.ascontiguousarray(fd if fd is not None else np.zeros(n), dtype=np.float64),
            np.ascontiguousarray(fdd if fdd is not None else np.zeros(n), dtype=np.float64)]
    t = ll.ffi.new("vn_templates *")
    t.n = t.cap = n
    for d in range(3):
        t.lam[d] = _ptr(ll, arrs[d], "double")
    return t, arrs


def _comb_spec(ll, kind, variant, **kw):
    c = ll.ffi.new("vn_combine_spec *")
    c.kind = VN["COMB"][kind]
    c.variant = VN["VAR"].get(variant, 0)
    c.N = int(kw.get("N", 1))
    c.G = int(kw.get("G", 1))
    for k in ("tree_L", "tree_G_inc", "tree_Ms", "tree_TF", "delta_minus", "delta_plus", "J", "J_cells"):
        if k in kw:
            setattr(c, k, int(kw[k]))
    return c


def _sel(ll, x):
    s = ll.ffi.new("vn_select_spec *")
    s.kind = 1  # fixed
    s.x = float(x)
    return s


def _null_x(dof, q):
    from scipy import stats
    return float(stats.chi2.isf(q, dof))


# ---- probes ---------------------------------------------------------------------------------------------------------
def _probe_pass(ll, key, reps, seed):
    sh = key["shape"]
    target = PASS_SAMPLES_REF if key["variant"] == "sinc_ref" else PASS_SAMPLES
    T = max(2 * T_SFT, min(target / (int(sh.get("n_det", 2)) * sh["tile_df_hz"]), 400 * 86400.0))
    ps = pass_setup(ll, sh["tile_df_hz"], sh["fs_over_band"], T, taps=sh.get("taps", 12), resampler=key["variant"],
                   merge=sh.get("merge", True), seed=1)
    ar = _Arena(ll)
    out = []
    units = {}
    try:
        for r in range(reps + _W[0]):
            m = ar.mark()
            t0 = time.perf_counter_ns()
            bs, cnt = ps.run(ar)
            dt = time.perf_counter_ns() - t0
            units = _units(ll, cnt)
            ar.release(m)
            if r >= _W[0]:
                out.append(dt / max(1, units.get("pass_sample", 0)))
    finally:
        ar.close()
    return {"ns_per_unit": out, "unit": "pass_sample", "units": units, "probe": {"T_read_s": ps.T_read}}


def _spectra_spec(ll, sh, kind, n_seg, n_col_fd):
    s = ll.ffi.new("vn_spectra_spec *")
    s.kind = VN["SPEC"][kind]
    s.emit = VN["EMIT"][sh["emit"]]
    s.T_seg = float(sh["T_seg"])
    s.n_seg = n_seg
    s.segments.kind = VN["SEGSEL_ALL"]
    s.segments.count = n_seg
    s.P = int(sh["P"])
    s.n_col_fd = int(n_col_fd)
    s.n_col_fdd = int(sh.get("n_col_fdd", 1))
    s.pad_bins = 4
    s.sc_R = int(sh.get("sc_R", 0))
    s.subbin_shift = VN["SHIFT_PER_SEGMENT"] if sh.get("subbin") == "per_segment" else VN["SHIFT_NONE"]
    s.lazy = 0
    s.read_factor = 1.0
    return s


def _probe_spectra(ll, key, reps, seed):
    sh, kind = key["shape"], key["variant"]
    fs = sh["tile_df_hz"] * sh["fs_over_band"]
    T_seg = float(sh["T_seg"])
    seg_samp = T_seg * fs
    if seg_samp > CAP_SAMPLES:
        raise ProbeError(f"segment of {seg_samp:.3g} samples exceeds the probe cap")
    n_seg = int(max(1, min(4, CAP_SAMPLES // max(1, seg_samp))))
    per_col_kinds = ("fstat_seg", "coh_span")  # columns are independent calls of the same size
    n_col_fd = min(int(sh["n_col_fd"]), 2) if kind in per_col_kinds else int(sh["n_col_fd"])
    T = n_seg * T_seg + 2 * T_SFT
    ps = pass_setup(ll, sh["tile_df_hz"], sh["fs_over_band"], T, seed=1,
                   merge=sh["emit"] != "power" or kind in per_col_kinds)
    ar = _Arena(ll)
    out, units = [], {}
    try:
        bs, _ = ps.run(ar)
        if kind in per_col_kinds and not bs.weight:
            raise ProbeError("band series without weights")
        spec = _spectra_spec(ll, sh, kind, n_seg, n_col_fd)
        tile = ll.ffi.new("vn_tile_geom *", ps.tile[0])
        if int(sh["n_col_fd"]) > 1:  # columns spread over a small fd range (per-call cost does not depend on it)
            tile.fd[0], tile.fd[1] = -1e-9, 0.0
        rng = ll.ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(4711, 0, VN["RNG_TILE_BOX"],
                                                                       VN["RNG_SUBBIN_SHIFT"], 0))
        n_unit = n_seg * n_col_fd * int(sh.get("n_col_fdd", 1))
        if key.get("device") == "cuda":
            ll.lib.vn_gpu_set_active_backend(3)
        for r in range(reps + _W[0]):
            m = ar.mark()
            sp = ll.ffi.new("vn_segspectra *")
            cnt = _counters(ll)
            t0 = time.perf_counter_ns()
            ll.check(ll.lib.vn_spectra(spec, bs, tile, rng, ar.ptr, sp, cnt), f"vn_spectra({kind})")
            dt = time.perf_counter_ns() - t0
            units = _units(ll, cnt)
            ar.release(m)
            if r >= _W[0]:
                out.append(dt / n_unit)
    finally:
        ar.close()
    return {"ns_per_unit": out, "unit": "seg_col", "units": units,
            "probe": {"n_seg": n_seg, "n_col_fd": n_col_fd, "fs_hz": 1.0 / bs.dt, "fs_shape_hz": fs}}


def _cap_bins(n_bins, n_rows):
    return int(max(64, min(n_bins, CAP_FLOATS // max(1, n_rows))))


def _lattice_bank(ll, key, seed, max_cols=(64, 4, 1)):
    """The stage's real bank realised on the middle tile of its panel plan (vn_bank_realise), restricted to a block
    of max_cols columns (c1, c2, c3) around the centre; full f lines. Returns (bank, box, tile, stage, plan)."""
    import json as _json
    from pathlib import Path
    from . import lowlevel, plan as planmod
    src = key["src"]
    root = Path(__file__).resolve().parents[2]
    plan = _json.loads((root / src["plan"]).read_text())
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    ffi, lib = ll.ffi, ll.lib
    k = int(src["stage"])
    st = ffi.new("vn_stage_spec *", cp.stage(k))
    box = ffi.new("vn_box *", cp.box())
    tile = ffi.new("vn_tile_geom *")
    ll.check(lib.vn_plan_tile(cp.ptr, ffi.NULL, cp.n_tiles() // 2, tile), "vn_plan_tile")
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(int(plan["rng"]["seed"]), k, VN["RNG_TILE_BOX"], 1,
                                                            st.bank.rng_stream))
    bank = ffi.new("vn_bank_tile *")
    ll.check(lib.vn_bank_realise(st, box, tile, rng, bank), "vn_bank_realise")
    full = [int(bank.hi[d] - bank.lo[d]) for d in range(4)]
    return bank, box, tile, st, plan, full


def _bank_blocks(ll, bank, fr1=(0.03, 0.15, 0.3, 0.45, 0.6, 0.75, 0.9, 0.98), fr2=(0.1, 0.5, 0.9), w1=8):
    """Sub-banks spread over the whole column range (c1 x c2): lines of every length, as in a full tile."""
    lo, hi = [int(bank.lo[d]) for d in range(4)], [int(bank.hi[d]) for d in range(4)]
    out = []
    for f2 in (fr2 if hi[2] - lo[2] > 1 else (0.0,)):
        c2 = lo[2] + min(hi[2] - lo[2] - 1, int(f2 * (hi[2] - lo[2])))
        for f1 in fr1:
            n1 = hi[1] - lo[1]
            a = lo[1] + min(max(0, n1 - w1), int(f1 * n1))
            b = ll.ffi.new("vn_bank_tile *", bank[0])
            b.lo[1], b.hi[1] = a, min(hi[1], a + w1)
            b.lo[2], b.hi[2] = c2, c2 + 1
            out.append(b)
    return out


def _probe_incoh_direct_lattice(ll, key, reps, seed):
    sh, var = key["shape"], key["variant"]
    bank, box, tile, st, plan, full = _lattice_bank(ll, key, seed)
    N, P, T_seg = int(sh["N"]), int(sh["P"]), float(sh["T_seg"])
    spj = next(x for x in plan["spectra"] if x["id"] == plan["stages"][int(key["src"]["stage"])]["spectra"])
    # the provider's REALISED segment length: n_fft / (P fs) with fs = tile band x fs_over_band (vn_spectra_fft_size);
    # it can differ from the plan's T_seg, which moves the bank's f step off whole bins (kernel fallback path)
    from . import lowlevel, plan as planmod
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    i_sp = [x["id"] for x in plan["spectra"]].index(spj["id"])
    sspec = ll.ffi.new("vn_spectra_spec *", cp.spectra(i_sp))
    T_plan = T_seg
    if not hasattr(ll.lib, "vn_spectra_segments"):
        # libraries before I10 (main <= 6ab0a98): fs = band x fs_over_band and the FFT length rounded up to a size
        # class, so the realised segment is n_fft / (P fs), not the plan's T_seg. With I10 the executor picks fs per
        # tile so that P T_seg fs is a size class: the realised length equals the plan's.
        fs = float(tile.band_hz) * float(cp.prep().fs_over_band)
        n_fft = int(ll.lib.vn_spectra_fft_size(sspec, tile, fs))
        if n_fft > 0:
            T_seg = n_fft / (P * fs)
    cols = spj.get("cols", {})
    n_col = int(cols.get("fd", 1) * cols.get("fdd", 1))   # all provider columns: rows stream from memory as in a run
    w = plan["data"]["window_gps"]
    t_off = 0.5 * (w[0] + w[1]) - plan["box"]["ref_time_gps"]
    t_mid = (np.arange(N) - 0.5 * (N - 1)) * T_seg + t_off
    # rows exactly as the provider emits them (src/spectra/spectra.c, per-segment k0 / n_bins rule): relative to the
    # heterodyne f_het = tile f_c, widened by the drift of the tile's fd/fdd range about its centre track at t_s
    pad = int(spj.get("pad_bins", 0))
    df_out = 1.0 / (P * T_seg)
    f_het = float(tile.f_c)
    rng_u = np.random.default_rng(seed)
    u = rng_u.uniform(0, 1, N) if spj.get("subbin_shift") == "per_segment" else np.zeros(N)
    k0s, nb = np.zeros(N, dtype=np.int64), 1
    for i, ts in enumerate(t_mid):
        d1 = sorted(((tile.fd[0] - tile.fd_c) * ts, (tile.fd[1] - tile.fd_c) * ts))
        d2 = (0.5 * (tile.fdd[0] - tile.fdd_c) * ts * ts, 0.5 * (tile.fdd[1] - tile.fdd_c) * ts * ts)
        klo = math.floor((tile.f[0] + d1[0] + d2[0] - f_het) / df_out - u[i] + 1e-9)
        khi = math.ceil((tile.f[1] + d1[1] + d2[1] - f_het) / df_out - u[i] - 1e-9) + 1
        k0s[i] = klo
        nb = max(nb, int(khi - klo))
    capped = {}
    if N * n_col * nb > CAP_LATTICE:
        capped["n_col"] = [n_col, max(1, int(CAP_LATTICE // (N * nb)))]
        n_col = capped["n_col"][1]
    ck = ("lattice", key["src"]["plan"], key["src"]["stage"], seed)
    S = _SYN.get(ck)
    if S is None:   # up to 1 GiB of synthetic rows: generated once per worker and key (A/B rounds reuse them)
        _SYN.clear()
        import gc as _gc
        _gc.collect()
        S = _SYN[ck] = SynthSpectra(ll, "power", N, n_col, nb, pad, P, T_seg, seed=seed, t_mid=t_mid,
                                    col_fd=np.linspace(tile.fd[0], tile.fd[1], n_col), fast=True)
    S.keep[4][:] = k0s          # k0 per segment
    S.keep[3][:] = u            # sub-bin shifts
    S.sp.f_het = f_het
    spec = _comb_spec(ll, "INCOH_DIRECT", var, N=N)
    sel = ll.ffi.new("vn_select_spec *", st.select)
    blocks = _bank_blocks(ll, bank)
    # bound the work: blocks in an interleaved order (spread over the range), as many as ~3e7 templates allow
    n_max = int(max(3, min(len(blocks), math.ceil(1.2e7 / max(1.0, 8.0 * max(1, full[0]))))))
    order = sorted(range(len(blocks)), key=lambda i: ((i * 7) % len(blocks)))
    blocks = [blocks[i] for i in order[:n_max]]
    ar = _Arena(ll)
    try:
        def call(cnt):
            for b in blocks:
                m = ar.mark()
                out = ll.ffi.new("vn_survivors *")
                ll.check(ll.lib.vn_combine_full_bank_x(spec, S.sp, b, box, tile, sel, ar.ptr, out, cnt),
                         f"INCOH_DIRECT/{var} (lattice)")
                ar.release(m)
        return _repeat(ll, ar, call, "template", reps, capped,
                       {"blocks": len(blocks), "bank_full": full, "n_bins": nb, "n_col": n_col,
                        "T_seg_plan": T_plan, "T_seg_realised": T_seg,
                        "f_step_bins": float(2 * bank.gen[0][0] * P * T_seg)})
    finally:
        ar.close()


def _probe_incoh_direct(ll, key, reps, seed):
    sh, var = key["shape"], key["variant"]
    if key.get("src") and not sh["list"] and sh.get("bank") not in (None, "fftgrid"):
        return _probe_incoh_direct_lattice(ll, key, reps, seed)
    N, P, T_seg = int(sh["N"]), int(sh["P"]), float(sh["T_seg"])
    ar = _Arena(ll)
    capped = {}
    try:
        if not sh["list"]:
            n_col = min(int(sh.get("n_col", 1)), 4)
            nb = _cap_bins(int(sh["n_bins"]), N * n_col)
            if nb < sh["n_bins"]:
                capped["n_bins"] = [int(sh["n_bins"]), nb]
            S = SynthSpectra(ll, "power", N, n_col, nb, 16, P, T_seg, seed=seed)
            bank = ll.ffi.new("vn_bank_tile *")
            bank.kind, bank.ndim = VN["BANK"]["fftgrid"], 2
            bank.gen[0][0] = S.df
            bank.lo[0], bank.hi[0] = 0, nb
            bank.lo[1], bank.hi[1] = 0, n_col
            sel = _sel(ll, _null_x(4 * N, 1e-3))
            spec = _comb_spec(ll, "INCOH_DIRECT", var, N=N)

            def call(cnt):
                out = ll.ffi.new("vn_survivors *")
                ll.check(ll.lib.vn_combine_full_bank_x(spec, S.sp, bank, ll.ffi.NULL, ll.ffi.NULL, sel, ar.ptr, out,
                                                      cnt), f"INCOH_DIRECT/{var}")
        else:
            nb = _cap_bins(4096, N)
            S = SynthSpectra(ll, "power", N, 1, nb, 16, P, T_seg, seed=seed)
            n_t = int(max(256, min(65536, 2e7 / max(1, N))))
            f = (32 + np.random.default_rng(seed).uniform(0, nb - 64, n_t)) * S.df
            tpl, keep = _templates(ll, f)
            stat = np.zeros(n_t, dtype=np.float32)
            spec = _comb_spec(ll, "INCOH_DIRECT", var, N=N)

            def call(cnt):
                ll.check(ll.lib.vn_combine_list(spec, S.sp, tpl, _ptr(ll, stat, "float"), cnt), f"INCOH_DIRECT/{var}")
        return _repeat(ll, ar, call, "template", reps, capped)
    finally:
        ar.close()


def _repeat(ll, ar, call, unit, reps, capped=None, extra=None):
    """Warm-up call (also sizes the inner loop so one timed sample lasts >= MIN_CALL_NS), then reps samples."""
    out, units = [], {}
    n_inner = 1
    for r in range(reps + _W[0]):
        cnt = _counters(ll)
        t0 = time.perf_counter_ns()
        for _ in range(n_inner):
            m = ar.mark()
            call(cnt)
            ar.release(m)
        dt = time.perf_counter_ns() - t0
        units = _units(ll, cnt)
        if r == 0 and n_inner == 1:
            n_inner = int(max(1, min(1000, math.ceil(MIN_CALL_NS / max(1.0, dt)))))
            if not _W[0]:  # no warm-up call: this first sample stands, later ones use the sized inner loop
                out.append(dt / max(1, units.get(unit, 0)))
                continue
        if r >= _W[0]:
            n = units.get(unit, 0)
            if n <= 0:
                raise ProbeError(f"kernel counted no {unit}")
            out.append(dt / n)
    res = {"ns_per_unit": out, "unit": unit, "units": units}
    if capped:
        res["capped"] = capped
    if extra:
        res["probe"] = extra
    return res


def _probe_incoh_tree(ll, key, reps, seed):
    sh, var = key["shape"], key["variant"]
    L, G_inc, Ms, TF = int(sh["L"]), int(sh.get("G_inc", 1)), int(sh.get("Ms", 0)), int(sh.get("TF", 4096))
    P, T_seg = int(sh["P"]), float(sh["T_seg"])
    M_seg = (1 << L) * G_inc
    nb_full = int(sh["n_bins"])
    pad = 64
    n_fd_full = int(max(2, min(int(sh.get("n_fd", 64)), 2 * M_seg)))
    nf = int(max(1024, min(nb_full, CAP_FLOATS // max(1, M_seg) - 2 * pad - 64,
                           1e9 / max(1.0, float(n_fd_full) * L * 4.0))))
    capped = {"n_bins": [nb_full, nf]} if nf < nb_full else {}
    dt_leaf = G_inc * T_seg
    t_mid = np.array([(s // G_inc) * dt_leaf for s in range(M_seg)], dtype=np.float64)
    ar = _Arena(ll)
    try:
        S = SynthSpectra(ll, "power", M_seg, 1, nf + 64, pad, P, T_seg, seed=seed, t_mid=t_mid)
        bank = ll.ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = VN["BANK"]["rect_fmean"], 3
        bank.gen[0][0] = S.df
        bank.gen[1][1] = -S.df / max(1, (1 << L) - 1) / dt_leaf
        bank.origin[0] = 30.0 * S.df
        # all drift templates of a row (the tree computes every slope of a row at once), capped at 4 M_seg; the
        # row length is cut instead to bound the work
        n_fd = n_fd_full
        bank.lo[0], bank.hi[0] = 0, nf
        bank.lo[1], bank.hi[1] = 0, n_fd
        bank.lo[2], bank.hi[2] = 0, 1
        spec = _comb_spec(ll, "INCOH_TREE", var, N=M_seg, tree_L=L, tree_G_inc=G_inc, tree_Ms=Ms, tree_TF=TF)
        sel = _sel(ll, _null_x(4 * M_seg, 1e-3))

        def call(cnt):
            out = ll.ffi.new("vn_survivors *")
            ll.check(ll.lib.vn_combine_full_bank_x(spec, S.sp, bank, ll.ffi.NULL, ll.ffi.NULL, sel, ar.ptr, out, cnt),
                     f"INCOH_TREE/{var}")
        return _repeat(ll, ar, call, "template", reps, capped, {"M_seg": M_seg, "n_fd": n_fd})
    finally:
        ar.close()


def _probe_coh_segcomb(ll, key, reps, seed):
    sh, var = key["shape"], key["variant"]
    N, G, P, T_seg = int(sh["N"]), int(sh.get("G", 1)), int(sh["P"]), float(sh["T_seg"])
    n_seg = N * G
    nb = int(max(64, min(1024, CAP_FLOATS // (4 * max(1, n_seg)))))
    if n_seg * (nb + 32) * 4 > 4 * CAP_FLOATS:
        raise ProbeError(f"{n_seg} segments too many for the probe")
    ar = _Arena(ll)
    try:
        S = SynthSpectra(ll, "complex", n_seg, 1, nb, 16, P, T_seg, seed=seed)
        n_t = int(max(64, min(16384, 3e6 / max(1, n_seg))))
        df_child = 1.0 / (P * T_seg * n_seg)
        f = (32 + np.random.default_rng(seed).uniform(0, nb - 64, n_t)) * S.df + df_child * 0.25
        tpl, keep = _templates(ll, f)
        stat = np.zeros(n_t, dtype=np.float32)
        spec = _comb_spec(ll, "COH_SEGCOMB", var, N=N, G=G)

        def call(cnt):
            ll.check(ll.lib.vn_combine_list(spec, S.sp, tpl, _ptr(ll, stat, "float"), cnt), f"COH_SEGCOMB/{var}")
        return _repeat(ll, ar, call, "template", reps, None, {"templates": n_t, "n_bins": nb})
    finally:
        ar.close()


def _probe_coh_direct(ll, key, reps, seed):
    """Lazy zoom / coh_span spectra on survivor templates plus the COH_DIRECT combine (ns per template)."""
    sh = key["shape"]
    if not sh.get("lazy"):
        raise ProbeError("COH_DIRECT on precomputed spectra: not probed (cheap)")
    fs = float(sh["fs_hz"])
    T_span = float(sh["span_T"]) * float(sh.get("read_factor", 1.0) or 1.0)
    span_samp = T_span * fs
    capped = {}
    T_use = T_span
    if span_samp > CAP_ZOOM:
        T_use = CAP_ZOOM / fs
        capped["span_samples"] = [span_samp, CAP_ZOOM]
    tile_df = fs / 1.25
    ps = pass_setup(ll, tile_df, 1.25, T_use + 2 * T_SFT, seed=1, merge=True)
    ar = _Arena(ll)
    try:
        bs, _ = ps.run(ar)
        shc = dict(sh, emit="complex", T_seg=T_use / max(1.0, float(sh.get("read_factor", 1.0) or 1.0)),
                   n_col_fd=1, n_col_fdd=1)
        spec = _spectra_spec(ll, shc, sh["spectra_kind"], 1, 1)
        spec.lazy = 1
        spec.read_factor = float(sh.get("read_factor", 1.0) or 1.0)
        tile = ll.ffi.new("vn_tile_geom *", ps.tile[0])
        rng = np.random.default_rng(seed)
        nbins = int(tile_df * float(shc["T_seg"]) * int(sh["P"]))
        if sh.get("list", True):   # survivors: one narrow request per template
            n_req = 4
            reqs = ll.ffi.new("vn_spectra_request[]", n_req)
            for i in range(n_req):
                c = int(rng.uniform(0.2, 0.8) * nbins)
                reqs[i].seg, reqs[i].col, reqs[i].bin_lo, reqs[i].bin_hi = 0, 0, c - 8, c + 8
            n_unit = n_req
        else:                      # full bank on zoom spectra: one request over the band, price per bin (template)
            n_req = 1
            reqs = ll.ffi.new("vn_spectra_request[]", 1)
            reqs[0].seg, reqs[0].col, reqs[0].bin_lo, reqs[0].bin_hi = 0, 0, 0, nbins
            n_unit = max(1, nbins)

        def call(cnt):
            sp = ll.ffi.new("vn_segspectra *")
            ll.check(ll.lib.vn_spectra_lazy(spec, bs, tile, reqs, n_req, ar.ptr, sp, cnt),
                     f"vn_spectra_lazy({sh['spectra_kind']})")
        out, units = [], {}
        for r in range(reps + _W[0]):
            m = ar.mark()
            cnt = _counters(ll)
            t0 = time.perf_counter_ns()
            call(cnt)
            dt = time.perf_counter_ns() - t0
            units = _units(ll, cnt)
            ar.release(m)
            if r >= _W[0]:
                out.append(dt / n_unit)
        scale = (span_samp / CAP_ZOOM) if (capped and sh.get("list", True)) else 1.0
        res = {"ns_per_unit": [x * scale for x in out], "unit": "template", "units": units,
               "probe": {"requests": n_req, "span_samples": min(span_samp, CAP_ZOOM)}}
        if capped:
            res["capped"] = capped
        return res
    finally:
        ar.close()


def _probe_maxplus(ll, key, reps, seed):
    sh, var = key["shape"], key["variant"]
    N, P, T_seg = int(sh["N"]), int(sh["P"]), float(sh["T_seg"])
    dm, dp = sh.get("delta", [1, 1])
    nb = _cap_bins(int(sh["n_bins"]), N)
    capped = {"n_bins": [int(sh["n_bins"]), nb]} if nb < sh["n_bins"] else {}
    ar = _Arena(ll)
    try:
        S = SynthSpectra(ll, "power", N, 1, nb, 16, P, T_seg, seed=seed)
        bank = ll.ffi.new("vn_bank_tile *")
        bank.kind, bank.ndim = VN["BANK"]["fftgrid"], 2
        bank.gen[0][0] = S.df
        bank.lo[0], bank.hi[0] = 0, nb
        bank.lo[1], bank.hi[1] = 0, 1
        J = int(sh.get("J", 0))
        spec = _comb_spec(ll, "MAXPLUS_TRACK", var, N=N, delta_minus=dm, delta_plus=dp, J=J, J_cells=8 if J else 0)
        sel = _sel(ll, _null_x(4 * N, 1e-4) + 10.0)

        def call(cnt):
            out = ll.ffi.new("vn_survivors *")
            ll.check(ll.lib.vn_combine_full_bank_x(spec, S.sp, bank, ll.ffi.NULL, ll.ffi.NULL, sel, ar.ptr, out, cnt),
                     f"MAXPLUS_TRACK/{var}")
        return _repeat(ll, ar, call, "template", reps, capped)
    finally:
        ar.close()


PROBES = {
    "pass": _probe_pass,
    "spectra": _probe_spectra,
    "INCOH_DIRECT": _probe_incoh_direct,
    "INCOH_TREE": _probe_incoh_tree,
    "COH_SEGCOMB": _probe_coh_segcomb,
    "COH_DIRECT": _probe_coh_direct,
    "MAXPLUS_TRACK": _probe_maxplus,
}

# (kernel, variant) pairs with implemented CUDA kernels (expanded per G1 lever)
CUDA_SUPPORTED = {
    ("pass", "wls"),
    ("spectra", "fstat_seg"),
    ("spectra", "fft_seg"),
    ("spectra", "dib"),
    ("spectra", "h4"),
    ("spectra", "sc_a"),
    ("COH_SEGCOMB", "rec"),
    ("COH_SEGCOMB", "sincos"),
    ("COH_SEGCOMB", "d4"),
    ("COH_SEGCOMB", "xfft"),
    ("COH_SEGCOMB", "auto"),
    ("INCOH_DIRECT", "row"),
    ("INCOH_DIRECT", "blk64"),
    ("INCOH_DIRECT", "bcc"),
    ("INCOH_DIRECT", "child_batch"),
    ("INCOH_DIRECT", "auto"),
    ("INCOH_TREE", "fdmt"),
    ("INCOH_TREE", "mc_fdmt"),
    ("INCOH_TREE", "cs_fdmt"),
    ("INCOH_TREE", "auto"),
    ("MAXPLUS_TRACK", "vanherk"),
    ("MAXPLUS_TRACK", "naive"),
    ("MAXPLUS_TRACK", "auto"),
    ("COH_DIRECT", "zoom"),
}


def measure(ll, key, reps=5, seed=11):
    """Measure one (kernel, variant, impl, shape) key: reps timed calls after one warm-up call."""
    fn = PROBES.get(key["kernel"])
    if fn is None:
        raise ProbeError(f"no probe for kernel {key['kernel']}")
    dev = key.get("device", _bc.DEFAULT_DEVICE)
    use_cuda = False
    if dev != _bc.DEFAULT_DEVICE:
        # hook for workstream G: GPU probes call the same entry points with spec.backend = VN_BACKEND_GPU (or the
        # impl id of P1) once the library is built with GPU=1; until then a cuda key is reported, not timed
        if not getattr(ll, "gpu", False) and "gpu" not in str(ll.build_info().get("cflags", "")).lower():
            raise ProbeError(f"device {dev}: this library has no GPU backend (build with make GPU=1, workstream G)")
        if (key["kernel"], key["variant"]) not in CUDA_SUPPORTED:
            raise ProbeError(f"device {dev}: {key['kernel']}/{key['variant']} not yet ported to CUDA (G1)")
        use_cuda = True
    t0 = time.perf_counter()
    sid = _bc.shape_id(key["kernel"], key["variant"], key["shape"], key.get("impl", _bc.DEFAULT_IMPL), dev)
    _W[0] = 0 if sid in _SEEN else 1
    _SEEN.add(sid)
    if use_cuda:
        import gc as _gc
        if _SYN:
            _SYN.clear()
            _gc.collect()
        if len(_PS_CACHE) > 1:
            while len(_PS_CACHE) > 1:
                _PS_CACHE.pop(next(iter(_PS_CACHE)))
            _gc.collect()
        ll.lib.vn_gpu_tile_begin()
        ll.lib.vn_gpu_set_resident_mode(1)
        from . import impls as _reg
        _iid = _reg.impl_id(key["kernel"], key["variant"], key.get("impl", _bc.DEFAULT_IMPL))
        if _iid is not None and _iid > 0:
            ll.lib.vn_gpu_set_active_impl(key["kernel"].encode("ascii"), int(_iid))
        if key["kernel"] != "spectra":
            ll.lib.vn_gpu_set_active_backend(3)
    try:
        res = fn(ll, key, reps, seed)
    finally:
        if use_cuda:
            ll.lib.vn_gpu_set_active_impl(b"spectra", 0)
            ll.lib.vn_gpu_set_active_impl(b"combine", 0)
            ll.lib.vn_gpu_set_active_impl(b"pass", 0)
            ll.lib.vn_gpu_set_active_backend(0)
            ll.lib.vn_gpu_set_resident_mode(0)
            ll.lib.vn_gpu_tile_end()
            if key["kernel"] in ("COH_DIRECT", "spectra") and len(_PS_CACHE) >= 1:
                import gc as _gc
                _PS_CACHE.clear()
                _gc.collect()
    v = sorted(res["ns_per_unit"])
    res["median"] = v[len(v) // 2] if len(v) % 2 else 0.5 * (v[len(v) // 2 - 1] + v[len(v) // 2])
    res["spread"] = (v[-1] - v[0]) / res["median"] if res["median"] > 0 else 0.0
    res["probe_s"] = round(time.perf_counter() - t0, 4)
    res["id"] = _bc.shape_id(key["kernel"], key["variant"], key["shape"], key.get("impl", _bc.DEFAULT_IMPL), dev)
    return res
