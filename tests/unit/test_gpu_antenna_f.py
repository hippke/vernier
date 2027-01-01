# SPDX-License-Identifier: GPL-3.0-or-later
"""CUDA port of the sc_a antenna 'f' mode (4-dof F-statistic channels, exact window covariance).

- spectra: cuda_sc_a with antenna 'f' vs the CPU sc_a_fast_f at fp32 tolerance (columns, R, gaps, odd pad, sub-bin
  shift, 2 / 3 detectors, the rank-1 one-channel case), same seg_active and counters;
- plan eligibility: antenna 'f' (sc_a power, f32) runs whole-tile on the GPU, antenna 'ab' stays CPU-only;
- whole tile: b3e10 and the antenna 'f' frontier rows (frontier_scafix.jsonl) with antenna 'f' give the CPU candidates.
Skips cleanly on CPU-only builds."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod
from vernier.run import run as vernier_run

ROOT = Path(__file__).resolve().parents[2]
pytestmark = pytest.mark.gpu
VN_ANT_AB, VN_ANT_F = 1, 2


def _gpu_ll():
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _bandseries(ll, n_det, n_samp, dt, seed, gaps, const_w=False):
    rng = np.random.default_rng(seed)
    stride = ((n_samp + 15) // 16) * 16
    n_words = (n_samp + 63) // 64
    re = np.ascontiguousarray(rng.standard_normal((n_det, stride)).astype(np.float32))
    im = np.ascontiguousarray(rng.standard_normal((n_det, stride)).astype(np.float32))
    t = np.arange(stride, dtype=np.float64)
    w = np.zeros((2 * n_det, stride), dtype=np.float32)
    for d in range(n_det):
        if const_w:
            w[2 * d], w[2 * d + 1] = 0.7, -0.35
        else:   # antenna patterns modulated over a segment (sidereal-like), different per detector
            w[2 * d] = 0.6 * np.cos(2 * np.pi * t / 1500.0 + 0.9 * d) + 0.2 * np.cos(4 * np.pi * t / 1500.0) + 0.1
            w[2 * d + 1] = 0.5 * np.sin(2 * np.pi * t / 1500.0 + 0.9 * d) - 0.3 * np.sin(4 * np.pi * t / 1500.0 + d)
    valid = np.full((n_det, n_words), np.uint64(0xFFFFFFFFFFFFFFFF), dtype=np.uint64)
    if gaps:
        for d in range(n_det):
            for wd in range(n_words):
                if rng.random() < 0.2:
                    valid[d, wd] = np.uint64(0)
                elif rng.random() < 0.1:
                    valid[d, wd] = np.uint64(0x00FF00FF00FF00FF)
        if n_words >= 192:   # segment 1 (samples 4096..8191 at 4096 samples per segment) without any data
            valid[:, 64:128] = np.uint64(0)
        for d in range(n_det):
            bits = np.unpackbits(valid[d].view(np.uint8), bitorder="little")[:stride].astype(bool)
            w[2 * d:2 * d + 2, :bits.size][:, ~bits] = 0.0
    w = np.ascontiguousarray(w)
    bs = ll.ffi.new("vn_bandseries *")
    bs.n_det, bs.n_chan, bs.merged = n_det, 1, 0
    bs.n_samp, bs.stride = n_samp, stride
    bs.t0_gps = 1368975618.0
    bs.dt = dt
    bs.f_het = 200.0
    bs.ref_time_gps = 1368975618.0 + 0.5 * n_samp * dt
    bs.re = ll.ffi.cast("float *", ll.ffi.from_buffer(re))
    bs.im = ll.ffi.cast("float *", ll.ffi.from_buffer(im))
    bs.weight = ll.ffi.cast("float *", ll.ffi.from_buffer(w))
    bs.valid = ll.ffi.cast("uint64_t *", ll.ffi.from_buffer(valid)) if gaps else ll.ffi.NULL
    return bs, (re, im, w, valid)


@pytest.mark.parametrize("n_det,n_col_fd,P,pad_bins,subbin,sc_R,gaps,const_w", [
    (2, 1, 1, 2, 0, 0, False, False),   # fd = 0 column, auto R
    (2, 3, 1, 2, 0, 2, False, False),   # final-design shape: sc_R = 2, 3 fd columns
    (2, 4, 2, 4, 3, 0, False, False),   # auto R, P = 2, sub-bin shift
    (2, 3, 2, 5, 3, 2, True, False),    # odd pad + gaps (incl. one empty segment)
    (3, 3, 1, 3, 0, 5, True, False),    # 3 detectors, R = 5, gaps
    (1, 3, 1, 2, 0, 2, False, True),    # one detector, constant (a, b): rank-1 matrix -> one channel (chi2_2)
])
def test_gpu_antenna_f_spectra_matches_cpu(n_det, n_col_fd, P, pad_bins, subbin, sc_R, gaps, const_w):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    p_ar = ffi.new("vn_arena **")
    ll.check(lib.vn_arena_create(0, p_ar), "vn_arena_create")
    ar = p_ar[0]
    try:
        n_seg, T_seg, dt = 8, 512.0, 0.125
        bs, _keep = _bandseries(ll, n_det, int(n_seg * T_seg / dt), dt, 300 + 7 * n_det + pad_bins + sc_R, gaps,
                                const_w)
        spec_cpu = ffi.new("vn_spectra_spec *")
        spec_cpu.kind, spec_cpu.emit = 3, 0
        spec_cpu.T_seg, spec_cpu.n_seg = T_seg, n_seg
        spec_cpu.segments.kind, spec_cpu.segments.count = 1, n_seg
        spec_cpu.P, spec_cpu.n_col_fd, spec_cpu.n_col_fdd = P, n_col_fd, 1
        spec_cpu.pad_bins, spec_cpu.sc_R, spec_cpu.subbin_shift = pad_bins, sc_R, subbin
        spec_cpu.antenna = VN_ANT_F
        spec_gpu = ffi.new("vn_spectra_spec *", spec_cpu[0])
        spec_gpu.impl = lib.vn_impl_id(b"spectra", b"sc_a", b"cuda_sc_a")
        assert spec_gpu.impl > 0

        tile = ffi.new("vn_tile_geom *")
        tile.f[0], tile.f[1], tile.f_c = 199.0, 201.0, 200.0
        tile.band_hz = 2.0
        fd = 3.0 / (T_seg * T_seg) if n_col_fd > 1 else 0.0
        tile.fd[0], tile.fd[1], tile.fd_c = -fd, fd, 0.0
        rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(1234, 0, 0xFFFFFFFF, 2, 0))
        sp_cpu, sp_gpu = ffi.new("vn_segspectra *"), ffi.new("vn_segspectra *")
        cnt_cpu, cnt_gpu = ffi.new("vn_counters *"), ffi.new("vn_counters *")
        ll.check(lib.vn_spectra(spec_cpu, bs, tile, rng, ar, sp_cpu, cnt_cpu), "cpu sc_a f")
        ll.check(lib.vn_spectra(spec_gpu, bs, tile, rng, ar, sp_gpu, cnt_gpu), "gpu sc_a f")

        assert sp_cpu.n_seg == sp_gpu.n_seg and sp_cpu.n_col == sp_gpu.n_col
        assert sp_cpu.n_bins == sp_gpu.n_bins and sp_cpu.stride == sp_gpu.stride
        act_c = [int(sp_cpu.seg_active[s]) for s in range(sp_cpu.n_seg)]
        act_g = [int(sp_gpu.seg_active[s]) for s in range(sp_gpu.n_seg)]
        assert act_c == act_g
        if gaps and n_det >= 2:
            assert 0 in act_c                         # the empty segment is exercised
        assert list(cnt_cpu.u) == list(cnt_gpu.u)     # FFT calls / samples and sc taps
        n_floats = sp_cpu.n_seg * sp_cpu.n_col * sp_cpu.stride
        a = np.frombuffer(ffi.buffer(sp_cpu.data, n_floats * 4), dtype=np.float32).astype(np.float64)
        b = np.frombuffer(ffi.buffer(sp_gpu.data, n_floats * 4), dtype=np.float32).astype(np.float64)
        scale = max(1.0, float(np.max(np.abs(a))))
        max_err = float(np.max(np.abs(a - b)))
        print(f"ANTF_SPECTRA max_err_rel={max_err / scale:.3e} n={n_floats}")
        assert max_err < 5e-5 * scale, f"max_err={max_err:.3e}, scale={scale:.3e}"
        assert max_err > 0.0                          # really two implementations (GPU taps differ in fp32)
        assert np.mean(a[a != 0]) > (1.5 if not const_w else 1.0)   # chi2_4-like outputs (mean ~4), not a zero pass
    finally:
        lib.vn_arena_destroy(ar)


def _b3e10_f():
    p = json.loads((ROOT / "tests/data/plans/b3e10.plan.json").read_text())
    for sp in p["spectra"]:
        if sp["kind"] == "sc_a":
            sp["antenna"] = "f"
    return p


def test_gpu_antenna_f_plan_eligibility():
    ll = _gpu_ll()
    p = _b3e10_f()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 1
    pab = json.loads(json.dumps(p))
    for sp in pab["spectra"]:
        if sp["kind"] == "sc_a":
            sp["antenna"] = "ab"
    cpab = lowlevel.Plan(ll, planmod.canonical_bytes(pab))
    assert ll.lib.vn_gpu_plan_eligible(cpab.ptr) == 0      # antenna 'ab' stays CPU-only


def _scafix_rows(n):
    rows = [json.loads(ln) for ln in (ROOT / "python/vernier/data/frontier_scafix.jsonl").read_text().splitlines()
            if ln.strip()]
    rows.sort(key=lambda r: r["C_incl"])
    return [(r["id"], r["plan"]) for r in rows[:n]]


@pytest.mark.parametrize("name", ["b3e10_f"] + [i for i, _ in _scafix_rows(2)])
def test_gpu_antenna_f_whole_tile_matches_cpu(tmp_path, name):
    """Whole-tile GPU executor (mode 2) on antenna-'f' plans: same candidates as the CPU at fp32 tolerance."""
    from test_gpu_whole_tile import _assert_candidates_match, _synth_data_for_tiles
    ll = _gpu_ll()
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    ll.lib.vn_gpu_exec_set_mode(2)
    try:
        p = _b3e10_f() if name == "b3e10_f" else dict(_scafix_rows(2))[name]
        p = json.loads(json.dumps(p))
        p["prep"]["resampler"] = {"kind": "wls", "taps": 12}
        K = len(p["stages"])
        for k in range(K):   # loose fixed thresholds so that every stage keeps survivors (compare many candidates)
            sel = p["stages"][k]["select"]
            sel["kind"] = "empirical" if k == K - 1 else "fixed"
            sel["x"] = 4.0 * float(p["stages"][k]["combine"].get("N", 1)) * 1.6
            sel.pop("q", None)
            sel.pop("alpha", None)
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 1
        tid = cp.n_tiles() // 2
        data = _synth_data_for_tiles(p, cp, [tid], seed=211)
        r_cpu = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "cpu", tiles=[tid],
                            lib=str(ll.path), backend="avx2")
        r_gpu = vernier_run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "gpu", tiles=[tid],
                            lib=str(ll.path), backend="gpu")
        _assert_candidates_match(r_cpu.candidates, r_gpu.candidates, require_nonempty=True)
        st = lowlevel.gpu_exec_last_stats(ll)
        assert st["mode"] == 2
        sc = [x["survivors"] for x in r_cpu.report["conformance"]["per_stage"]]
        sg = [x["survivors"] for x in r_gpu.report["conformance"]["per_stage"]]
        for a, b in zip(sc, sg):          # ROUNDING class: threshold-edge flips only
            assert abs(a - b) <= max(3, int(math.ceil(1e-4 * a))), (sc, sg)
    finally:
        ll.lib.vn_gpu_exec_cleanup()
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
