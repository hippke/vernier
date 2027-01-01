# SPDX-License-Identifier: GPL-3.0-or-later
"""GPU COH_SEGCOMB must drop rank-1 (degenerate) blocks like the CPU.

A block left with one active single-detector segment has a rank-1 norm matrix (D = AB - C^2 = 0; the CPU's fp64 sum shows
D/AB ~ 1e-14 and assemble_2f drops the block). The GPU accumulates (A, B, C) in fp32; before the fix the rounded D (~1e-7 AB)
passed an fp64 re-test against 1e-12 and the block added a spurious positive 2F to every template (a gapped
braking-wedge design: +0.6 % mean stage statistic, noise only). This test builds complex segment spectra with such blocks
and compares vn_combine_list on the GPU with the CPU (avx2) on identical host spectra, over the kernel families
(G = 2, 3, 4, >= 5, large G, N = 1; uniform and non-uniform segment grids; fdd = 0 and fdd != 0).
"""
import numpy as np
import pytest

from vernier import bench_probes as bp, lowlevel

pytestmark = pytest.mark.gpu


def _gpu_ll():
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("GPU=1 build / CUDA device required")
    return ll


CASES = [(16, 2, True), (16, 3, True), (16, 4, True), (16, 6, True), (16, 6, False), (12, 12, True), (4, 40, True),
         (2, 64, False), (1, 64, True)]


@pytest.mark.parametrize("N,G,uniform", CASES)
@pytest.mark.parametrize("with_fdd", [False, True])
def test_gpu_cohseg_rank1_block_matches_cpu(N, G, uniform, with_fdd):
    ll = _gpu_ll()
    ffi, lib = ll.ffi, ll.lib
    n_seg, T_seg, P, n_bins, pad = N * G, 1800.0, 2, 512, 8
    rng = np.random.default_rng(1000 * N + G)
    tm = (np.arange(n_seg) - 0.5 * (n_seg - 1)) * T_seg
    if not uniform:
        tm = tm + np.where(np.arange(n_seg) % 5 == 2, 0.37 * T_seg, 0.0)
    S = bp.SynthSpectra(ll, "complex", n_seg, 1, n_bins, pad, P, T_seg, seed=N * 31 + G, t_mid=tm)
    abc = S.keep[6]
    act = S.keep[5]
    # per-segment norms: two-detector segments (full rank) ...
    a1, b1, a2, b2 = rng.uniform(-1, 1, (4, n_seg))
    abc[:, 0] = a1 * a1 + a2 * a2 + 0.1
    abc[:, 1] = b1 * b1 + b2 * b2 + 0.1
    abc[:, 2] = a1 * b1 + a2 * b2
    # ... and rank-1 single-detector segments: everywhere for every 7th segment, and as the ONLY active segment of
    # some blocks (blocks 1, 3 of N >= 4; block 0 of N = 1 keeps two segments, one of them rank-1)
    r1 = np.arange(n_seg) % 7 == 3
    abc[r1, 0] = a1[r1] ** 2
    abc[r1, 1] = b1[r1] ** 2
    abc[r1, 2] = a1[r1] * b1[r1]
    for g in ([1, 3] if N >= 4 else ([1] if N >= 2 else [])):
        s0 = g * G
        act[s0:s0 + G] = 0
        act[s0 + 1] = 1
        abc[s0 + 1] = [a1[s0 + 1] ** 2, b1[s0 + 1] ** 2, a1[s0 + 1] * b1[s0 + 1]]
    if N == 1:
        act[5:] = 0
    n_t = 1024
    df = S.df
    f = (pad + 40 + rng.uniform(0, n_bins - 80, n_t)) * df
    fd = rng.uniform(-0.2, 0.2, n_t) * df / (n_seg * T_seg)
    fdd = rng.uniform(-0.2, 0.2, n_t) * df / (n_seg * T_seg) ** 2 if with_fdd else np.zeros(n_t)
    tpl, keep = bp._templates(ll, f, fd, fdd)
    out = {}
    for be, code in (("cpu", 2), ("gpu", 3)):
        cs = ffi.new("vn_combine_spec *")
        cs.kind = bp.VN["COMB"]["COH_SEGCOMB"]
        cs.variant = bp.VN["VAR"]["rec"]
        cs.N, cs.G, cs.backend = N, G, code
        stat = np.zeros(n_t, dtype=np.float32)
        ll.check(lib.vn_combine_list(cs, S.sp, tpl, bp._ptr(ll, stat, "float"), ffi.new("vn_counters *")), be)
        out[be] = stat.astype(np.float64)
    a, b = out["cpu"], out["gpu"]
    assert np.all(np.isfinite(b))
    # fp32 accumulation over G segments: ROUNDING class, no bias
    tol = 2e-5 * max(1.0, G / 8.0)
    rel = (b - a) / (np.abs(a) + 4.0 * N)
    assert np.max(np.abs(rel)) < tol, (N, G, np.max(np.abs(rel)))
    assert abs(np.mean(b - a)) < 1e-5 * max(1.0, np.mean(a)), (N, G, np.mean(b - a))
