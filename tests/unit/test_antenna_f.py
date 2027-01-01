# SPDX-License-Identifier: GPL-3.0-or-later
"""sc_a antenna 'f' (4-dof F-statistic channels with the exact window-weighted covariance)."""
import math

import numpy as np
import pytest
from scipy import stats

from test_spectra import (_make_bs_arrays, _run_c, _VnSpectraSpec, _VnTileGeom, libs,  # noqa: F401
                          VN_SPEC_SC_A, VN_EMIT_POWER, VN_SEGSEL_ALL)

VN_ANT_F = 2


def _spec(Nseg, n_seg, n_col_fd=3, R=2):
    sp = _VnSpectraSpec()
    sp.kind = VN_SPEC_SC_A
    sp.emit = VN_EMIT_POWER
    sp.T_seg = float(Nseg)
    sp.n_seg = n_seg
    sp.segments.kind = VN_SEGSEL_ALL
    sp.segments.count = n_seg
    sp.P = 1
    sp.n_col_fd = n_col_fd
    sp.n_col_fdd = 1
    sp.pad_bins = 2
    sp.sc_R = R
    return sp


def _tile(Nseg, fd_span=3.0):
    tile = _VnTileGeom()
    tile.f[:] = (199.6, 200.4)
    tile.fd[:] = (-fd_span / (Nseg * Nseg), fd_span / (Nseg * Nseg))
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = 200.0
    return tile


def _body(res):
    return res["data"][:, :, res["pad_bins"]:res["pad_bins"] + res["n_bins"]]


def _patterns(Ntot, period, gaps, rng, const=False):
    t = np.arange(Ntot, dtype=np.float64)
    mask = np.ones((2, Ntot), dtype=bool)
    if gaps:
        for d in range(2):
            for blk in range(0, Ntot, 64):
                if rng.random() < 0.25:
                    mask[d, blk:blk + 64] = False
    w = np.zeros((2, 2, Ntot), dtype=np.float32)
    for d in range(2):
        if const:
            w[d, 0] = (0.8, 0.3)[d]
            w[d, 1] = (-0.2, 0.9)[d]
        else:
            w[d, 0] = 0.7 * np.cos(2 * np.pi * t / period + d * 0.9) + 0.2 * np.cos(4 * np.pi * t / period) + 0.1
            w[d, 1] = 0.6 * np.sin(2 * np.pi * t / period + d * 0.9) - 0.3 * np.sin(4 * np.pi * t / period + d)
        w[d, :, ~mask[d]] = 0.0
    return w, mask


@pytest.mark.parametrize("R", [0, 2, 5])
def test_antenna_f_equals_per_detector_for_constant_patterns(libs, R):
    """Constant, invertible 2x2 antenna matrix and no gaps: the F-statistic of the network is the per-detector power
    sum (F_y = T F_z, E_y = T E_z T^T), so antenna 'f' must reproduce the per-detector sc_a output to fp32 rounding."""
    lib, _ = libs
    n_seg, Nseg = 12, 1024
    rng = np.random.default_rng(5)
    w, mask = _patterns(n_seg * Nseg, 3000.0, False, rng, const=True)
    z = ((rng.standard_normal((2, 1, n_seg * Nseg)) + 1j * rng.standard_normal((2, 1, n_seg * Nseg))) / math.sqrt(2))
    bs, _k = _make_bs_arrays(z.astype(np.complex64), weight=w, valid_mask=mask)
    sp = _spec(Nseg, n_seg, n_col_fd=3 if R else 1, R=R)
    ref, _, fft_ref, _ = _run_c(lib, sp, bs, _tile(Nseg, 3.0 if R else 0.0))
    sp.antenna = VN_ANT_F
    got, _, fft_f, _ = _run_c(lib, sp, bs, _tile(Nseg, 3.0 if R else 0.0))
    assert fft_f == fft_ref                          # 2 FFTs per segment (a, b channels) = 2 detectors
    a, b = _body(got), _body(ref)
    assert np.max(np.abs(a - b)) <= 2e-4 * np.mean(b), np.max(np.abs(a - b)) / np.mean(b)


@pytest.mark.parametrize("gaps", [False, True])
def test_antenna_f_null_chi2_4(libs, gaps):
    """Strongly modulated patterns (period ~ segment), independent detector gaps: every output (bin and half-bin,
    every column) is chi2_4 under Gaussian noise."""
    lib, _ = libs
    n_seg, Nseg = 32, 2048
    rng = np.random.default_rng(11 + gaps)
    w, mask = _patterns(n_seg * Nseg, 1500.0, gaps, rng)
    z = ((rng.standard_normal((2, 1, n_seg * Nseg)) + 1j * rng.standard_normal((2, 1, n_seg * Nseg))) / math.sqrt(2))
    z[0, 0, ~mask[0]] = 0.0
    z[1, 0, ~mask[1]] = 0.0
    bs, _k = _make_bs_arrays(z.astype(np.complex64), weight=w, valid_mask=mask)
    sp = _spec(Nseg, n_seg)
    sp.antenna = VN_ANT_F
    got, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    body = _body(got)
    for c in range(body.shape[1]):
        for par in (0, 1):                           # bin, half-bin outputs (adjacent outputs are correlated: thin)
            x = body[:, c, par::14].ravel()
            p = float(stats.kstest(x, stats.chi2(4).cdf).pvalue)
            assert p > 1e-3 and abs(x.mean() - 4.0) < 5.0 * math.sqrt(8.0 / x.size), (c, par, p, x.mean())


def test_antenna_f_retains_modulated_signal(libs):
    """Noise-free source with antenna patterns modulated over the segment (the sidereal case): at the source bin the
    fd = 0 column (flat window) returns the full F-statistic non-centrality 2 sum_j v^H M_j v, while the
    per-detector power keeps only the carrier."""
    lib, _ = libs
    n_seg, Nseg = 6, 4096
    Ntot = n_seg * Nseg
    rng = np.random.default_rng(2)
    w, mask = _patterns(Ntot, Nseg / 2.0, False, rng)
    v = np.array([0.6 + 0.2j, -0.3 + 0.5j])
    k_src = 7                                         # on-bin source, 7 bins above f_het
    ph = np.exp(2j * np.pi * k_src * np.arange(Ntot) / Nseg)
    z = np.zeros((2, 1, Ntot), dtype=np.complex128)
    for d in range(2):
        z[d, 0] = (w[d, 0] * v[0] + w[d, 1] * v[1]) * ph
    bs, _k = _make_bs_arrays(z.astype(np.complex64), weight=w, valid_mask=mask)
    sp = _spec(Nseg, n_seg, n_col_fd=1, R=0)
    tile = _tile(Nseg, 0.0)
    pd, _, _, _ = _run_c(lib, sp, bs, tile)
    sp.antenna = VN_ANT_F
    fm, _, _, _ = _run_c(lib, sp, bs, tile)
    for s in range(n_seg):
        sl = slice(s * Nseg, (s + 1) * Nseg)
        ideal = carrier = 0.0
        for d in range(2):
            m = w[d, 0, sl] * v[0] + w[d, 1, sl] * v[1]
            ideal += 2.0 * float(np.sum(np.abs(m) ** 2))
            carrier += 2.0 * float(abs(np.sum(m)) ** 2) / Nseg
        got_f = float(fm["data"][s, 0].max())
        kpk = int(np.argmax(fm["data"][s, 0]))      # source output (same geometry in both modes)
        got_pd = float(pd["data"][s, 0, kpk])
        assert abs(got_f / ideal - 1.0) < 1e-3, (s, got_f / ideal)
        assert carrier < 0.9 * ideal and abs(got_pd / carrier - 1.0) < 1e-3, (s, got_pd / carrier, carrier / ideal)


def test_antenna_f_plan_rules():
    import json
    from pathlib import Path
    from vernier import plan as planmod
    root = Path(__file__).resolve().parents[2]
    plan = json.loads((root / "tests" / "data" / "plans" / "b1e12.plan.json").read_text())
    co = [s for s in plan["spectra"] if s["id"] == "coarse"][0]
    co["antenna"] = "f"
    errs = planmod.check_semantics(plan)
    if co["kind"] == "sc_a":
        assert errs == []
    else:
        assert any("antenna 'f' needs an sc_a power provider" in e for e in errs)


@pytest.mark.timeout(900)
def test_antenna_f_window_factor_and_certificate():
    """b1e16 pick sj-n3-e1600-r0 (sc_a coarse stages, 6.3 h): the certified window factor of the antenna 'f' stages is in
    [0.99, 1]; the grid ratio is the psi-average of the per-orientation ratio (Monte Carlo over JKS orientations at
    one grid point); the ladder model with 'f' keeps L_k * kappa (per-detector: L_k * am factor ~0.47)."""
    import json
    from pathlib import Path
    from vernier import antenna_f as af, am_capture as am
    root = Path(__file__).resolve().parents[2]
    with open(root / "python" / "vernier" / "data" / "frontier.jsonl") as fh:
        plan = next(json.loads(ln)["plan"] for ln in fh if '"sj-n3-e1600-r0-n3_k8_fex1_st6"' in ln)
    pf = json.loads(json.dumps(plan))
    for sp in pf["spectra"]:
        if sp["kind"] == "sc_a":
            sp["antenna"] = "f"
    k_f = [k for k in range(len(pf["stages"])) if af.is_antenna_f(af._provider(pf, k))]
    assert k_f == [0, 1]
    fac, rec = af.stage_factor(pf, 0)
    assert 0.99 <= fac <= 1.0 and rec["grid_min_bin"] >= fac and rec["grid_min_half"] >= fac
    assert af.stage_factor(plan, 0) == (1.0, None)
    # psi-average identity at one grid point (x = 0.3 bin, y = 0.5): mean over isotropic amplitude pairs of the
    # per-orientation ratio numerator / denominator equals the trace form used by the factor
    from vernier.am_capture import _patterns, _eval_ab
    from vernier import gap_law as gl
    seg = gl.stage_segments(pf, 0)[3]
    N = 128
    j = np.arange(N)
    tau = seg[0] + (seg[1] - seg[0]) * (j + 0.5) / N
    sky = pf["box"]["sky"]
    pats = _patterns(["H1", "L1"], sky["ra"], sky["dec"], seg[0], seg[1])
    Mj = np.zeros((N, 2, 2))
    for X in pats:
        a, b = _eval_ab(pats[X], tau)
        Mj += np.stack([np.stack([a * a, a * b], -1), np.stack([a * b, b * b], -1)], -2)
    ph = np.exp(2j * np.pi * 0.3 * j / N) * np.exp(1j * np.pi * 0.5 * ((j - 0.5 * N) / N) ** 2)
    S = np.einsum("n,nij->ij", ph, Mj)
    E = Mj.sum(0)
    trace_form = float(np.real(np.trace(np.linalg.inv(E) @ S @ S.conj().T)))
    rng = np.random.default_rng(1)
    v = (rng.standard_normal((20000, 2)) + 1j * rng.standard_normal((20000, 2))) / math.sqrt(2)
    Sv = v @ S.T
    mc = float(np.mean(np.real(np.einsum("xi,ij,xj->x", Sv.conj(), np.linalg.inv(E), Sv))))
    assert abs(mc / trace_form - 1.0) < 0.03
    from types import SimpleNamespace
    model = SimpleNamespace(stages=[SimpleNamespace(k=k, L=1.0) for k in range(len(pf["stages"]))])
    af.apply_to_model(model, pf)
    assert [round(st.L, 12) for st in model.stages[:3]] == [round(fac, 12), round(af.stage_factor(pf, 1)[0], 12), 1.0]
    assert [r["k"] for r in model.antenna_f] == [0, 1]
    assert am.stage_retained(pf, 0) == (1.0, None)           # the AM capture term does not apply to antenna 'f'
    assert am.stage_retained(plan, 0)[0] < 0.5


def _keep_arr(mask):
    import ctypes
    arr = (ctypes.c_int32 * len(mask))(*mask)
    return arr


def test_antenna_f_keep_mask(libs):
    """keep_mask on an antenna 'f' provider has one entry per segment; an all-ones mask is bit-identical to no
    mask, a dropped segment is an empty segment (zero output) and every kept segment is unchanged."""
    lib, _ = libs
    n_seg, Nseg = 8, 1024
    rng = np.random.default_rng(5)
    w, mask = _patterns(n_seg * Nseg, 1500.0, False, rng)
    z = ((rng.standard_normal((2, 1, n_seg * Nseg)) + 1j * rng.standard_normal((2, 1, n_seg * Nseg))) / math.sqrt(2))
    bs, _k = _make_bs_arrays(z.astype(np.complex64), weight=w, valid_mask=mask)
    sp = _spec(Nseg, n_seg)
    sp.antenna = VN_ANT_F
    base, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    ones = _keep_arr([1] * n_seg)
    sp.keep_n, sp.keep_mask = n_seg, ones
    got1, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    assert np.array_equal(got1["data"], base["data"])
    km = [1, 0, 1, 1, 0, 1, 1, 0]
    arr = _keep_arr(km)
    sp.keep_n, sp.keep_mask = n_seg, arr
    got, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    for s in range(n_seg):
        if km[s]:
            assert np.array_equal(got["data"][s], base["data"][s])
        else:
            assert not np.any(got["data"][s])


def test_antenna_f_term_weight(libs):
    """term_weight on an antenna 'f' provider (one weight per segment): all-ones weights are bit-identical to
    none; weight w scales the segment's 2F by w (power-of-two weights exactly), other segments unchanged."""
    import ctypes
    lib, _ = libs
    n_seg, Nseg = 8, 1024
    rng = np.random.default_rng(6)
    w, mask = _patterns(n_seg * Nseg, 1500.0, False, rng)
    z = ((rng.standard_normal((2, 1, n_seg * Nseg)) + 1j * rng.standard_normal((2, 1, n_seg * Nseg))) / math.sqrt(2))
    bs, _k = _make_bs_arrays(z.astype(np.complex64), weight=w, valid_mask=mask)
    sp = _spec(Nseg, n_seg)
    sp.antenna = VN_ANT_F
    base, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    ones = (ctypes.c_float * n_seg)(*([1.0] * n_seg))
    sp.weight_n, sp.term_weight = n_seg, ones
    got1, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    assert np.array_equal(got1["data"], base["data"])
    wv = [1.0, 0.5, 1.0, 0.25, 1.0, 1.0, 0.5, 1.0]
    arr = (ctypes.c_float * n_seg)(*wv)
    sp.weight_n, sp.term_weight = n_seg, arr
    got, _, _, _ = _run_c(lib, sp, bs, _tile(Nseg))
    for s in range(n_seg):
        assert np.array_equal(got["data"][s], np.float32(wv[s]) * base["data"][s])
