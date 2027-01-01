# SPDX-License-Identifier: GPL-3.0-or-later
"""Multi-segment coh_span at col_fd != 0.

The column chirp of coh_span must be centred on the segment midpoint t_mid[s] (docs/UNITS.md: col_fd at t_mid[s]),
like fstat_seg and zoom: the combiners already add the column drift col_fd t_mid. Before the fix all four coh_span paths
(eager ref / fast, lazy ref / fast) applied the chirp around t = 0 (refTime), which for n_seg > 1 removed the drift
col_fd t_mid twice and moved the signal by col_fd t_mid / df bins in every segment away from refTime. The single-segment
tests elsewhere (t_mid = 0) cannot see this.

Noiseless F-statistic signal with fd = one non-zero column's fd, 4 segments: per segment, coh_span's peak must sit at the
bin of f + fd t_mid[s] and agree with fstat_seg's per-segment 2F there; the lazy provider must reproduce the eager values.
"""
import math

import numpy as np
import pytest

from test_spectra import (_make_bs_arrays, _run_c, _VnSpectraSpec, _VnTileGeom, libs,  # noqa: F401
                          VN_EMIT_POWER, VN_SEGSEL_ALL, VN_SHIFT_NONE, VN_SPEC_COH_SPAN, VN_SPEC_FSTAT_SEG)

N_SEG = 4
NSEG = 1024          # samples per segment (dt = 1 s)
P = 2
F_HET = 200.0
F_OFF = 0.0105       # source frequency - f_het at refTime (Hz)
FD_TILE = (-3e-6, 3e-6)   # 3 fd columns: -2e-6, 0, +2e-6 Hz/s
COL = 2


def _signal_bs():
    n = N_SEG * NSEG
    t0 = 0.0
    ref = t0 + 0.5 * n            # bandseries refTime (default of _make_bs_arrays)
    tau = np.arange(n, dtype=np.float64) - ref
    fd_src = FD_TILE[0] + (COL + 0.5) * (FD_TILE[1] - FD_TILE[0]) / 3.0
    x = np.exp(2j * np.pi * (F_OFF * tau + 0.5 * fd_src * tau * tau))
    ab = ((0.8, 0.3), (0.2, -0.7))   # constant antenna weights (a, b) per detector, non-degenerate A, B, C
    z = np.zeros((2, 2, n), dtype=np.complex64)
    w = np.zeros((2, 2, n), dtype=np.float32)
    for d in range(2):
        for c in range(2):
            z[d, c] = ab[d][c] * x
            w[d, c] = ab[d][c]
    bs, keep = _make_bs_arrays(z, weight=w, t0_gps=t0, dt=1.0, f_het=F_HET)
    return bs, keep, fd_src


def _spec(kind_c, impl=0, lazy=0):
    sp = _VnSpectraSpec()
    sp.kind = kind_c
    sp.emit = VN_EMIT_POWER
    sp.T_seg = float(NSEG)
    sp.n_seg = N_SEG
    sp.segments.kind = VN_SEGSEL_ALL
    sp.segments.count = N_SEG
    sp.P = P
    sp.n_col_fd = 3
    sp.n_col_fdd = 1
    sp.pad_bins = 4
    sp.subbin_shift = VN_SHIFT_NONE
    sp.lazy = lazy
    sp.impl = impl
    return sp


def _tile():
    tile = _VnTileGeom()
    tile.f[:] = (F_HET - 0.15, F_HET + 0.15)
    tile.fd[:] = FD_TILE
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = F_HET
    return tile


def _expected_slot(res, s, fd_src):
    df = 1.0 / (res["P"] * res["T_seg"])
    k = int(round((F_OFF + fd_src * float(res["t_mid"][s])) / df))
    return k, k - int(res["k0"][s]) + int(res["pad_bins"])


@pytest.mark.parametrize("impl", [0, 1], ids=["fast", "ref"])
def test_coh_span_multiseg_column_chirp_at_tmid(libs, impl):
    for lib in libs:   # AVX2 and scalar builds
        bs, _keep, fd_src = _signal_bs()
        tile = _tile()
        res_c, _, _, _ = _run_c(lib, _spec(VN_SPEC_COH_SPAN, impl=impl), bs, tile)
        res_f, _, _, _ = _run_c(lib, _spec(VN_SPEC_FSTAT_SEG), bs, tile)
        assert res_c["data"].shape[0] == N_SEG and np.allclose(res_c["col_fd"][COL], fd_src, rtol=1e-12)
        tm = res_c["t_mid"]
        assert np.max(np.abs(tm)) > 1000.0, "test needs segments far from refTime"
        np.testing.assert_allclose(tm, res_f["t_mid"], rtol=0, atol=1e-9)
        for s in range(N_SEG):
            _, slot = _expected_slot(res_c, s, fd_src)
            row_c = res_c["data"][s, COL].astype(np.float64)
            _, slot_f = _expected_slot(res_f, s, fd_src)
            row_f = res_f["data"][s, COL].astype(np.float64)
            win = slice(slot - 12, slot + 13)
            pk = slot - 12 + int(np.argmax(row_c[win]))
            assert pk == slot, f"impl {impl} seg {s} (t_mid {tm[s]:.0f}): coh_span peak at slot {pk}, expected {slot}"
            rel = abs(row_c[slot] - row_f[slot_f]) / row_f[slot_f]
            assert rel < 2e-2, f"impl {impl} seg {s}: coh_span 2F {row_c[slot]:.4g} vs fstat_seg {row_f[slot_f]:.4g}"


@pytest.mark.parametrize("impl", [0, 1], ids=["fast", "ref"])
def test_coh_span_multiseg_lazy_equals_eager(libs, impl):
    lib = libs[0]
    bs, _keep, fd_src = _signal_bs()
    tile = _tile()
    res_e, _, _, _ = _run_c(lib, _spec(VN_SPEC_COH_SPAN, impl=impl), bs, tile)
    reqs, ks = [], []
    for s in range(N_SEG):
        k, _ = _expected_slot(res_e, s, fd_src)
        for c in range(3):
            reqs.append((s, c, k - 6, k + 7))
        ks.append(k)
    res_l, _, _, _ = _run_c(lib, _spec(VN_SPEC_COH_SPAN, impl=impl, lazy=1), bs, tile, reqs=reqs)
    for s in range(N_SEG):
        for c in range(3):
            a = ks[s] - 6 - int(res_e["k0"][s]) + int(res_e["pad_bins"])
            b = ks[s] - 6 - int(res_l["k0"][s]) + int(res_l["pad_bins"])
            e = res_e["data"][s, c, a:a + 13].astype(np.float64)
            z = res_l["data"][s, c, b:b + 13].astype(np.float64)
            scale = max(float(np.max(e)), 1.0)
            assert float(np.max(np.abs(z - e))) < 1e-4 * scale, f"impl {impl} seg {s} col {c}: lazy != eager"
        z = res_l["data"][s, COL].astype(np.float64)
        b = ks[s] - int(res_l["k0"][s]) + int(res_l["pad_bins"])
        assert int(np.argmax(z[b - 6:b + 7])) == 6, f"impl {impl} seg {s}: lazy peak off the expected bin"
