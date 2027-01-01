# SPDX-License-Identifier: GPL-3.0-or-later
"""Mandatory C-library check of the executed SS-chain law's kernel table (tools/ss_exec_law.py):
noise-free chirped tones through sc_a (Js = 1, R = 2, column at fd 0, P = 1) on the C library; every bin row's
normalised power >= the family rect table segtab.cellmin(x, y)^2 and every half-bin row's >= exec_ib_table(2)^2
(the table the law uses in place of the family's interbinning table), and the half-bin capture matches the
continuum model (|int W_h e^{i pi (2xu + yu^2)}| / ||W_h||) to 1e-3."""
import math
import os
import sys

import numpy as np
import pytest

from test_spectra import _make_bs_arrays, _run_c, _VnSpectraSpec, _VnTileGeom, libs  # noqa: F401
from test_spectra import VN_SPEC_SC_A, VN_EMIT_POWER, VN_SEGSEL_ALL

R8 = os.environ.get("VERNIER_R8_SCRIPTS", "")
pytestmark = pytest.mark.skipif(not R8 or not os.path.isdir(R8), reason="R8 family scripts (segtab) not available: set VERNIER_R8_SCRIPTS")
Nseg = 4096


def _row(lib, x, y):
    t = np.arange(Nseg) - 0.5 * (Nseg - 1)
    z = np.exp(2j * np.pi * ((700 + x) / Nseg * t + 0.5 * y / Nseg ** 2 * t * t)).astype(np.complex64)
    bs, _k = _make_bs_arrays(z[None, None, :], f_het=200.0)
    sp = _VnSpectraSpec()
    sp.kind, sp.emit, sp.T_seg, sp.n_seg = VN_SPEC_SC_A, VN_EMIT_POWER, float(Nseg), 1
    sp.segments.kind, sp.segments.count = VN_SEGSEL_ALL, 1
    sp.P, sp.n_col_fd, sp.n_col_fdd, sp.pad_bins, sp.sc_R = 1, 1, 1, 4, 2
    tile = _VnTileGeom()
    tile.f[:] = (200.0 + 600 / Nseg, 200.0 + 800 / Nseg)
    tile.fd[:] = (-1e-9, 1e-9)
    tile.fdd[:] = (0.0, 0.0)
    tile.f_c = 200.0 + 700 / Nseg
    res, _, _, _ = _run_c(lib, sp, bs, tile)
    return res["data"][0, 0].astype(float) / (2.0 * Nseg)


@pytest.mark.slow
def test_sc_a_capture_dominates_law_tables(libs):
    lib, _ = libs
    sys.path.insert(0, R8)
    sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "tools"))
    import segtab
    import ss_exec_law as X
    r0 = _row(lib, 0.0, 0.0)
    j0 = int(np.argmax(r0))
    assert abs(r0[j0] - 1.0) < 1e-3
    cm, ib = segtab.cellmin(), X.exec_ib_table(2)
    u, w = np.polynomial.legendre.leggauss(256)
    u, w = u / 2, w / 2
    W = sum((2 / (math.pi * (2 * m + 1))) * 2 * np.sin(math.pi * (2 * m + 1) * (u + 0.5)) for m in range(3))
    W = W / math.sqrt((w * W * W).sum())
    for y in (0.0, 0.8):
        jy = int(math.ceil(y / segtab.HY - 1e-12))
        cb, ch = cm[:, max(jy - 1, 0)], ib[:, max(jy - 1, 0)]
        for x in np.linspace(-0.45, 0.45, 19):
            r = _row(lib, x, y)
            assert r[j0] >= cb[min(int(abs(x) / segtab.HX), cb.size - 1)] ** 2 - 1e-6
            for jh, xo in ((j0 + 1, x - 0.5), (j0 - 1, x + 0.5)):
                assert r[jh] >= ch[min(int(abs(xo) / segtab.HX), ch.size - 1)] ** 2 - 1e-6
                cont = abs((w * W * np.exp(1j * math.pi * (2 * xo * u + y * u * u))).sum()) ** 2
                assert abs(r[jh] - cont) < 1e-3
