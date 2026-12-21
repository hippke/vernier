# SPDX-License-Identifier: GPL-3.0-or-later
"""GPU support tests for data-aware plans (select.adapt_dof, spectra min_valid_frac): supported on fft_seg and sc_a,
(vn_gpu_plan_eligible = 0 for whole-tile mode; vn_gpu_should_use_spectra refuses masked providers kernel by kernel);
under GPU=1 they give the CPU result in either GPU execution mode."""
import ctypes
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_gapseg as G  # noqa: E402

from vernier import lowlevel  # noqa: E402
from vernier import plan as planmod  # noqa: E402

pytestmark = pytest.mark.gpu


def _gpu_ll():
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    return ll


def _exec(ll, cp, data):
    r = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
    c = r["conformance"]
    return [int(x) for x in c["dof_used"]], [float(x) for x in c["x_used"]], [int(x) for x in c["survivors"]], \
        [int(x) for x in c["evaluated"]]


@pytest.mark.parametrize("frac", [0.0, 0.3])
def test_data_aware_plans_gpu_eligible_and_match_cpu(frac):
    """Data-aware plans (adapt_dof + min_valid_frac) run on the GPU
    for fft_seg / sc_a; the GPU modes 0 and 2 must reproduce the CPU dof / x / survivors / evaluated exactly."""
    ll = _gpu_ll()
    elig = ctypes.CDLL(str(ll.path)).vn_gpu_plan_eligible
    elig.restype = ctypes.c_int
    elig.argtypes = [ctypes.c_void_p]
    p = G._plan(frac=frac)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert elig(int(ll.ffi.cast("uintptr_t", cp.ptr))) == 1
    _, data, _ = G._data(ll, p, G.DROP)
    prev_mode = ll.lib.vn_gpu_exec_get_mode()
    try:
        ll.lib.vn_gpu_set_active_backend(0)
        ref = _exec(ll, cp, data)
        assert 0 < ref[0][0] < 4 * G.NSEG                          # adapted on this tile
        for mode in (0, 2):                                          # kernel by kernel, whole tile
            ll.lib.vn_gpu_exec_set_mode(mode)
            ll.lib.vn_gpu_set_active_backend(3)
            got = _exec(ll, cp, data)
            ll.lib.vn_gpu_set_active_backend(0)
            assert got == ref, (mode, got, ref)
    finally:
        ll.lib.vn_gpu_set_active_backend(0)
        ll.lib.vn_gpu_exec_set_mode(prev_mode)
