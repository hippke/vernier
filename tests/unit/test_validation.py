# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests for planner input validation, self-contained planner imports, Python NaN/Inf rejection, and alignment."""
import copy
import inspect
import re
import numpy as np
import pytest

import vernier
from vernier import planner, planner_adapters, planner_shapes, plan_law, prices


def _box(**kw):
    b = copy.deepcopy(planner_shapes.REF_BOX)
    b.update(kw)
    return b


def _lay(**kw):
    d = copy.deepcopy(planner_shapes.REF_DATA_LAYOUT)
    d.update(kw)
    return d


def test_no_private_external_planner_import():
    assert not hasattr(planner_adapters, "GW_REACH")
    assert not hasattr(planner_adapters, "_import_round")
    src = inspect.getsource(planner_adapters)
    # Must remain self-contained with no hardcoded absolute filesystem paths in source
    assert re.search(r"""["']/(?:home|root|Users|mnt|opt|srv|data|work|[a-z]{3,})/[^"']+["']""", src) is None


@pytest.mark.parametrize("bad_budget", [0, -1e10, float("nan"), float("inf"), "1e10", True])
def test_planner_rejects_bad_budget(bad_budget):
    with pytest.raises(ValueError, match="budget"):
        planner.plan(_box(), _lay(), bad_budget, shapes=["azf_zoom"], sa_steps=0, time_limit_s=5)


@pytest.mark.parametrize("bad_alpha", [0.0, 1.0, -0.1, 2.0, float("nan"), True])
def test_planner_rejects_bad_alpha(bad_alpha):
    with pytest.raises(ValueError, match="alpha"):
        planner.plan(_box(), _lay(), 1e10, alpha=bad_alpha, shapes=["azf_zoom"], sa_steps=0, time_limit_s=5)


@pytest.mark.parametrize("bad_pdet", [0.0, 1.0, -0.5, 1.5, float("nan"), False])
def test_planner_rejects_bad_pdet(bad_pdet):
    with pytest.raises(ValueError, match="p_det"):
        planner.plan(_box(), _lay(), 1e10, p_det=bad_pdet, shapes=["azf_zoom"], sa_steps=0, time_limit_s=5)


def test_ladder_d90_bounded_and_rejects_zero_pdet():
    stages = [{"dof": 4, "L": 100.0, "x": 20.0, "mu": 0.1, "sigma": 0.05}]
    with pytest.raises(ValueError, match="p_det"):
        plan_law.ladder_d90(stages, p_det=0.0)
    with pytest.raises(ValueError, match="p_det"):
        plan_law.ladder_d90(stages, p_det=1.0)
    # Huge snr_rate with tiny p_det must terminate cleanly instead of looping forever
    with pytest.raises(ValueError, match="upper bracket"):
        plan_law.ladder_d90(stages, p_det=1e-6, snr_rate=1e20)


def test_planner_rejects_bad_box_and_layout():
    # Missing required key
    b_no_f = {k: v for k, v in _box().items() if k != "f"}
    with pytest.raises(ValueError, match="missing required key"):
        planner.plan(b_no_f, _lay(), 1e10, shapes=["azf_zoom"], sa_steps=0)
    # Reversed / negative / NaN frequencies
    for bad_f in ([500.0, 50.0], [-10.0, 50.0], [float("nan"), 50.0], [100.0, 100.0]):
        with pytest.raises(ValueError, match="box\\['f'\\]"):
            planner.plan(_box(f=bad_f), _lay(), 1e10, shapes=["azf_zoom"], sa_steps=0)
    # |dec| > pi/2
    with pytest.raises(ValueError, match="dec"):
        planner.plan(_box(sky={"ra": 1.0, "dec": 7.0}), _lay(), 1e10, shapes=["azf_zoom"], sa_steps=0)
    # Empty or unknown detector
    with pytest.raises(ValueError, match="detectors"):
        planner.plan(_box(), _lay(detectors=[]), 1e10, shapes=["azf_zoom"], sa_steps=0)
    with pytest.raises(ValueError, match="unknown detector"):
        planner.plan(_box(), _lay(detectors=["XX"]), 1e10, shapes=["azf_zoom"], sa_steps=0)
    # T_read <= 0 or T_read > window
    with pytest.raises(ValueError, match="T_read"):
        planner.plan(_box(), _lay(T_read=0.0), 1e10, shapes=["azf_zoom"], sa_steps=0)
    with pytest.raises(ValueError, match="exceeds window_gps"):
        planner.plan(_box(), _lay(T_read=10.0 * 3.15e7), 1e10, shapes=["azf_zoom"], sa_steps=0)
    # Unknown shape
    with pytest.raises(ValueError, match="unknown ladder shape"):
        planner.plan(_box(), _lay(), 1e10, shapes=["NOPE"], sa_steps=0)
    # Unknown built-in price table
    with pytest.raises(ValueError, match="unknown price table"):
        planner.plan(_box(), _lay(), 1e10, prices="nope", shapes=["azf_zoom"], sa_steps=0)


def test_python_data_rejects_nonfinite_bins():
    ts = np.array([1368975618.0, 1368975618.0 + 1800.0], dtype=np.float64)
    bins = np.ones((2, 16), dtype=np.complex64)
    bins[1, 3] = np.nan + 0j
    with pytest.raises(ValueError, match="non-finite"):
        vernier.Data.from_arrays(
            [{"detector": "H1", "T_sft": 1800.0, "k0": 180000, "t_start": ts, "bins": bins}]
        )
    bins[1, 3] = 1.0 + 1j * np.inf
    with pytest.raises(ValueError, match="non-finite"):
        vernier.Data.from_arrays(
            [{"detector": "H1", "T_sft": 1800.0, "k0": 180000, "t_start": ts, "bins": bins}]
        )


def test_prices_c_helpers_no_raw_aligned_alloc():
    assert "aligned_alloc(" not in prices._REF_BENCH_C_SRC
    assert "aligned_alloc(" not in prices._CALIB_C_SRC
    assert "posix_memalign" in prices._REF_BENCH_C_SRC
    assert "posix_memalign" in prices._CALIB_C_SRC
