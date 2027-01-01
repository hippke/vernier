# SPDX-License-Identifier: GPL-3.0-or-later
"""Cap order: caps certified on the uniform layout apply before the transfer factors (min(D, cap) x f)."""
import os
import sys

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "python"))
from vernier import planner_adapters as PA  # noqa: E402


def test_binding_cap_then_factor():
    D, f, cap = 100.0, 0.9, 80.0
    out, _ = PA.apply_uniform_cap(D * f, f, lambda Du: (min(Du, cap), None))
    assert out == pytest.approx(72.0, abs=1e-12)            # not min(90, 80) = 80


def test_non_binding_cap_and_no_factor():
    f, cap = 0.9, 80.0
    assert PA.apply_uniform_cap(70.0 * f, f, lambda Du: (min(Du, cap), None))[0] == 70.0 * f
    assert PA.apply_uniform_cap(90.0, 1.0, lambda Du: (min(Du, cap), None))[0] == 80.0
    assert PA.apply_uniform_cap(90.0, 0.9, lambda Du: (Du, {"verdict": "covered"}))[0] == 90.0
