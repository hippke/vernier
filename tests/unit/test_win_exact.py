# SPDX-License-Identifier: GPL-3.0-or-later
"""Exact rect_window half-window knob (planner_shapes.win_exact_set / knob win_exact)."""
import copy
import math
import random

import pytest

from vernier import planner_shapes as ps


def test_win_half_rule_and_default_unchanged():
    for R in [0.5, 1.0, 1.6, 2.0, 2.5, 3.0, 3.4, 4.0, 5.5, 7.9, 12.0]:
        with ps.win_exact_set(False):
            assert ps.win_half(R) == int(math.ceil(0.5 * R + 0.5))
        with ps.win_exact_set(True):
            w = ps.win_half(R)
            assert w == int(math.floor(0.5 * R + 1.0 + 1e-9))
            # one node narrower exactly for R in (2j+1, 2j+2), equal otherwise
            frac = R - 2.0 * math.floor(0.5 * R)
            with ps.win_exact_set(False):
                assert ps.win_half(R) - w == (1 if 1.0 < frac < 2.0 else 0)
    assert ps.win_half(1.6) == int(math.ceil(1.3))   # default restored


def test_exact_half_window_covers_nearest_child_1d():
    """Every point of the parent's cell has its nearest child inside the exact window around r = floor(y + 1/2)."""
    rng = random.Random(7)
    with ps.win_exact_set(True):
        for _ in range(4000):
            R = rng.choice([1.0, 1.25, 1.6, 2.0, 2.4, 3.0, 3.5, 3.9, 5.2, 7.0]) * rng.choice([1.0, 1.0 + 1e-12])
            w = ps.win_half(R)
            y = rng.uniform(-50.0, 50.0)             # parent position in child units (any child offset)
            r0 = math.floor(y + 0.5)
            for e in (-0.5, 0.5, rng.uniform(-0.5, 0.5)):
                th = y + e * R                       # point of the parent's cell (closed)
                c = math.floor(th + 0.5)             # its nearest child
                assert abs(c - r0) <= w
    # the bound is tight: some point needs the full exact window
    with ps.win_exact_set(True):
        R = 1.6
        w = ps.win_half(R)
        y = 0.5 - 1e-12
        assert abs(math.floor(y + 0.5 * R + 0.5) - math.floor(y + 0.5)) == w


def _fftgrid_rows(n=400):
    from vernier import planner_atlas as pat
    out = []
    for r in pat.load_atlas():
        p = r.get("plan")
        if not p:
            continue
        if any((st["bank"].get("enclosure") == "rect_window" and st["bank"].get("kind") == "children"
                and not any(isinstance(w, (list, tuple)) for w in st["bank"].get("win", [])))
               for st in p["stages"][1:]):
            out.append(r)
        if len(out) >= n:
            break
    return out


def test_conform_windows_knob_off_is_identity_on_conformed_rows_and_on_only_narrows():
    rows = _fftgrid_rows()
    if not rows:
        pytest.skip("no rect_window rows in the atlas")
    narrowed = 0
    for r in rows:
        p = copy.deepcopy(r["plan"])
        with ps.win_exact_set(False):
            ch0 = ps.conform_windows(copy.deepcopy(p))
        with ps.win_exact_set(True):
            q = copy.deepcopy(p)
            ch1 = ps.conform_windows(q)
        for k, st in enumerate(q["stages"]):
            if k == 0 or st["bank"].get("enclosure") != "rect_window" or not st["bank"].get("win"):
                continue
            wb = p["stages"][k]["bank"]["win"]
            if any(isinstance(w, (list, tuple)) for w in wb):
                continue
            if k in ch0:            # row not conformed with the default rule: compare against the default rule
                wb = ch0[k][1]
            for a, b in zip(st["bank"]["win"], wb):
                assert a <= b and b - a <= 1
                narrowed += a < b
    assert narrowed > 0
