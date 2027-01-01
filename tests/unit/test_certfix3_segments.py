# SPDX-License-Identifier: GPL-3.0-or-later
"""The certificate model's stage / provider segments are the executor's.

1. Stage window: the combiners take provider segments s_start .. s_start + N G - 1 with s_start = (n_seg - N G) // 2;
   gap_law.stage_segments used to pick the window closest to the reference time, which with n_seg - N G odd tied and
   floating-point rounding at GPS ~1.4e9 chose the later window.
2. Provider 'central' selection: symmetric segments tie exactly and the lower index wins (spectra.c resolve_segments
   and gap_law.central_segments share the snapped rule), whatever the sample-level asymmetry of the band series."""
import copy
import json

import pytest

from vernier import gap_law as gl
from vernier import gapseg as gs
from vernier import planner_atlas as pat


def _row(rid, scafix=False):
    rows = pat._scafix_rows() if scafix else pat.load_atlas(antenna_f=False)
    return next(r for r in rows if r["id"] == rid)


def test_stage_window_is_the_executor_central_rule():
    r = _row("n3-cert-000-f", scafix=True)     # 337 provider segments, stage N 256: n_seg - N odd
    p = r["plan"]
    sp = {s["id"]: s for s in p["spectra"]}[p["stages"][0]["spectra"]]
    prov = gl._provider_segments(p, sp)
    N = int(p["stages"][0]["N"])
    assert (len(prov) - N) % 2 == 1
    s0 = (len(prov) - N) // 2
    segs = gl.stage_segments(p, 0)
    assert len(segs) == N
    assert segs[0][0] == prov[s0][0] and segs[-1][1] == prov[s0 + N - 1][1]
    assert gs.stage_segments(p, 0) == segs


@pytest.mark.parametrize("shift", [-0.3, 0.0, 0.3, 7.0, -7.0])
def test_central_ties_pick_the_lower_index(shift):
    T = 1000.0
    ref = 5000.0
    t_part0 = ref - 3.0 * T + shift          # 6 segments symmetric about ref (up to `shift` seconds)
    assert gl.central_segments(t_part0, T, ref, 6, 3) == [1, 2, 3]
    assert gl.central_segments(t_part0, T, ref, 6, 5) == [0, 1, 2, 3, 4]
    assert gl.central_segments(t_part0, T, ref, 6, 4) == [1, 2, 3, 4]


def test_central_without_tie_is_the_nearest_rule():
    T = 1000.0
    ref = 5000.0
    for off in (-400.0, -120.0, 37.0, 260.0):
        t_part0 = ref - 3.0 * T + off
        d = sorted(range(7), key=lambda g: (abs(t_part0 + (g + 0.5) * T - ref), g))
        for n in (1, 2, 3, 4, 5):
            assert gl.central_segments(t_part0, T, ref, 7, n) == sorted(d[:n])


def test_all_with_a_strict_subset_is_centred_like_the_executor():
    r = _row("n3-cert-000-f", scafix=True)
    p = copy.deepcopy(r["plan"])
    sp = {s["id"]: s for s in p["spectra"]}[p["stages"][0]["spectra"]]
    n_all = len(gl._provider_segments(p, sp))
    sp["segments"] = {"select": "all", "count": n_all - 2}
    a = gl._provider_segments(p, sp)
    sp["segments"] = {"select": "central", "count": n_all - 2}
    assert a == gl._provider_segments(p, sp)
