# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner rules for short observation spans.

On a 1-day window the planner must price and certify a single fully coherent stage, every certificate must count
the executor's stage-0 templates (stage0_exact_count), and 1-year layouts must not take the short-span path."""
import copy

import pytest

from vernier import cert as _cert
from vernier import planner, prices
from vernier import planner_shapes as ps

GPS0 = 1200300463.0
DAY = 86400.0
YR_S = 330.0 * 365.25 * DAY


def _short_problem(span_d=1.0, f0=200.0):
    """Cas A 1-d directed benchmark box (Joshi & Prix 2025): 50 mHz, age 330 yr, k_hi 5."""
    box = {"sky": {"ra": 6.123771, "dec": 1.026457}, "ref_time_gps": GPS0 + 0.5 * span_d * DAY,
           "f": [f0, f0 + 0.05], "fd": {"rule": "age", "tau_s": YR_S},
           "fdd": {"rule": "age", "k_hi": 5.0, "tau_s": YR_S}, "rect_at_fmax": "per_tile", "pad": "R2"}
    layout = dict(copy.deepcopy(ps.REF_DATA_LAYOUT), window_gps=[GPS0, GPS0 + span_d * DAY], T_read=span_d * DAY)
    return box, layout


def test_short_span_gate():
    _, lay1 = _short_problem(1.0)
    assert planner.is_short_span(lay1)
    assert planner.is_short_span(_short_problem(10.0)[1])
    assert not planner.is_short_span(ps.REF_DATA_LAYOUT)       # 1-year plans never take the short-span path
    assert not planner.is_short_span(_short_problem(60.0)[1])


def test_coherent_candidates_certified_and_conforming():
    box, lay = _short_problem(1.0)
    table = prices.resolve_table("paper-M2")
    cands, log = planner._coherent_candidates(box, lay, 1.0, table, "core_s", 0.01, 0.9, 9 << 30)
    assert len(log) == len(planner.COHERENT_MUS)
    assert cands, log
    for c in cands:
        p, cd = c["plan"], c["cert"]
        assert len(p["stages"]) == 1
        st = p["stages"][0]
        assert float(st["T"]) == pytest.approx(DAY) and float(st["L"]) == pytest.approx(DAY)
        assert st["select"]["kind"] == "union_final"
        assert planner.stage0_conforms(p, cd)
        assert not _cert.check_against_plan(cd, p)
        assert float(cd["size"]["total"]["hi"]) <= 0.01
        assert 10.0 < c["D_cert"] < 14.0          # hand-built coherent design (mu 0.2): D_cert 12.0
        assert c["cost_cert"] <= 1.0


@pytest.mark.timeout(300)
def test_plan_short_span_picks_coherent():
    box, lay = _short_problem(1.0)
    p, c, r = planner.plan(box, lay, 1.0, objective="core_s", prices="paper-M2", max_ram_bytes=9 << 30, time_limit_s=60)
    assert "short_span" in r
    assert "sc_bcc" in r["shapes_searched"]
    assert (p.get("meta") or {}).get("family") == "coherent1"
    assert len(p["stages"]) == 1
    assert float(c["power"]["D_P"]) > 10.0      # the old default (fdmt_subcoh_zoom) certified 6.42 here
    assert planner.stage0_conforms(p, c)
