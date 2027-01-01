# SPDX-License-Identifier: GPL-3.0-or-later
"""children_reach_ok's fast path (analytic upper bound -> tile sample -> early-exit scan, memoised) gives the
same answer as the full children_reach scan, and the bound is never below the scanned reach. The limit is moved
around each plan's reach so every branch of the fast path is taken (bound decides, sample decides, scan decides)."""
import copy
import json
from pathlib import Path

import pytest

from vernier import twins_bank as tb

PLANS = Path(__file__).resolve().parents[2] / "tests" / "data" / "plans"


def _plans():
    out = []
    for f in sorted(PLANS.glob("*.plan.json")):
        p = json.loads(f.read_text())
        if any(s["bank"]["kind"] == "children" for s in p["stages"]):
            out.append((f.name, p))
            q = copy.deepcopy(p)
            q["prep"]["tile"]["df_hz"] = 0.25
            out.append((f.name + ":df0.25", q))
    return out


PLAN_LIST = _plans()


def _full(p):
    return tb.children_reach(p)


@pytest.mark.parametrize("name,p", PLAN_LIST, ids=[n for n, _ in PLAN_LIST])
def test_upper_bound_covers_reach(name, p):
    ks, bts, grid = tb._reach_setup(p)
    ub = tb._reach_upper_bounds(p, bts, ks, grid)
    for e in _full(p):
        assert ub[e["k"]] >= e["reach"], (name, e)


@pytest.mark.parametrize("name,p", PLAN_LIST, ids=[n for n, _ in PLAN_LIST])
def test_fast_ok_equals_full_scan_at_every_limit(name, p, monkeypatch):
    full = _full(p)
    ks, bts, grid = tb._reach_setup(p)
    ub = tb._reach_upper_bounds(p, bts, ks, grid)
    r = max(e["reach"] for e in full)
    u = max(ub.values())
    lims = [tb.CBOX_LIM / 2, 0.5 * r, r, r * (1 + 1e-15) + 1e-9, 0.5 * (r + u), u * 1.01]
    for lim in lims:
        monkeypatch.setattr(tb, "CBOX_LIM", 2.0 * lim)
        tb._REACH_OK_CACHE.clear()
        want = all(e["reach"] < lim for e in full)
        assert tb.children_reach_ok(p) == want, (name, lim, r, u)
        assert all(e["ok"] for e in tb.children_reach(p)) == want
        assert tb.children_reach_ok(p) == want       # memoised answer


def test_cache_keys_on_plan_content():
    p = json.loads((PLANS / "b1e20.plan.json").read_text())
    tb._REACH_OK_CACHE.clear()
    assert not tb.children_reach_ok(p)
    q = copy.deepcopy(p)
    q["prep"]["tile"]["df_hz"] = 0.25
    assert tb.children_reach_ok(q)
    assert not tb.children_reach_ok(p)


def test_verify_env_runs_the_full_scan(monkeypatch):
    p = json.loads((PLANS / "b1e20.plan.json").read_text())
    monkeypatch.setenv("VERNIER_REACH_VERIFY", "1")
    tb._REACH_OK_CACHE.clear()
    assert not tb.children_reach_ok(p)
