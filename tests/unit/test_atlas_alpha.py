# SPDX-License-Identifier: GPL-3.0-or-later
"""Atlas-shape plans are built for the requested false-alarm level: AtlasShapeAdapter.evaluate passes alpha to the plan
construction (caps and final threshold sized for it), so a plan requested at alpha != 0.01 certifies at that alpha; the
default alpha = 0.01 plan is unchanged."""
import pytest

from vernier import cert, plan as planmod, planner, planner_shapes as ps


def _plan(**kw):
    return planner.plan(ps.REF_BOX, ps.REF_DATA_LAYOUT, 1e12, prices="paper-M2", objective="b_incl", **kw)


@pytest.mark.timeout(300)
def test_atlas_plan_certifies_at_the_requested_alpha():
    p0, c0, _ = _plan()
    p1, c1, _ = _plan(alpha=0.01)
    assert planmod.sha256(p0) == planmod.sha256(p1)           # alpha = 0.01 explicitly == default: plan unchanged
    a = 4.4e-4                                                 # per-band split of 1 % (fails closed before the fix)
    pa, ca, ra = _plan(alpha=a)
    assert pa["meta"].get("atlas_id") == p0["meta"].get("atlas_id")   # same atlas row, re-conformed for alpha
    assert ca["alpha"] == pytest.approx(a)
    assert cert.check_against_plan(ca, pa) == []
    assert planmod.sha256(pa) != planmod.sha256(p0)            # caps / final threshold sized for the smaller alpha
