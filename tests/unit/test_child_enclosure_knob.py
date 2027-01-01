# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner knob child_enclosure=exact_cell reaches the prebuilt-atlas fast path."""
import pytest

from vernier import planner_adapters as pa
from vernier import planner_atlas as pat
from vernier import planner_shapes as ps


def _sc_bcc_row():
    for r in pat.load_atlas():
        if r.get("shape") == "sc_bcc" and r.get("plan") and any(
                st["bank"].get("enclosure") == "minkowski_ellipsoid" for st in r["plan"]["stages"][1:]):
            return r
    return None


def test_child_enclosure_knob_on_atlas_fast_path():
    r = _sc_bcc_row()
    if r is None:
        pytest.skip("no sc_bcc atlas row with minkowski children")
    ad = pa.get_adapter("sc_bcc")
    box = ps.REF_BOX
    lay = ps.REF_DATA_LAYOUT
    with ps.child_enclosure_set("minkowski_ellipsoid"):
        p0 = ad._plan_from_row(r, box, lay, "paper-M2", "core_s", 1e9, read_only=True)[0]
    with ps.child_enclosure_set("exact_cell"):
        p1 = ad._plan_from_row(r, box, lay, "paper-M2", "core_s", 1e9, read_only=True)[0]
    enc0 = [st["bank"].get("enclosure") for st in p0["stages"][1:]]
    enc1 = [st["bank"].get("enclosure") for st in p1["stages"][1:]]
    assert "minkowski_ellipsoid" in enc0
    assert "exact_cell" in enc1 and "minkowski_ellipsoid" not in enc1
    # the cached atlas row plan is not mutated
    assert any(st["bank"].get("enclosure") == "minkowski_ellipsoid" for st in r["plan"]["stages"][1:])
    with pytest.raises(ValueError):
        with ps.child_enclosure_set("bogus"):
            pass
