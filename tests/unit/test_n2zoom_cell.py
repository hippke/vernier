# SPDX-License-Identifier: GPL-3.0-or-later
"""The N2 zoom-final cell vs the N2 certifier's zoom cell.

- n2_cell_chain (table-free port of the certifier's per-stage residual boxes) reproduces the certifier's refinement
  ratios (r_f, r_fd, r_fdd) per stage (values from the N2 family certifier's design evaluation).
- The atlas N2 rows run the final COH_DIRECT zoom stage on the plan.c coherent default cell (P = 2, per-dimension
  half-cell mismatch pi^2 / 48 = 0.206; worst retained 0.67), coarser than the certifier's (a2 = 0.9265 for
  n2-cert-020).  Noise-free executor runs: 0.666-0.672 at the deep hole.
- n2_to_plan(..., zoom_cell="certifier") emits the certifier's zoom cell (worst retained >= a2) with a window that
  covers the parent's whole executed cell.
"""
import json
import math
from pathlib import Path

import pytest

from vernier import plan as planmod, planner_shapes as S
from vernier import twins_bank as tb

# certifier refinement ratios per follow-up stage (n2_design.build_and_eval stage records, certify=False)
CERT_R = {
    "n2-cert-020": [("ss_child", (3, 3, 1)), ("subcoh", (20, 11, 1)), ("subcoh", (10, 12, 7)), ("zoom", (3, 4, 18))],
    "n2-cert-036": [("ss_child", (5, 3, 1)), ("subcoh", (7, 6, 7)), ("subcoh", (10, 8, 8)), ("subcoh", (10, 8, 17)),
                    ("zoom", (4, 2, 5))],
    "n2-cert-058": [("ss_child", (4, 1, 1)), ("subcoh", (7, 15, 1)), ("subcoh", (10, 8, 5)), ("subcoh", (3, 2, 5)),
                    ("zoom", (5, 7, 35))],
    "n2-cert-000": [("ss_child", (3, 3, 1)), ("subcoh", (20, 9, 1)), ("subcoh", (3, 2, 1)), ("zoom", (7, 12, 8))],
}
A2_CERT_020 = 0.9264623167440822   # n2_design zoom_stage_spec a2 of n2-cert-020


@pytest.fixture(scope="module")
def rows():
    path = Path(planmod.__file__).resolve().parent / "data" / "frontier.jsonl"
    out = {}
    for line in open(path):
        r = json.loads(line)
        if r["id"] in CERT_R:
            out[r["id"]] = r
    return out


@pytest.mark.parametrize("rid", sorted(CERT_R))
def test_cell_chain_matches_certifier(rows, rid):
    ch = S.n2_cell_chain(rows[rid]["params"])[1:]
    assert [(c["kind"], (c["r_f"], c["r_fd"], c["r_fdd"])) for c in ch] == CERT_R[rid]
    z = ch[-1]
    T = z["T"]
    assert z["dfd_e"] <= 0.175 / T ** 2 * (1 + 1e-12) and z["dfdd_e"] <= 0.175 / T ** 3 * (1 + 1e-12)
    assert 4.0 <= 1.0 / (z["d_f"] * T) < 8.0 + 1e-9          # N_fft >= P_z M_dec, power of 2


def test_atlas_zoom_final_is_plan_c_default_cell(rows):
    """Documents the finding: the stored n2-cert-020 plan's final stage has no explicit step, so plan.c derives f 1/(2 T),
    fd / fdd at per-dimension mismatch pi^2 / 48 (P = 2); its worst retained fraction is far below the certified a2."""
    p = rows["n2-cert-020"]["plan"]
    k = len(p["stages"]) - 1
    st = p["stages"][k]
    sp = {s["id"]: s for s in p["spectra"]}[st["spectra"]]
    assert sp["kind"] == "zoom" and sp["P"] == 2 and "step" not in st["bank"]
    g = tb.plan_bank_geom(p, k)
    T = st["T"]
    a = (g["step"][0] * T, g["step"][1] * T * T, g["step"][2] * T ** 3)
    assert a[0] == pytest.approx(0.5)
    m = math.pi ** 2 / 48.0
    assert math.pi ** 2 / 180.0 * (0.5 * a[1]) ** 2 == pytest.approx(m, rel=1e-9)
    assert math.pi ** 2 / 4032.0 * (0.5 * a[2]) ** 2 == pytest.approx(m, rel=1e-9)
    w = S.coherent_cell_worst_retained(*a)
    assert w == pytest.approx(0.670, abs=0.006)
    assert w < A2_CERT_020


def test_certifier_zoom_cell_plan(rows):
    spec = rows["n2-cert-020"]["params"]
    zc = S.n2_zoom_cell(spec)
    p = S.n2_to_plan(spec, zoom_cell="certifier", validate=False, rank_only=True)
    k = len(p["stages"]) - 1
    st, prev = p["stages"][k], p["stages"][k - 1]
    spec_ids = {s["id"]: s for s in p["spectra"]}
    sp = spec_ids[st["spectra"]]
    T = st["T"]
    assert sp["kind"] == "zoom" and st["combine"]["variant"] == "zoom"
    assert 1.0 / (sp["P"] * T) <= zc["d_f"] * (1 + 1e-12) and sp["P"] == 8      # P_eff 4.16 -> bins of 1/(8 T)
    step = st["bank"]["step"]
    assert step[0] == pytest.approx(1.0 / (sp["P"] * T))
    assert step[1] == pytest.approx(zc["step_fd"]) and step[2] == pytest.approx(zc["step_fdd"])
    # the executed cell (plan.c I7a: explicit step) is the emitted one
    g = tb.plan_bank_geom(p, k)
    assert list(g["step"]) == pytest.approx(step)
    # worst retained of the emitted cell >= the certified a2
    assert S.coherent_cell_worst_retained(step[0] * T, step[1] * T * T, step[2] * T ** 3) >= A2_CERT_020
    # the rect_window covers the parent's whole executed cell (+ one child step for the rounding of y)
    pst = S._stage_steps_vec(prev, spec_ids, S._normalize_box(p["box"]))
    spans = [pst[0], pst[1] if pst[1] > 0 else S.box_fd_span(p["box"]), pst[2] if pst[2] > 0 else S.box_fdd_span(p["box"])]
    for d in range(3):
        assert st["bank"]["win"][d] >= 0.5 * spans[d] / step[d] + 1.0 - 1e-9
    assert st["bank"]["m_max"] >= (2 * st["bank"]["win"][0] + 1) * (2 * st["bank"]["win"][1] + 1) * (2 * st["bank"]["win"][2] + 1)
    assert p["meta"].get("zoom_cell") == "certifier"


def test_legacy_default_unchanged(rows):
    """zoom_cell=None keeps the legacy final stage (no explicit step, P = 2, capped window)."""
    spec = rows["n2-cert-020"]["params"]
    p = S.n2_to_plan(spec, validate=False, rank_only=True)
    st = p["stages"][-1]
    sp = {s["id"]: s for s in p["spectra"]}[st["spectra"]]
    assert sp["P"] == 2 and "step" not in st["bank"] and st["bank"]["win"] == [2, 4, 2]
    assert "zoom_cell" not in p["meta"]
