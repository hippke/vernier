# SPDX-License-Identifier: GPL-3.0-or-later
"""Opt-in data-window choice (python/vernier/window_select.py)."""
import copy
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))

from vernier import gap_law as gl  # noqa: E402
from vernier import window_select as ws  # noqa: E402

T_SFT = 1800.0
W0, W1 = 1_000_000_000.0, 1_000_000_000.0 + 40 * 86400.0


def _plan(T_read=5 * 86400.0, ref=None):
    ref = 0.5 * (W0 + W1) if ref is None else ref
    return {"data": {"detectors": ["H1", "L1"], "window_gps": [W0, W1], "T_read": T_read, "T_sft": T_SFT},
            "box": {"ref_time_gps": ref}, "spectra": [{"id": "s", "kind": "fft_seg", "T_seg": 86400.0}],
            "stages": [{"T": 86400.0, "L": T_read, "N": 5, "spectra": "s"}], "meta": {}}


def _layout(gaps):
    """SFTs tiling [W0, W1) except in the given (lo, hi) day intervals (per detector or both)."""
    ts = np.arange(W0, W1 - T_SFT + 1e-6, T_SFT)
    out = {}
    for X in ("H1", "L1"):
        t = ts.copy()
        for lo, hi in gaps.get(X, []) + gaps.get("both", []):
            t = t[~((t >= W0 + lo * 86400) & (t < W0 + hi * 86400))]
        out[X] = t
    return {"detectors": ["H1", "L1"], "T_sft": T_SFT, "t_start": out}


def test_full_coverage_keeps_centred_window():
    p = _plan()
    q, info = ws.apply_window(p, _layout({}))
    assert info["moved_s"] == 0.0 and info["gain_first_order"] == 1.0
    assert q["box"]["ref_time_gps"] == p["box"]["ref_time_gps"]


def test_gap_at_centre_moves_window_and_gains_sqrt_coverage():
    p = _plan()
    lay = _layout({"both": [(18.0, 21.0)]})        # 3-day hole in both detectors around the centre (day 20)
    info = ws.best_window(p, lay)
    W = ws.coverage_fn(lay)
    T = p["data"]["T_read"]
    ref = p["box"]["ref_time_gps"]
    assert math.isclose(info["W_centred"], float(W(ref - T / 2, ref + T / 2)))
    assert math.isclose(info["W_best"], 2 * T, rel_tol=1e-9)      # a fully covered 5-day stretch exists
    assert math.isclose(info["gain_first_order"], math.sqrt(2 * T / info["W_centred"]))
    lo, hi = info["t0"], info["t0"] + T
    assert hi <= W0 + 18 * 86400 + 1 or lo >= W0 + 21 * 86400 - 1
    q, _ = ws.apply_window(p, lay)
    pad = max(0.0, min(T_SFT, info["t0"] - W0, W1 - info["t0"] - T))                 # one SFT, equal, clipped
    assert q["data"]["window_gps"] == [info["t_mid"] - T / 2 - pad, info["t_mid"] + T / 2 + pad]
    assert q["meta"]["window_select"]["window_gps_default"] == [W0, W1]
    # the plan's read stretch (gap_law executor geometry) is the chosen stretch and fully covered
    segs = gl._provider_segments(q, {"T_seg": T, "segments": {"select": "all", "count": 1}})
    assert math.isclose(segs[0][0], info["t0"], abs_tol=1e-6) and math.isclose(segs[0][1], info["t0"] + T, abs_tol=1e-6)
    assert math.isclose(float(W(segs[0][0], segs[0][1])), 2 * T, rel_tol=1e-9)


def test_weights_prefer_quiet_detector_time():
    p = _plan(T_read=2 * 86400.0)
    lay = _layout({})
    w = {X: np.ones(len(lay["t_start"][X])) for X in ("H1", "L1")}
    t = lay["t_start"]["H1"]
    w["H1"][(t >= W0 + 3 * 86400) & (t < W0 + 5 * 86400)] = 4.0    # H1 4x quieter on days 3-5
    info = ws.best_window(p, lay, weights=w)
    assert abs(info["t0"] - (W0 + 3 * 86400)) <= 1800.0
    assert info["gain_first_order"] > 1.5


def test_untouched_plan_is_bit_identical():
    p = _plan()
    p0 = copy.deepcopy(p)
    ws.best_window(p, _layout({"both": [(18.0, 21.0)]}))
    assert p == p0


def test_ranked_windows_distinct_and_best_first():
    p = _plan()
    lay = _layout({"both": [(18.0, 21.0)]})
    r = ws.ranked_windows(p, lay, n=4)
    assert r and r[0]["t0"] == ws.best_window(p, lay)["t0"]
    assert all(a["W_best"] >= b["W_best"] for a, b in zip(r, r[1:]))
    t0s = [x["t0"] for x in r]
    assert all(abs(a - b) >= r[0]["T_bs"] - 1.0 for i, a in enumerate(t0s) for b in t0s[i + 1:])
    assert all(x["W_best"] > x["W_centred"] for x in r)
    assert ws.ranked_windows(p, _layout({})) == []


# ------------------------------------------------------------------ planner default (planner.window_select)
from vernier import cert as _cert  # noqa: E402
from vernier import plan as _planmod  # noqa: E402
from vernier import planner  # noqa: E402
from vernier import planner_shapes as S  # noqa: E402


def test_window_select_mode_and_split():
    assert planner.window_select_mode(None) == "auto"
    assert planner.window_select_mode({"window_select": "off"}) == "off"
    assert planner.window_select_mode({"window_select": False}) == "off"
    assert planner.window_select_mode({"window_select": True}) == "on"
    try:
        planner.window_select_mode({"window_select": "best"})
        raise AssertionError("bad value accepted")
    except ValueError:
        pass
    dl = copy.deepcopy(S.REF_DATA_LAYOUT)
    base, lay, kind = planner.split_window_layout(dl)
    assert base is dl and lay is None and kind is None             # no layout: the planner sees the same object
    dl["window_layout"] = {"T_sft": T_SFT, "t_start": {"H1": [W0], "L1": [W0]}}
    base, lay, kind = planner.split_window_layout(dl)
    assert "window_layout" not in base and kind == "window_only" and lay["detectors"] == list(dl["detectors"])
    assert base == S.REF_DATA_LAYOUT


def _harness_like_layout(dl, hole_d=(150.0, 200.0), whole=False):
    """SFTs over the whole data window with a hole around the window centre in H1 (both detectors with whole):
    forces a move of short reads."""
    w0, w1 = (float(x) for x in dl["window_gps"])
    ts = np.arange(w0, w1 - T_SFT + 1e-6, T_SFT)
    th = ts[~((ts >= w0 + hole_d[0] * 86400) & (ts < w0 + hole_d[1] * 86400))]
    return {"T_sft": T_SFT, "t_start": {X: (th if (X == "H1" or whole) else ts).tolist() for X in dl["detectors"]}}


def test_planner_default_moves_short_span_winner_and_off_restores():
    b = 30.0                                          # core_s: winner T_read ~1.3 d (inside the 1-60 d default range)
    dl = copy.deepcopy(S.REF_DATA_LAYOUT)
    dl["window_layout"] = _harness_like_layout(dl)
    p0, c0, r0 = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, b, objective="core_s", time_limit_s=30)
    p1, c1, r1 = planner.plan(S.REF_BOX, dl, b, objective="core_s", time_limit_s=30)
    p2, c2, r2 = planner.plan(S.REF_BOX, dl, b, objective="core_s", time_limit_s=30, knobs={"window_select": "off"})
    assert "window_select" not in r0                              # no SFT layout: report and plan as before
    assert _planmod.sha256(p2) == _planmod.sha256(p0)             # knob off = the centred plan
    ws_log = r1["window_select"]
    assert ws_log["layout"] == "window_only" and ws_log["applied"], ws_log
    assert planner.WINDOW_SELECT_MIN_T_READ_S <= float(p1["data"]["T_read"]) <= planner.WINDOW_SELECT_MAX_T_READ_S
    assert p1["box"]["ref_time_gps"] != p0["box"]["ref_time_gps"]
    assert ws_log["gain_first_order"] > 1.0
    assert float(c1["power"]["D_P"]) >= float(c0["power"]["D_P"]) - 1e-9
    assert _cert.check_against_plan(c1, p1) == []
    assert p1["meta"]["window_select"]["window_gps_default"] == [float(x) for x in S.REF_DATA_LAYOUT["window_gps"]]
    w0, w1 = p1["data"]["window_gps"]
    assert math.isclose(0.5 * (w0 + w1), p1["box"]["ref_time_gps"], abs_tol=1.0)
    T_bs = ws.read_span(p0)
    d0, d1 = (float(x) for x in S.REF_DATA_LAYOUT["window_gps"])
    pad = min(T_SFT, (p1["box"]["ref_time_gps"] - T_bs / 2) - d0, d1 - (p1["box"]["ref_time_gps"] + T_bs / 2))
    assert math.isclose(w1 - w0, T_bs + 2 * max(0.0, pad), abs_tol=1.0)            # read span + one SFT each side (clipped)


def test_window_select_empty_centred_window_is_json_safe():
    dl = copy.deepcopy(S.REF_DATA_LAYOUT)
    dl["window_layout"] = _harness_like_layout(dl, whole=True)     # no data at all in the centred stretch
    p, c, r = planner.plan(S.REF_BOX, dl, 10 ** -3.0 * 3600.0, objective="core_s", time_limit_s=30,
                           knobs={"window_select": "on"})
    assert r["window_select"]["applied"], r["window_select"]
    assert p["meta"]["window_select"]["gain_first_order"] is None
    assert _cert.check_against_plan(c, p) == []


def test_default_skips_sub_day_reads_and_on_forces_them():
    b = 10 ** -3.0 * 3600.0                           # winner T_read ~0.26 d: below the 1 d lower edge
    dl = copy.deepcopy(S.REF_DATA_LAYOUT)
    dl["window_layout"] = _harness_like_layout(dl)
    p0, c0, r0 = planner.plan(S.REF_BOX, S.REF_DATA_LAYOUT, b, objective="core_s", time_limit_s=30)
    p1, c1, r1 = planner.plan(S.REF_BOX, dl, b, objective="core_s", time_limit_s=30)
    assert float(p1["data"]["T_read"]) < planner.WINDOW_SELECT_MIN_T_READ_S
    assert not r1["window_select"]["applied"] and r1["window_select"]["reason"].startswith("T_read < 1")
    assert _planmod.sha256(p1) == _planmod.sha256(p0)
    p2, c2, r2 = planner.plan(S.REF_BOX, dl, b, objective="core_s", time_limit_s=30, knobs={"window_select": "on"})
    assert r2["window_select"]["applied"] and _cert.check_against_plan(c2, p2) == []
