# SPDX-License-Identifier: GPL-3.0-or-later
"""Rigorous certificate of keep-masked per-detector power stages (antenna_keep.py, keep certificate part): capture of
the kept terms (am_capture law over kept terms), keep thresholds, dominance transfer, and the keep-aware twin hooks
(am_capture, twins.stage_dof, gap_law dof_miss, gapseg active dof); every hook is a no-op without a mask."""
import copy
import json
import math
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

from vernier import am_capture as am
from vernier import antenna_keep as ak
from vernier import cert as C
from vernier import gap_law as gl
from vernier import gapseg as gs
from vernier import plan as planmod
from vernier import twins as tw


@pytest.fixture(autouse=True)
def _offbin_audit_mode(monkeypatch):
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery."""
    monkeypatch.setenv("VERNIER_OFFBIN", "off")


ATLAS = Path(__file__).resolve().parents[2] / "python" / "vernier" / "data" / "frontier.jsonl"


def _row(rid):
    for line in ATLAS.open():
        r = json.loads(line)
        if r["id"] == rid:
            return r
    raise KeyError(rid)


def _jks(cosi, psi, phi0):
    Ap, Ax = 0.5 * (1.0 + cosi * cosi), cosi
    c2, s2, cp, sp = math.cos(2 * psi), math.sin(2 * psi), math.cos(phi0), math.sin(phi0)
    return (np.array([Ap * cp * c2 - Ax * sp * s2, Ap * cp * s2 + Ax * sp * c2]),
            np.array([-Ap * sp * c2 - Ax * cp * s2, -Ap * sp * s2 + Ax * cp * c2]))


@pytest.fixture(scope="module")
def n2plan():
    """N2 fdmt_subcoh_zoom row of the -2 half-decade (the atlas row of injection-campaign design fr_pt_hm20): 128 x 4251 s sc_a segments."""
    return copy.deepcopy(_row("sl_m20_n2_k5_t_27")["plan"])


def _mask(p, phi=0.6):
    q = copy.deepcopy(p)
    ak.mark_plan(q, phi, None)
    return q


def test_no_mask_hooks_are_noops(n2plan):
    p = n2plan
    a = am.stage_retained(p, 0)
    assert "keep_mask" not in a[1]
    assert tw.stage_dof(p["stages"][0], p) == 4 * int(p["stages"][0]["N"])
    for k in range(len(p["stages"])):
        assert ak.stage_keep(p, k) is None


def test_all_ones_mask_reproduces_am_capture(n2plan):
    p = copy.deepcopy(n2plan)
    sp = p["spectra"][[s["id"] for s in p["spectra"]].index(p["stages"][0]["spectra"])]
    base_ret, base_rec = am.stage_retained(p, 0)
    sp["keep_mask"] = [1] * (len(gl._provider_segments(p, sp)) * len(p["data"]["detectors"]))
    ret, rec = am.stage_retained(p, 0)
    assert rec["keep_mask"]["terms_kept"] == rec["keep_mask"]["terms_active"] == 2 * int(p["stages"][0]["N"])
    assert ret == pytest.approx(base_ret, abs=1e-9)
    assert rec["lambda_min"] == pytest.approx(base_rec["lambda_min"], abs=1e-9)
    assert tw.stage_dof(p["stages"][0], p) == 4 * int(p["stages"][0]["N"])


def test_kept_capture_is_orientation_average_and_lambda_min_bound(n2plan):
    q = _mask(n2plan, 0.5)
    M, Qa, Qk, n_act, n_kept = ak.stage_capture(q, 0)
    assert n_kept == sum(q["spectra"][1]["keep_mask"][:2 * int(q["stages"][0]["N"])]) or n_kept < n_act
    rng = np.random.default_rng(11)
    num = den = 0.0
    worst = 1.0
    lam = am.retained_lower(M, Qk)
    for _ in range(4000):
        vc, vs = _jks(rng.uniform(-1, 1), rng.uniform(0, math.pi), rng.uniform(0, 2 * math.pi))
        lk = vc @ Qk @ vc + vs @ Qk @ vs
        lf = vc @ M @ vc + vs @ M @ vs
        num += lk
        den += lf
        worst = min(worst, lk / lf)
    tr = am.trace_ratio_lower(M, Qk)
    assert abs(num / den - tr) < 0.02 * tr
    assert worst >= lam - 1e-9
    assert ak._trace_ratio_upper(M, Qk) >= tr and ak._lam_min_upper(M, Qk) >= lam
    # dropping terms only removes non-negative forms
    assert tr <= am.trace_ratio_lower(M, Qa) + 1e-9


def test_mark_plan_dof_threshold_and_twin_dof(n2plan):
    q = _mask(n2plan, 0.6)
    planmod.validate(q)
    for k in (0, 1):
        st, st0 = q["stages"][k], n2plan["stages"][k]
        nk = ak.kept_terms(q, k)
        assert st["select"]["dof"] == 2 * nk == tw.stage_dof(st, q)
        xb, db = ak.base_stage_threshold(st0)
        qb = C.arb_hi(C.arb_chi2_sf(xb, db))
        qk = C.arb_lo(C.arb_chi2_sf(st["select"]["x"], st["select"]["dof"]))
        assert qk >= qb * (1 + ak.TAIL_SLACK)                        # null tail >= base tail (+ slack)
        assert qk <= qb * (1 + 1e-4)                                 # ... and not much more
        assert float(np.float32(st["select"]["x"])) == st["select"]["x"]
    # final-stage rule: tail never grows
    x = ak.final_keep_threshold(74.6, 4, 2)
    assert C.arb_hi(C.arb_chi2_sf(x, 2)) <= C.arb_lo(C.arb_chi2_sf(74.6, 4))


def test_dominance_transfer_synthetic():
    d, q = 512, 7.5e-6
    x = float(stats.chi2.isf(q, d))
    xk = ak.keep_threshold(x, d, 308)
    assert ak.dominance_factor(x, d, xk, 308, 0.85) == 1.0          # hm20-like: no certified loss
    f = ak.dominance_factor(x, d, xk, 308, 0.40)                   # too little capture: a certified loss
    assert 0.5 <= f < 1.0
    assert ak._dt_holds(x, d, xk, 308, 0.40, f)[0] and not ak._dt_holds(x, d, xk, 308, 0.40, f * 1.01)[0]
    # fewer dof at full capture beats the base at f = 1, and a stage cannot gain more than its capture allows
    assert ak._dt_holds(x, d, xk, 308, 1.0, 1.0)[0]
    assert not ak._dt_holds(x, d, xk, 308, 0.85, 1.0 / math.sqrt(0.80))[0]


def test_certify_keep_n2_row(n2plan):
    q = _mask(n2plan, 0.6)
    res = ak.certify_keep(n2plan, q)
    assert not res["all_masked"] and [s["k"] for s in res["stages"]] == [0, 1]
    assert res["factor"] == 1.0
    assert all(0.8 < s["r"] < 0.9 for s in res["stages"])


def test_gap_hooks_count_only_kept_terms(n2plan):
    p = copy.deepcopy(n2plan)
    w0, w1 = (float(v) for v in p["data"]["window_gps"])
    rng = np.random.default_rng(5)
    T = 1800.0
    t = w0 + T * np.arange(int((w1 - w0) // T))
    lay = {"detectors": list(p["data"]["detectors"]), "T_sft": T,
           "t_start": {X: t[rng.uniform(size=t.size) < 0.8] for X in p["data"]["detectors"]}}
    q = _mask(p, 0.6)
    f0 = gl.stage_gap_factors(p, 0, lay)
    f1 = gl.stage_gap_factors(q, 0, lay)
    _, kept = ak.stage_keep(q, 0)
    assert f1["dof_miss"] <= 2 * int(kept.sum()) < f0["dof_miss"]
    assert f1["L_eff"] == f0["L_eff"]                    # coverage of the stage (the capture is relative to all of it)
    a0 = gs.stage_factors(p, 0, lay, adapt=False)
    a1 = gs.stage_factors(q, 0, lay, adapt=False)
    assert a1["d_A"] <= 2 * int(kept.sum()) < a0["d_A"]


def test_twin_certificate_with_mask_uses_base_dof_per_term():
    """Route (a) end to end on a stored twin-certified design whose base stage models 4 dof per (segment, detector)
    term (N1 P2 convention: dof 72 = 4 x 9 x 2): the keep plan carries dof 4 x kept, the model block's base dof does
    not override it, and the twin certificate is consistent with the (more conservative) dominance transfer."""
    from vernier import retained as R
    data = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"
    d = next(x for x in json.loads(data.read_text()) if x["family"] == "N1" and "HYBRID-SS" in x["plan"]["meta"]["name"])
    p = d["plan"]
    q = copy.deepcopy(p)
    ak.mark_plan(q, 0.6, None)
    nk = ak.kept_terms(q, 0)
    assert q["stages"][0]["select"]["dof"] == 4 * nk and tw.stage_dof(q["stages"][0], q) == 4 * nk
    with R.use(R.LINEAR):
        c0 = C.certify(p, price_table=d["price_table"])
        c1 = C.certify(q, price_table=d["price_table"])
    rec = c1["meta"]["am_capture"][0]
    assert rec["keep_mask"]["terms_kept"] == nk
    f_dt = ak.certify_keep(p, q)["factor"]
    ratio = c1["power"]["D_P"] / c0["power"]["D_P"]
    assert f_dt <= ratio + 0.011          # DT is a lower bound of the exact law's ratio (D_P floored to 0.01)
    assert 0.9 < ratio < 1.02             # 9 segments: no gain, a small certified loss


# ------------------------------------------------------------------ keep_mask + window_select
def _shifted_keep_row_plan(rid="sl_m20_n2_k5_t_27+keep60"):
    from vernier import planner_atlas as pat
    from vernier import window_select as ws
    row = next(r for r in pat.load_atlas(keep_mask=True) if r["id"] == rid)
    p = copy.deepcopy(row["plan"])
    w0, w1 = (float(x) for x in p["data"]["window_gps"])
    T = 1800.0
    ts = np.arange(w0, w1 - T + 1e-6, T)
    ts = ts[~((ts >= 0.5 * (w0 + w1) - 30 * 86400.0) & (ts < 0.5 * (w0 + w1) + 30 * 86400.0))]   # hole at the centre
    lay = {"detectors": list(p["data"]["detectors"]), "T_sft": T, "t_start": {X: ts for X in p["data"]["detectors"]}}
    q, info = ws.apply_window(p, lay)
    assert info["moved_s"] != 0.0
    return row, p, q


def test_keep_signature_sees_window_shift_and_certify_fails_closed():
    """A keep row's plan moved by window_select.apply_window keeps its centred masks; the keep certificate must not
    accept it (the masks were selected for other sidereal phases)."""
    from vernier import planner_adapters as pa
    from vernier import planner_shapes as ps
    from vernier import prices
    row, p, q = _shifted_keep_row_plan()
    assert pa._keep_signature(p) == pa._keep_signature(row["plan"])
    assert pa._keep_signature(p) != pa._keep_signature(q)
    ad = pa.get_adapter(row["shape"])
    with pytest.raises(ValueError, match="keep-mask row"):
        ad.certify({"atlas_row": row}, q, p["box"], ps.REF_DATA_LAYOUT, prices.resolve_table("paper-V2"),
                   objective="b_incl", alpha=0.01, p_det=0.9)


def test_window_select_never_moves_a_keep_plan():
    """planner._window_select_winner keeps a keep_mask winner at its centred window (masks are not recomputed)."""
    from vernier import planner
    from vernier import planner_shapes as ps
    from vernier import prices
    row, p, q = _shifted_keep_row_plan()
    w0, w1 = (float(x) for x in p["data"]["window_gps"])
    ts = np.arange(w0, w1 - 1800.0 + 1e-6, 1800.0)
    ts = ts[~((ts >= 0.5 * (w0 + w1) - 30 * 86400.0) & (ts < 0.5 * (w0 + w1) + 30 * 86400.0))]
    wlay = {"detectors": list(p["data"]["detectors"]), "T_sft": 1800.0, "t_start": {X: ts for X in p["data"]["detectors"]}}
    winner = {"shape": row["shape"], "cost_cert": 1.0, "ev": {"spec": {"atlas_row": row}}}
    cert0 = {"power": {"D_P": float(row["D"])}}
    for mode in ("auto", "on"):
        p2, c2, cost, log = planner._window_select_winner(winner, p, cert0, wlay, "window_only", mode, p["box"],
                                                          ps.REF_DATA_LAYOUT, prices.resolve_table("paper-V2"),
                                                          "core_s", 0.01, 0.9, None, 1e99)
        assert p2 is p and c2 is cert0 and cost is None and not log["applied"]
        assert "keep_mask" in log["reason"]


def test_fast_kernel_calls_scales_keep_mask_spectra(n2plan):
    """prices._fast_kernel_calls must apply _keep_share to seg_col like bench_calls.kernel_calls."""
    from vernier import bench_calls as bc, planner_shapes as ps, prices
    q = _mask(n2plan, 0.5)
    est = ps.estimate_plan_units(q)
    tc = ps._tile_band_components(q)
    g_fast = {g.get("provider"): g["units"]["seg_col"] for g in prices._fast_kernel_calls(q, est, tc, "cpu") if g["kernel"] == "spectra"}
    g_ref = {g.get("provider"): g["units"]["seg_col"] for g in bc.kernel_calls(q)[0] if g["kernel"] == "spectra"}
    assert g_fast["coarse"] == pytest.approx(g_ref["coarse"], rel=1e-9)
    est0 = ps.estimate_plan_units(n2plan)
    g_base = {g.get("provider"): g["units"]["seg_col"] for g in prices._fast_kernel_calls(n2plan, est0, tc, "cpu") if g["kernel"] == "spectra"}
    assert g_fast["coarse"] == pytest.approx(0.5 * g_base["coarse"], rel=0.02)
