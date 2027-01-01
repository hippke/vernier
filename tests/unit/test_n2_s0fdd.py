# SPDX-License-Identifier: GPL-3.0-or-later
"""Executed stage-0 law of N2-family plans (offline certification tool n2_s0_exec_law) and the row-level certificate caps
(vernier.n2_fidelity)."""
import copy
import json
import math
import os
import sys

import numpy as np
import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "python"))
from vernier import n2_fidelity as NF  # noqa: E402

N2S = os.environ.get("VERNIER_N2_FAMILY_SCRIPTS", "")   # desk-only: the N2 family certifier scripts (local.mk)
need_n2 = pytest.mark.skipif(not (N2S and os.path.isdir(N2S)), reason="N2 family scripts not available (VERNIER_N2_FAMILY_SCRIPTS)")
_N2P = os.environ.get("VERNIER_N2_PRICE_DATA", "")      # desk-only: the measured FFT table the N2 price module reads
need_n2_prices = pytest.mark.skipif(not (_N2P and os.path.exists(_N2P)), reason="N2 price tables not available (VERNIER_N2_PRICE_DATA)")
ROW_ONE = "n2-cert-060"                 # fft_seg, L_tree 10, L_fdd 4, executed: one fdd node
ROW_SC = "d2535_p00_t85_bl_1"           # fr_pt_hm05 source: sc_a 5 columns, L_fdd 16, executed fdd step 4.99e-17


def _row(rid):
    p = os.path.join(ROOT, "python", "vernier", "data", "frontier.jsonl")
    for line in open(p):
        r = json.loads(line)
        if r.get("id") == rid:
            return r
    pytest.skip(f"row {rid} not in the atlas")


def test_geometry_and_key():
    g = NF.geometry(_row(ROW_ONE)["plan"])
    assert (g["L_tree"], g["G_inc"], g["Ms"], g["n_col_fd"], g["active"]) == (10, 1, 0, 1, False)
    assert g["s_eff"] == pytest.approx(5.0 * 1500.0 / 10414008000.0 ** 2, rel=1e-12)
    g2 = NF.geometry(_row(ROW_SC)["plan"])
    assert (g2["n_col_fd"], g2["active"]) == (5, True)
    assert g2["step_fdd"] == pytest.approx(16.0 * g2["f_bin"] / ((g2["M_tree"] - 1) * g2["h"]) ** 2, rel=1e-12)
    k = NF.lattice_key(_row(ROW_SC)["plan"])
    assert k.startswith("n2s0:L9:G1:Ms0:fdd4.98528") and ":cols5:" in k and ":boxRc:" in k
    p = copy.deepcopy(_row(ROW_SC)["plan"])
    p["box"]["rect_at_fmax"] = False                 # another box shape is another key (no silent transfer)
    assert NF.lattice_key(p) != k


def test_certificate_adjust_caps_and_gaps(monkeypatch):
    r = _row(ROW_SC)
    plan = copy.deepcopy(r["plan"])
    plan.setdefault("meta", {})["atlas_id"] = r["id"]
    key = NF.lattice_key(plan)
    NF._rows.cache_clear()
    NF._rows_by_row.cache_clear()
    monkeypatch.setattr(NF, "_rows", lambda: {(r["id"], key): {"D_cap": 25.0, "D_s0": 25.5, "D_both": 25.0}})
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    D, rec = NF.certificate_adjust(plan, 26.6257)
    assert D == 25.0 and rec["D_cap"] == 25.0
    D, rec = NF.certificate_adjust(plan, 24.0)       # never raises D
    assert D == 24.0
    plan["meta"]["atlas_id"] = "unknown-row"
    D, rec = NF.certificate_adjust(plan, 26.0)
    assert D == 26.0 and rec["verdict"].startswith("gap")
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        NF.certificate_adjust(plan, 26.0)
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "off")
    assert NF.certificate_adjust(plan, 26.0) == (26.0, None)


def test_data_file_caps_never_exceed_row_D():
    p = os.path.join(ROOT, "python", "vernier", "data", NF.ROW_FILE)
    if not os.path.exists(p):
        pytest.skip("no row caps")
    rows = {}
    for f in ("frontier.jsonl",):
        for line in open(os.path.join(ROOT, "python", "vernier", "data", f)):
            r = json.loads(line)
            rows[r["id"]] = r
    n = 0
    for line in open(p):
        e = json.loads(line)
        r = rows[e["row"]]
        assert e["D_cap"] <= float(e["D_row"]) + 1e-12      # the atlas D may since be lower (joint off-bin law applied): min()
        assert e.get("D_both") is not None                  # one certificate with all laws (no min of separate fixes)
        vals = [v for v in (e.get("D_s0"), e.get("D_both"), e.get("D_s0_v1"), e.get("D_both_v1")) if v is not None]
        assert e["D_cap"] <= min(vals) + 1e-12
        if e.get("law_version") == 2:            # stage 0 / spectra only: short key, stages >= 1 flagged
            assert e.get("stages_ge1") is None
            assert e["lattice_key"] == NF.lattice_key(r["plan"], full=False)
        else:                                    # law v5 / v6 (per-box shift mixture): the whole executed plan, stages >= 1 proven
            assert e.get("law_version") in (5, 6) and e.get("stages_ge1") == "proven"
            if e.get("law_version") == 6:        # combined v6 never below the law-v5 certificate of the same plan
                comb = e.get("D_cap_base_S1", e["D_cap_base"])
                assert e["D_raw_v6"] > 0 and comb >= e["D_raw_v5"] - 1e-12
                if e.get("D_raw_seg") is not None:   # per-segment off-bin law: D = min(v6 combined, offbin_seg/3 on the same plan)
                    assert e["D_cap_base"] == min(comb, e["D_raw_seg"])
                    r_min = float(e.get("r_min") or 1.0)
                    f4 = lambda x: math.floor(x * 1e4) / 1e4
                    assert e["D_both"] == (f4(f4(e["D_cap_base"]) * math.sqrt(r_min)) if r_min < 1.0
                                           else f4(e["D_cap_base"]))
                    assert e["D_both"] <= e["D_both_S1"] + 1e-12 and e["per_segment"].startswith("proven")
            if e.get("plan_source") in ("planner", "figure", "pick"):   # another executed plan of the row (same stage 0):
                # the planner's atlas-path plan, a figure plan or a budget pick plan certified directly
                assert e["lattice_key"].startswith(NF.lattice_key(r["plan"], full=False) + ":x0")
                assert e["lattice_key"] != NF.lattice_key(r["plan"])
            else:
                assert e["lattice_key"] == NF.lattice_key(r["plan"])
            assert e["D_cap_base"] > 0 and e["cap_rel"] <= 1.0
        n += 1
    assert n > 0


@need_n2
def test_patch_ctx_executed_law():
    """Brady part unchanged for G_inc 1; leaf term = executor track (flat inside a group) - template track; fdd: no
    separate parabola rounding, symmetric pad s_eff / 2."""
    sys.path.insert(0, N2S)
    import n2_core as C
    import n2_s0_exec_law as X
    tab = C.build_amplitude_tables(nx=200, ny=30, xmax=2.0, ymax=3.0)
    h = 3000.0
    for L_tree, G_inc in ((4, 1), (3, 3)):
        ctx = C.eval_fdmt_stage0_ib_rand(L_tree, G_inc, h, 4, 0.3, 1e-4, tab, n_ab=(4, 2))
        e_fam = ctx["e_tilde_exp"].copy()
        Mt = 1 << L_tree
        geom = dict(M_tree=Mt, G_inc=G_inc, L_tree=L_tree, h=h, f_bin=1.0 / (2.0 * h), s_eff=2e-17, active=True,
                    step_fdd=2e-17, Ms=0, n_col_fd=1)
        X.patch_ctx(ctx, geom)
        M0 = Mt * G_inc
        assert len(ctx["e_par_list"]) == 1 and not np.any(ctx["e_par_list"][0])
        assert not np.any(ctx["leaf_err"])
        t = (np.arange(M0) - 0.5 * (M0 - 1)) * h
        t2c = t ** 2 - np.mean(t ** 2)
        np.testing.assert_allclose(ctx["fdd_hi"], 0.5 * 1e-17 * np.abs(t2c) * 2.0 * h, rtol=1e-12)
        np.testing.assert_allclose(ctx["fdd_lo"], -ctx["fdd_hi"])
        paths, _ = C.brady_paths(L_tree)
        grp = np.arange(M0) // G_inc
        for d in range(Mt):
            read = paths[d][grp].astype(float)                          # executor: Brady path, flat in a group
            tmpl = d * t / ((Mt - 1) * G_inc * h)                       # template track d Dfd t / delta
            r = read - tmpl
            np.testing.assert_allclose(ctx["e_tilde_exp"][d] - ctx["e_tilde_exp"][d].mean(), r - r.mean(), atol=1e-12)
        if G_inc == 1:
            np.testing.assert_allclose(ctx["e_tilde_exp"], e_fam, atol=0)


@need_n2
def test_exec_column_table_layout():
    sys.path.insert(0, N2S)
    import n2_s0_exec_law as X
    g = NF.geometry(_row(ROW_SC)["plan"])
    tb = X.exec_column_table(g, 1e-4, nx=100, ny=8)
    ys = [c["y"] for c in tb["cols"]]
    assert len(ys) == 5 and ys[2] == 0.0
    assert ys[0] == pytest.approx(-ys[4]) and ys[1] == pytest.approx(-ys[3])
    _, dfd_col, ext, _ = X.column_delta(g)
    assert ys[3] - ys[2] == pytest.approx(dfd_col * g["h"] ** 2)
    for c in tb["cols"]:                                                  # executor's auto R is in the set
        assert int(math.ceil(0.5 * abs(c["y"]))) + 1 in c["R"] or c["y"] == 0.0
    assert np.all(np.diff(tb["bin_lo"]) <= 0) and np.all(np.diff(tb["ib_lo"]) <= 0)
    assert 0.0 <= tb["bin_lo"][0] <= 1.0


@need_n2
@need_n2_prices
def test_install_parent_box_and_inert_when_inactive():
    """Inactive hooks leave the family certifier bit-identical; active: the first child stage gets s_eff / 2."""
    sys.path.insert(0, N2S)
    import n2_design as N
    import n2_s0_exec_law as X
    spec = dict(_row(ROW_ONE)["params"])
    cache = N.TableCache()
    a = N.build_and_eval(spec, cache, certify=False)
    X.install(N)
    X.install(N)                                                          # idempotent
    b = N.build_and_eval(spec, N.TableCache(), certify=False)
    assert a["D90"] == b["D90"]
    log = {}
    cache2 = N.TableCache()
    X.activate(NF.geometry(_row(ROW_ONE)["plan"]), cache2, log)
    try:
        c = N.build_and_eval(spec, cache2, certify=False)
    finally:
        X.deactivate(cache2)
    assert c is not None
    assert log["dfdd_p"][0][2] == pytest.approx(0.5 * 5.0 * 1500.0 / 10414008000.0 ** 2)


@need_n2
@need_n2_prices
def test_child_stage_gets_executed_column_table():
    """StackSlide child stages on the coarse sc_a spectrum use the executed column table (own-column lookup)."""
    sys.path.insert(0, N2S)
    import n2_design as N
    import n2_s0_exec_law as X
    X.install(N)
    r = _row(ROW_SC)
    g = X.geometry(r["plan"])
    assert len(g["children"]) == len(r["params"].get("ss_stages", [])) >= 1
    log = {}
    cache = N.TableCache()
    X.activate(g, cache, log)
    try:
        N.build_and_eval(dict(r["params"]), cache, certify=False)
    finally:
        X.deactivate(cache)
    assert log["s0_table"] == "exec sc_a columns"
    assert len(log["children"]) == len(g["children"])
    assert log["children"][0]["delta_y"] > 0.5 * X.column_delta(g)[1] * g["h"] ** 2


def test_caporder_uniform_cap_then_transfer_factor():
    """Cap order: D 100, gap / weighted-adapt_dof factor f 0.9, cap 80 -> 72 (min(D, cap) x f), for the mtf fidelity /
    executed stage-0 law path (planner_adapters.apply_uniform_cap) and the N2 executed stage-0 row caps (n2_fidelity.cap_value / certificate_adjust)."""
    from vernier import planner_adapters as PA
    D, f, cap = 100.0, 0.9, 80.0
    D_cert = D * f                                                       # the certificate depth after the factor
    out, _ = PA.apply_uniform_cap(D_cert, f, lambda Du: (min(Du, cap), None))
    assert out == pytest.approx(72.0, abs=1e-12)
    out, _ = PA.apply_uniform_cap(D_cert, f, lambda Du: (Du, None))     # no binding cap: unchanged
    assert out == D_cert
    out, _ = PA.apply_uniform_cap(70.0 * f, f, lambda Du: (min(Du, cap), None))
    assert out == 70.0 * f
    e = {"cap_rel": cap / D, "D_cap": cap}
    assert NF.cap_value(e, d_start=D, scale=f) == pytest.approx(72.0, abs=1e-12)


def test_caporder_n2_certificate_adjust(monkeypatch):
    r = _row(ROW_SC)
    plan = copy.deepcopy(r["plan"])
    plan.setdefault("meta", {})["atlas_id"] = r["id"]
    key = NF.lattice_key(plan)
    NF._rows_by_row.cache_clear()
    monkeypatch.setattr(NF, "_rows", lambda: {(r["id"], key): {"D_cap": 80.0, "cap_rel": 0.8}})
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    D, rec = NF.certificate_adjust(plan, 90.0, d_start=100.0, scale=0.9)
    assert D == pytest.approx(72.0, abs=1e-12) and rec["scale"] == 0.9



def _cap_entry(r, key, **kw):
    e = {"row": r["id"], "lattice_key": key, "D_cap": 79.0, "D_cap_base": 80.0, "D_base_row": 100.0, "cap_rel": 0.8}
    e.update(kw)
    return e


def test_batch173_equal_geometry_cap_base_times_plan_window(monkeypatch):
    """Finding 3 (proven case): equal executed geometry -> min(D, D_cap_base x window x factors); window placement
    enters only through the plan's C-5 factor (a window-moved plan with r_min 1 gets the pre-window cap)."""
    r = _row(ROW_SC)
    plan = copy.deepcopy(r["plan"]); plan.setdefault("meta", {})["atlas_id"] = r["id"]
    key = NF.lattice_key(plan)
    NF._rows_by_row.cache_clear()
    monkeypatch.setattr(NF, "_rows", lambda: {(r["id"], key): _cap_entry(r, key)})
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    D, rec = NF._certificate_adjust_s0(plan, 100.0 * 0.95 * 0.9, d_start=100.0, scale=0.9, win=0.95)
    assert D == pytest.approx(80.0 * 0.95 * 0.9, abs=1e-12) and rec["transfer"] == "proven"
    D, _ = NF._certificate_adjust_s0(plan, 100.0, d_start=100.0, scale=1.0, win=1.0)       # window-moved plan
    assert D == pytest.approx(80.0, abs=1e-12)
    D, _ = NF._certificate_adjust_s0(plan, 50.0 * 0.9, d_start=50.0, scale=0.9, win=1.0)   # scaled-down start
    assert D == pytest.approx(40.0 * 0.9, abs=1e-12)


def test_batch173_other_geometry_unproven_and_enforce_refuses(monkeypatch):
    """Finding 3 (unproven case): the row's cap certifies another executed geometry -> best effort min(D, windowed
    absolute cap x factors, ratio), flagged; enforce refuses."""
    r = _row(ROW_SC)
    plan = copy.deepcopy(r["plan"]); plan.setdefault("meta", {})["atlas_id"] = r["id"]
    NF._rows_by_row.cache_clear()
    monkeypatch.setattr(NF, "_rows", lambda: {(r["id"], "another-key"): _cap_entry(r, "another-key")})
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    D, rec = NF.certificate_adjust(plan, 100.0, d_start=100.0, scale=1.0, win=1.0)
    assert D == pytest.approx(79.0, abs=1e-12) and rec["transfer"].startswith("unproven")
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        NF.certificate_adjust(plan, 100.0, d_start=100.0, scale=1.0, win=1.0)
    NF._rows_by_row.cache_clear()


def test_batch173_key_covers_child_stages_and_segments():
    p = copy.deepcopy(_row(ROW_SC)["plan"])
    k = NF.lattice_key(p)
    sp = {x["id"]: x for x in p["spectra"]}[p["stages"][0]["spectra"]]
    sp["segments"]["count"] = int(sp["segments"]["count"]) + 2                          # other coarse segments
    assert NF.lattice_key(p) != k
    p = copy.deepcopy(_row(ROW_SC)["plan"])
    p["stages"][1]["N"] = int(p["stages"][1]["N"]) - 2                                  # other child stage
    assert NF.lattice_key(p) != k


def test_batch173_unfloored_window_floor_once():
    """Finding 2: the window factor enters unfloored and the certificate floors once (n2-cert-008 type case:
    D 8.1500, cap_rel ~ 1, sqrt(r_min) ~ 1 - 4e-6 -> 8.14 with the old double floor, 8.15 now)."""
    import math
    D_pre, r_min, cap_base = 8.1504, 0.99999, 8.1502
    win = math.sqrt(r_min)
    floor2 = lambda x: math.floor(x * 100.0 + 1e-9) / 100.0
    old = floor2(min(floor2(D_pre * win), floor2(D_pre * win) / D_pre * cap_base))   # floored D and floored ratio
    new = floor2(min(D_pre * win, NF.cap_value({"D_cap_base": cap_base, "D_base_row": D_pre}, D_pre, 1.0, win)))
    assert new == 8.15 and old == 8.14


def test_batch173_mtf_proven_uses_unfloored_pre_window_cap(monkeypatch):
    from vernier import mtf_fidelity as MF
    ec = {"D_exec": 32.49, "D_exec_full": 32.49578453147819, "r_min_plan": 0.9940782191008329}
    assert MF._cap_base(ec) == pytest.approx(32.49578453147819 / math.sqrt(0.9940782191008329), rel=1e-15)


def test_batch173_mtf_row_signature_available():
    """The row-level mtf transfer check needs the row's certified plan: _atlas_mtf_rows carries it (a missing plan made
    every row-level transfer 'unproven')."""
    from vernier import mtf_fidelity as MF
    rows = MF._atlas_mtf_rows()
    rid = next(iter(rows))
    assert isinstance(rows[rid].get("plan"), dict)
    MF._row_cert_signature.cache_clear()
    assert MF._row_cert_signature(rid, "plan") == MF.exec_signature(rows[rid]["plan"])


def test_stages_ge1_unproven_flag_and_enforce(monkeypatch):
    """An N2-family plan whose stages >= 1 have no law-v5 entry (here: the row's plan with a changed stage-2
    threshold - same stage-0 key, other full key) is unproven at stages >= 1: report mode keeps the stage-0 value
    (law-v2 short-key entry) and flags the record; enforce mode refuses."""
    r = _row(ROW_SC)
    plan = copy.deepcopy(r["plan"]); plan.setdefault("meta", {})["atlas_id"] = r["id"]
    plan["stages"][2]["select"]["x"] = float(plan["stages"][2]["select"]["x"]) * 1.001
    assert NF.lattice_key(plan, full=False) == NF.lattice_key(r["plan"], full=False)
    assert NF.lattice_key(plan) != NF.lattice_key(r["plan"])
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "report")
    D0, _ = NF._certificate_adjust_s0(plan, 30.0)
    D, rec = NF.certificate_adjust(plan, 30.0)
    assert D == D0
    assert rec["stages_ge1"]["verdict"].startswith("unproven at stages >= 1")
    ev = rec["stages_ge1"]["evidence"]
    sc = [e for e in ev if e["stage"] == "sc"]
    assert sc and all(isinstance(e["ratio"][0], float) and e["ratio"][0] > 1.0 for e in sc)   # executed f coarser
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "enforce")
    with pytest.raises(ValueError):
        NF.certificate_adjust(plan, 30.0)
    monkeypatch.setenv("VERNIER_MTF_FIDELITY", "off")
    assert NF.certificate_adjust(plan, 30.0) == (30.0, None)


def test_stages_ge1_flag_on_every_certified_n2_row():
    """Guard: every certified N2-certifier row's plan is either PROVEN at stages >= 1 through a law-v5 entry for its own
    full executed key (stage 0 + every stage >= 1), or carries the 'unproven at stages >= 1' flag."""
    import json as _j
    n = n_proven = 0
    for line in open(os.path.join(ROOT, "python", "vernier", "data", "frontier.jsonl")):
        r = _j.loads(line)
        if not (r.get("certified") and (r.get("recert") or {}).get("method") == "exact_n2_cert"):
            continue
        plan = copy.deepcopy(r["plan"]); plan.setdefault("meta", {})["atlas_id"] = r["id"]
        _, rec = NF.certificate_adjust(plan, float(r["D"]))
        v = rec["stages_ge1"]["verdict"]
        if v.startswith("proven"):
            assert rec["transfer"] == "proven" and rec["entry_stages_ge1"] == "proven", r["id"]
            n_proven += 1
        else:
            assert v.startswith("unproven"), r["id"]
        n += 1
    assert n >= 100


def test_stages_ge1_key_covers_every_child_stage():
    """The full executed key changes with any stage >= 1 threshold, window or child step (no silent transfer)."""
    p = copy.deepcopy(_row(ROW_SC)["plan"])
    k = NF.lattice_key(p)
    for mut in ("x", "win", "step"):
        q = copy.deepcopy(p)
        st = q["stages"][2]
        if mut == "x":
            st["select"]["x"] = float(st["select"]["x"]) * 1.001
        elif mut == "win":
            st["bank"]["win"] = [int(x) + 1 for x in st["bank"]["win"]]
        else:
            st["bank"]["step"] = [float(x) * 0.5 for x in (st["bank"].get("step") or [1e-5, 1e-11, 1e-17])]
        assert NF.lattice_key(q) != k, mut




def test_stages_ge1_proven_through_v5_entry(monkeypatch):
    """The row's own plan with a law-v5 entry (full key): proven at stages >= 1, D = min(D, v5 cap), no flag; enforce
    accepts; the v5 cap is the combined certificate's pre-window D_raw x the plan's window factor."""
    r = _row(ROW_SC)
    plan = copy.deepcopy(r["plan"]); plan.setdefault("meta", {})["atlas_id"] = r["id"]
    e5 = NF._rows().get((r["id"], NF.lattice_key(r["plan"])))
    if e5 is None:
        pytest.skip("no law-v5 entry for the row")
    assert e5["law_version"] in (5, 6) and e5["stages_ge1"] == "proven"      # v6: per-box shift mixtures, same key
    for mode in ("report", "enforce"):
        monkeypatch.setenv("VERNIER_MTF_FIDELITY", mode)
        D, rec = NF.certificate_adjust(plan, 30.0)
        assert rec["stages_ge1"]["verdict"].startswith("proven")
        assert rec["transfer"] == "proven"
        assert D <= e5["D_cap_base"] + 1e-9 and D <= 30.0
