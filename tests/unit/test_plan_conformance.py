# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner conformance tests: child bounds and windows, the MTF de-chirp cell, truncated atlas rows,
unresolved stage-0 banks. Caps / survivor-RAM tests are in test_plan_caps.py."""
import copy

import pytest

from vernier import planner_adapters as A, planner_atlas as AT, planner_shapes as S, twins_bank as tb


@pytest.fixture(scope="module")
def atlas():
    at = AT.load_atlas()
    return {r["id"]: r for r in (at if isinstance(at, list) else at.get("rows", at))}


def _raw_row(rid):
    """The stored atlas row as on disk (the module fixture's plans are conformed in place by the adapter fast path)."""
    import json
    with open(AT.default_atlas_path()) as f:
        for line in f:
            if rid in line:
                r = json.loads(line)
                if r.get("id") == rid:
                    return r
    raise KeyError(rid)


def _plan(_ad_name, row):
    p, *_ = A.AtlasShapeAdapter(row["shape"])._plan_from_row(row, S.REF_BOX, S.REF_DATA_LAYOUT, "paper-V2", "b_incl",
                                                             1e20, validate=True)
    return p


def test_atlas_rows_with_truncated_ladders_are_rejected(atlas):
    assert "4 of K=9" in AT.atlas_row_truncated(atlas["unify-0539"])
    assert "fine stage" in AT.atlas_row_truncated(atlas["unify-0126"])
    for rid in ("unify-0167", "unify-0168", "unify-0169", "unify-0170", "unify-0171"):   # repaired rows
        assert AT.atlas_row_truncated(atlas[rid]) == ""
    ad = A.AtlasShapeAdapter("coherent_prefix")
    ev = ad.evaluate({"atlas_row": atlas["unify-0539"]}, 1e30, S.REF_BOX, S.REF_DATA_LAYOUT,
                     A._prices.resolve_table("paper-V2"))
    assert not ev["feas"]


def test_sc_bcc_children_bound(atlas):
    rows = [r for r in atlas.values() if r.get("shape") == "sc_bcc" and isinstance(r.get("plan"), dict)]
    p = _plan("atlas", rows[len(rows) // 2])
    tile = tb.plan_tiles(p, [0])[0]
    n = 0
    for k in range(1, len(p["stages"])):
        st = p["stages"][k]
        if st["bank"].get("enclosure") == "minkowski_ellipsoid":
            bt = tb.BankTile(st, p["box"], tile, **tb.plan_bank_geom(p, k))
            assert st["bank"]["m_max"] >= tb.children_bound(bt, p["stages"][k - 1])
            assert float(p["meta"]["children_expected"][str(k)]) > 0
            n += 1
    assert n > 0


def test_unresolved_stage0_bank_detected(atlas):
    # ss_chain, sc_a provider with cols fd 2: the stored plan is unresolved; conform_stage_resolution resolves it in
    # conform_plan, and the row itself is P-B truncated (label cut inside the stage list)
    raw = _raw_row("unify-0070")["plan"]
    assert S.stage0_resolution(raw) < S.RESOLUTION_MIN
    assert S.stage0_resolution(_plan("atlas", atlas["unify-0070"])) >= 1.0
    assert "stage list" in AT.atlas_row_truncated(atlas["unify-0070"])


def test_windows_cover_the_decoded_parent_cell(atlas):
    """Every rect_window children stage covers its parent's DECODED cell (plan.c derive mirror)."""
    p = _plan("atlas", atlas["n3-cert-032"])        # mtf: sc_a stage 0 (eff_P = 2), drift-lattice stages 1-2
    for k in range(1, len(p["stages"])):
        b = p["stages"][k]["bank"]
        if b.get("enclosure") != "rect_window":
            continue
        pg, cg = tb.plan_bank_geom(p, k - 1), tb.plan_bank_geom(p, k)
        ps = [pg["step"][0] or pg["f_bin_hz"], pg["step"][1], pg["step"][2]]
        cs = [cg["step"][0] or cg["f_bin_hz"], cg["step"][1], cg["step"][2]]
        for d in range(3):
            if ps[d] > 0 and cs[d] > 0:
                assert b["win"][d] * cs[d] >= 0.5 * ps[d] - 1e-30, (k, d, b["win"], ps, cs)
        assert b["m_max"] >= (2 * b["win"][0] + 1) * (2 * b["win"][1] + 1) * (2 * b["win"][2] + 1)


def test_mtf_dechirp_cell_from_yc(atlas):
    """MTF plans tile fd with the design's de-chirp cell Dc = 2 yc / h0^2 (n3 params and atlas labels)."""
    r = atlas["n3-cert-032"]
    p = _plan("atlas", r)
    h0 = {s["id"]: s for s in p["spectra"]}[p["stages"][0]["spectra"]]["T_seg"]
    dc = 2.0 * float(r["params"]["yc"]) / h0 ** 2
    assert p["prep"]["tile"]["dfd"] <= dc * (1 + 1e-9)
    assert p["prep"]["dechirp"] == "tile_centre"
    q = S.n3_to_plan(r["params"], validate=True)
    assert q["prep"]["tile"]["dfd"] <= dc * (1 + 1e-9)
    S.fit_tile_to_ram(q, int(14e9))
    assert q["prep"]["tile"]["dfd"] <= dc * (1 + 1e-9)    # the RAM fit never widens the cell


def _h0(p):
    return {s["id"]: s for s in p["spectra"]}[p["stages"][0]["spectra"]]["T_seg"]


def test_mtf_stored_row_plan_without_yc_fails_closed():
    """A stored atlas row plan carries neither label nor params (conformed directly from row['plan']):
    without the de-chirp cell, stage-0 residual would exceed yc; conform_dechirp_guard enforces it.
    Uncertified without yc; with yc the cell is applied, the plan carries meta.dechirp_yc,
    and a later conform without yc keeps it (idempotent)."""
    r = _raw_row("n3-cert-032")      # the stored plan as on disk (the atlas fixture's rows get conformed in place)
    yc = float(r["params"]["yc"])
    p = copy.deepcopy(r["plan"])
    S.conform_plan(p, final_share=True)
    assert "de-chirp residual" in p["meta"]["planfix"]["uncertified"]
    q = copy.deepcopy(r["plan"])
    S.conform_plan(q, final_share=True, yc=yc)
    dc = 2.0 * yc / _h0(q) ** 2
    assert q["prep"]["tile"]["dfd"] <= dc * (1 + 1e-9)
    assert q["meta"]["dechirp_yc"] == yc
    assert not q["meta"]["planfix"].get("uncertified")
    y_ex, y_d = S.mtf_dechirp_residual(q)
    assert y_ex <= yc * (1 + 1e-6) and y_d == yc
    q2 = copy.deepcopy(q)
    S.conform_plan(q2, final_share=True)
    assert q2["prep"]["tile"] == q["prep"]["tile"] and not q2["meta"]["planfix"].get("uncertified")
    S.fit_tile_to_ram(q2, int(14 * (1 << 30)))
    assert S.mtf_dechirp_residual(q2)[0] <= yc * (1 + 1e-6)


def test_n3_to_plan_records_yc(atlas):
    r = atlas["n3-cert-032"]
    q = S.n3_to_plan(r["params"], validate=True)
    assert q["meta"]["dechirp_yc"] == float(r["params"]["yc"])


def test_h_dechirp_cell_from_label(atlas):
    """R16 H designs de-chirp their stage-0 FFT-StackSlide segments within the same cell (label 'Dc h0^2/2 yc',
    no '*'); the de-chirp conform was mtf-only (gate e1600/e1700 h plans: 9.2 / 18.5 bins vs 0.367 / 0.193, 1/5 found)."""
    rows = [r for r in atlas.values() if r.get("shape") == "h" and "Dc h0^2/2" in str(r.get("label", ""))
            and len(r.get("plan", {}).get("stages", [])) >= 2]
    assert rows
    r = rows[0]
    yc = S.mtf_design_yc({"meta": {"label": r["label"]}})
    assert yc and yc > 0
    p = _plan("atlas", r)
    assert p["prep"]["tile"]["dfd"] <= 2.0 * yc / _h0(p) ** 2 * (1 + 1e-9)
    assert S.mtf_dechirp_residual(p)[0] <= yc * (1 + 1e-6)
    assert not (p["meta"].get("planfix") or {}).get("uncertified", "").count("de-chirp")


def test_mtf_yc_from_cell_and_unknown_yc_fails_closed():
    """yc is recovered from meta.dechirp_cell_fd (older plans record
    only the cell); a plan whose design yc cannot be found is measured-only even when its residual is small."""
    r = _raw_row("n3-cert-032")
    yc = float(r["params"]["yc"])
    q = copy.deepcopy(r["plan"])
    S.conform_plan(q, final_share=True, yc=yc)
    assert q["meta"].get("dechirp_cell_fd")
    q1 = copy.deepcopy(q)
    q1["meta"].pop("dechirp_yc")
    assert abs(S.mtf_design_yc(q1) - yc) <= 1e-9 * yc
    assert S.conform_dechirp_guard(q1) is None
    q2 = copy.deepcopy(q1)
    q2["meta"].pop("dechirp_cell_fd")
    q2["meta"].pop("label", None)
    q2["meta"].pop("params", None)
    assert S.mtf_dechirp_residual(q2)[0] <= yc * (1 + 1e-6)
    why = S.conform_dechirp_guard(q2)
    assert why and "design yc unknown" in why
def test_ss_chain_stage_banks_resolved_on_the_drift_lattice(atlas):
    """SS-chain StackSlide banks over an sc_a provider with cols.fd = J_s > 1 must not be anchored on the columns
    (which under-resolves the bank); conform_plan writes plan.c's inter-segment drift lattice as the explicit bank.step."""
    row = _raw_row("unify-0380")                    # ss_chain 1e14.0, J_s 2
    raw = row["plan"]
    (raw.get("meta") or {}).pop("planfix", None)
    assert S.stage0_resolution(raw) < S.RESOLUTION_MIN
    p = S.conform_plan(copy.deepcopy(raw), final_share=True)
    assert S.stage0_resolution(p) >= 1.0
    st0, sp = p["stages"][0], {s["id"]: s for s in p["spectra"]}[p["stages"][0]["spectra"]]
    f_bin = 1.0 / (2.0 * sp["T_seg"])
    assert st0["bank"]["step"][1] == pytest.approx(f_bin / ((st0["N"] - 1) * sp["T_seg"]), rel=1e-12)
    assert all(any(x > 0 for x in st["bank"].get("step", [])) for st in p["stages"] if st["combine"]["kind"] == "INCOH_DIRECT")
    g = tb.plan_bank_geom(p, 0)
    assert not g["anchored"] and g["step"][1] == pytest.approx(st0["bank"]["step"][1])
    assert all(sp.get("sc_R") == 0 for sp in p["spectra"] if sp["kind"] == "sc_a" and sp["cols"]["fd"] > 1)
    q = S.conform_plan(copy.deepcopy(p), final_share=True)          # idempotent
    assert [st["bank"].get("step") for st in q["stages"]] == [st["bank"].get("step") for st in p["stages"]]


def test_h_and_other_shapes_not_resolved(atlas):
    """h stays fail-closed (its atlas ladders are not the H designs); no other shape has an anchored StackSlide bank."""
    for rid in ("unify-0435",):                    # h, Lz 4 -> cols.fd 4, unresolved
        p = copy.deepcopy(atlas[rid]["plan"])
        assert S.conform_stage_resolution(p) == {}
        assert S.stage0_resolution(S.conform_plan(p, final_share=True)) < S.RESOLUTION_MIN
    for rid, r in atlas.items():
        if r["shape"] not in ("ss_chain", "h"):
            assert S.conform_stage_resolution(copy.deepcopy(r["plan"])) == {}, rid


def test_ss_chain_label_truncation_rule():
    """SS-chain label completeness: stage list and pass probabilities must be complete in the label."""
    lab = ("N5_Chain(N5_central): S2 StackSlide+interbin chain: h 2834.0 s (N_s 2^22, P 1.000, J_s 1); stages "
           "[M 951 gam 2 J 457 L 1] > [M 1274 gam 3 J 914 L 1] > [M 3158 gam 5 J 3656 L 8]; pass probs 0.029, 0.00024")
    row = {"shape": "ss_chain", "family": "SS-chain", "label": lab, "ladder": [[1, 1]] * 3}
    assert AT.atlas_row_truncated(row) == ""
    assert "pass probabilities" in AT.atlas_row_truncated(dict(row, label=lab[:-9]))
    assert "pass probabilities" in AT.atlas_row_truncated(dict(row, label=lab[:-17] + "0.0 [N 4194304]"))
    assert "stage list" in AT.atlas_row_truncated(dict(row, label=lab[:lab.index("[M 3158") + 9]))
    assert "ladder has 2" in AT.atlas_row_truncated(dict(row, ladder=[[1, 1]] * 2))


def test_n2_dechirp_fix_b_and_js1():
    """n2_to_plan emits sc_a (cols.fd=Js, sc_R=0) + cs_fdmt when Js > 1, keeps fft_seg + fdmt
    when Js == 1, records meta.dechirp_yc, resolves multi-SS stages, and preserves yc <= yc_design under RAM fit."""
    from vernier import lowlevel, plan as planmod

    fd_span = S.box_fd_span(S._normalize_box(S.REF_BOX))
    B = S.box_bandwidth(S.REF_BOX)

    # 1. Severe Js=7 single-SS N2 spec (gate_05/08 class, T_seg = 8502 s)
    spec_js7 = {
        "Ns": 12582912, "Js": 7, "spec_chirp": False, "mode": "IB_RAND",
        "L_tree": 9, "G_inc": 1, "L_fdd": 1, "M_tot": 768, "p0": 1e-4,
        "ss_stages": [{"M": 768, "gam": 4.0, "r_fd": 1, "r_fdd": 1, "p": 1e-5}],
        "subcoh_stages": [{"G": 8, "p": 1e-6}, {"G": 64, "p": 1e-6}, {"G": 768, "p": None}],
        "r_zoom": 1.0,
    }
    p7 = S.n2_to_plan(spec_js7, price_set="paper-M2", budget=1e14, validate=True)
    h7 = 12582912.0 / B
    yc7 = 0.5 * fd_span * h7 * h7 / 7.0
    sp0 = {s["id"]: s for s in p7["spectra"]}[p7["stages"][0]["spectra"]]
    assert sp0["kind"] == "sc_a"
    assert sp0["cols"] == {"fd": 7, "fdd": 1}
    assert sp0["sc_R"] == 0
    assert p7["stages"][0]["combine"]["variant"] == "cs_fdmt"
    assert p7["meta"]["dechirp_yc"] == pytest.approx(yc7, rel=1e-12)
    assert not (p7["meta"].get("planfix") or {}).get("uncertified")
    y_ex, y_d = S.mtf_dechirp_residual(p7)
    assert y_ex == pytest.approx(yc7, rel=1e-9) and y_d == pytest.approx(yc7, rel=1e-12)
    assert S.conform_dechirp_guard(p7) is None
    # Idempotent under repeated conform_plan and RAM fit
    p7_c = S.conform_plan(copy.deepcopy(p7), final_share=True)
    assert not (p7_c["meta"].get("planfix") or {}).get("uncertified")
    assert p7_c["prep"]["tile"] == p7["prep"]["tile"]
    p7_ram = copy.deepcopy(p7)
    S.fit_tile_to_ram(p7_ram, 1 << 30)
    assert S.mtf_dechirp_residual(p7_ram)[0] <= yc7 * (1.0 + 1e-6)
    assert S.conform_dechirp_guard(p7_ram) is None
    ll = lowlevel.load()
    lowlevel.Plan(ll, planmod.canonical_bytes(p7))

    # 2. Extreme Js=13 two-SS N2 spec (T_seg = 11336 s, n2-cert-047 class): both SS stages resolved on drift lattice
    spec_2ss = {
        "Ns": 16777216, "Js": 13, "spec_chirp": True, "mode": "IB_RAND",
        "L_tree": 8, "G_inc": 1, "L_fdd": 1, "M_tot": 512, "p0": 1e-4,
        "ss_stages": [
            {"M": 384, "gam": 3.5, "r_fd": 1, "r_fdd": 1, "p": 1e-5},
            {"M": 512, "gam": 4.5, "r_fd": 1, "r_fdd": 1, "p": 1e-5},
        ],
        "subcoh_stages": [{"G": 8, "p": 1e-6}, {"G": 64, "p": 1e-6}, {"G": 512, "p": None}],
        "r_zoom": 1.0,
    }
    p13 = S.n2_to_plan(spec_2ss, price_set="paper-M2", budget=1e15, validate=True)
    assert not tb.plan_bank_geom(p13, 1)["anchored"]
    assert not tb.plan_bank_geom(p13, 2)["anchored"]
    assert S.conform_dechirp_guard(p13) is None
    lowlevel.Plan(ll, planmod.canonical_bytes(p13))

    # 3. Js == 1 N2 spec stays fft_seg + fdmt and passes guard
    spec_js1 = dict(spec_js7, Ns=4194304, Js=1, L_tree=5, M_tot=64,
                    ss_stages=[{"M": 64, "gam": 3.0, "r_fd": 1, "r_fdd": 1, "p": 1e-4}],
                    subcoh_stages=[{"G": 8, "p": 1e-5}, {"G": 64, "p": None}])
    p1 = S.n2_to_plan(spec_js1, price_set="paper-M2", budget=1e12, validate=True)
    sp1 = {s["id"]: s for s in p1["spectra"]}[p1["stages"][0]["spectra"]]
    assert sp1["kind"] == "fft_seg"
    assert p1["stages"][0]["combine"]["variant"] == "fdmt"
    assert S.conform_dechirp_guard(p1) is None
    assert not (p1["meta"].get("planfix") or {}).get("uncertified")


def test_n2_dechirp_guard_fails_closed_exact_toys():
    """Mandatory fail-closed de-chirp guard: DECHIRP_SHAPES includes fdmt_subcoh_zoom, eff_cols_fd = coarse.cols.fd
    only for sc_a (sc_R == 0) or fstat_seg, = 1 for fft_seg or fixed-R sc_a; refuses certification on violation."""
    assert "fdmt_subcoh_zoom" in S.DECHIRP_SHAPES
    spec_js7 = {
        "Ns": 12582912, "Js": 7, "spec_chirp": False, "mode": "IB_RAND",
        "L_tree": 9, "G_inc": 1, "L_fdd": 1, "M_tot": 768, "p0": 1e-4,
        "ss_stages": [{"M": 768, "gam": 4.0, "r_fd": 1, "r_fdd": 1, "p": 1e-5}],
        "subcoh_stages": [{"G": 8, "p": 1e-6}, {"G": 64, "p": 1e-6}, {"G": 768, "p": None}],
        "r_zoom": 1.0,
    }
    base = S.n2_to_plan(spec_js7, price_set="paper-M2", budget=1e14, validate=True)
    yc_des = base["meta"]["dechirp_yc"]

    # Toy A: fft_seg with cols.fd=7 still has eff_cols_fd=1 -> yc_exec = 7 * yc_des -> refused!
    t_fft = copy.deepcopy(base)
    sp = {s["id"]: s for s in t_fft["spectra"]}["coarse"]
    sp["kind"] = "fft_seg"
    sp.pop("sc_R", None)
    y_ex, y_d = S.mtf_dechirp_residual(t_fft)
    assert y_ex == pytest.approx(7.0 * yc_des, rel=1e-9) and y_d == pytest.approx(yc_des, rel=1e-12)
    t_fft["meta"].pop("planfix", None)
    why = S.conform_dechirp_guard(t_fft)
    assert why and "de-chirp residual" in why
    assert "de-chirp residual" in t_fft["meta"]["planfix"]["uncertified"]

    # Toy B: sc_a with sc_R > 0 (fixed tap width truncates outer columns) -> eff_cols_fd=1 -> refused!
    t_fixr = copy.deepcopy(base)
    {s["id"]: s for s in t_fixr["spectra"]}["coarse"]["sc_R"] = 2
    assert S.mtf_dechirp_residual(t_fixr)[0] == pytest.approx(7.0 * yc_des, rel=1e-9)
    t_fixr["meta"].pop("planfix", None)
    assert S.conform_dechirp_guard(t_fixr) is not None

    # Toy C: sc_a with sc_R == 0 but too few columns (cols.fd = 3 < 7) -> yc_exec = (7/3)*yc_des -> refused!
    t_few = copy.deepcopy(base)
    {s["id"]: s for s in t_few["spectra"]}["coarse"]["cols"]["fd"] = 3
    assert S.mtf_dechirp_residual(t_few)[0] == pytest.approx((7.0 / 3.0) * yc_des, rel=1e-9)
    t_few["meta"].pop("planfix", None)
    assert S.conform_dechirp_guard(t_few) is not None

    # Toy D: fstat_seg with cols.fd = 7 -> eff_cols_fd = 7 -> yc_exec == yc_des -> accepted!
    t_fs = copy.deepcopy(base)
    sp_fs = {s["id"]: s for s in t_fs["spectra"]}["coarse"]
    sp_fs["kind"] = "fstat_seg"
    sp_fs.pop("sc_R", None)
    assert S.mtf_dechirp_residual(t_fs)[0] == pytest.approx(yc_des, rel=1e-9)
    t_fs["meta"].pop("planfix", None)
    assert S.conform_dechirp_guard(t_fs) is None

    # Toy E: unknown yc on N2 fails closed
    t_unk = copy.deepcopy(base)
    for k in ("dechirp_yc", "Js", "params", "label", "dechirp_cell_fd", "planfix"):
        t_unk["meta"].pop(k, None)
    why_unk = S.conform_dechirp_guard(t_unk)
    assert why_unk and "design yc unknown" in why_unk

    # Toy F: the violating stored form of atlas rows (params.Js=7 and label-only Js=7) fails closed via conform_plan.
    # The atlas holds the re-planned multi-column N2 rows, so the old
    # fft_seg + fdmt form is rebuilt from them; the Fix B rows themselves pass the guard.
    def _as_violating(r):
        p = copy.deepcopy(r["plan"])
        if "dechirp_recert" in r:
            sp = {s["id"]: s for s in p["spectra"]}["coarse"]
            sp["kind"] = "fft_seg"
            sp.pop("cols", None)
            sp.pop("sc_R", None)
            p["stages"][0]["combine"]["variant"] = "fdmt"
        for k in ("planfix", "planfix_conformed", "planfix_geom_conformed"):
            p["meta"].pop(k, None)
        return p

    r_par = _raw_row("n2-cert-055")
    p_par = _as_violating(r_par)
    S.conform_plan(p_par, final_share=True, yc=S.design_yc_from_params(p_par, r_par["params"]))
    assert "de-chirp residual" in p_par["meta"]["planfix"]["uncertified"]

    r_lbl = _raw_row("unify-0626")
    p_lbl = _as_violating(r_lbl)
    p_lbl["meta"]["label"] = r_lbl["label"]
    S.conform_plan(p_lbl, final_share=True)
    assert "de-chirp residual" in p_lbl["meta"]["planfix"]["uncertified"]

    for rid in ("n2-cert-055", "unify-0626"):
        r = _raw_row(rid)
        if "dechirp_recert" in r:
            p_ok = copy.deepcopy(r["plan"])
            for k in ("planfix", "planfix_conformed", "planfix_geom_conformed"):
                p_ok["meta"].pop(k, None)
            p_ok["meta"]["label"] = r["label"]
            S.conform_plan(p_ok, final_share=True, yc=S.design_yc_from_params(p_ok, r.get("params")))
            assert "de-chirp" not in ((p_ok["meta"].get("planfix") or {}).get("uncertified") or "")
