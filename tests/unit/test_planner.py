# SPDX-License-Identifier: GPL-3.0-or-later
"""Planner unit tests: atlas, shape translators, RAM/unit estimators, and multi-shape planner."""
import copy
from pathlib import Path

import pytest

from vernier import cert, plan, planner, planner_atlas, planner_shapes, prices

REF_PRICES_PATH = Path(__file__).resolve().parents[2] / "tests/data/prices/bench_prices_ref.json"


@pytest.fixture(scope="module")
def ref_p_table():
    if not REF_PRICES_PATH.is_file():
        pytest.skip("reference prices file not present")
    return prices.resolve_table(REF_PRICES_PATH)


@pytest.mark.smoke
def test_atlas_loads_and_covers_frontier(atlas_rows):
    # the sc_a antenna 'f' rows (data/frontier_scafix.jsonl) are part of the default atlas the planner loads
    rows = list(atlas_rows) + list(planner_atlas._scafix_rows())
    assert len(rows) >= 1000
    shapes_seen = {r["shape"] for r in rows}
    for req in ("azf_zoom", "fdmt_subcoh_zoom", "mtf", "sc_bcc", "ss_chain", "h", "coherent_prefix"):
        assert req in shapes_seen

    # Spot-validate plans from every shape in the atlas
    for sh in shapes_seen:
        sample = next(r for r in rows if r["shape"] == sh)
        plan.validate(sample["plan"])

    # Verify atlas certified frontier matches the 19-decade reference table of the unified designs within -1 %
    # executed-provider sigma + window antenna factor, atlas regenerated;
    # psi_cells AM law: 1e8 0.3841, 1e9 1.0292, 1e10 2.4357, 1e11 7.8515, 1e12 15.202, 1e13 22.5659,
    # 1e14 28.8383 before
    # joint orientation x offset (off-bin) law: 1e9 1.0291, 1e10 2.358, 1e11 7.8443, 1e12 15.2008,
    # 1e13 22.5611, 1e14 28.8326 before
    ref_decades = {
        8: 0.3832, 9: 0.9749, 10: 2.3476, 11: 7.6093, 12: 14.6838, 13: 21.1184, 14: 26.3965, 15: 36.8615,
        16: 46.2277, 17: 56.7026, 18: 71.9061, 19: 75.3687, 20: 95.91, 21: 113.27, 22: 125.22, 23: 131.74,
        24: 131.74, 25: 131.74, 26: 131.74,
    }
    buds = [10.0 ** k for k in sorted(ref_decades)]
    fc = planner_atlas.frontier_curve(rows, buds, objective="b_incl", certified_only=True)
    for k, entry in zip(sorted(ref_decades), fc):
        assert entry["D"] >= ref_decades[k] * 0.99, f"1e{k}: atlas D={entry['D']} < 0.99 * {ref_decades[k]}"


@pytest.mark.smoke
def test_all_eight_shapes_build_valid_plans_and_units(vernier_lib, builtin_prices):
    from vernier import lowlevel

    v2 = builtin_prices("paper-V2")
    day = planner_shapes.DAY
    configs = [
        ("azf_zoom", [(300.0, 300.0), (1200.0, 1200.0)], 300.0, 0, 0),
        ("fdmt_subcoh_zoom", [(3600.0, 64 * 3600.0), (64 * 3600.0, 64 * 3600.0)], 64 * 3600.0, 0, 0),
        ("mtf", [(4 * 3600.0, 128 * 4 * 3600.0), (10 * day, 120 * day), (120 * day, 120 * day)], 120 * day, 0, 0),
        ("sc_bcc", [(1.5 * day, 36 * day), (9 * day, 60 * day), (60 * day, 60 * day)], 60 * day, 0, 0),
        ("ss_chain", [(3600.0, 16 * 3600.0), (3600.0, 64 * 3600.0)], 64 * 3600.0, 0, 0),
        ("h", [(7200.0, 48 * 7200.0), (24 * 7200.0, 48 * 7200.0), (48 * 7200.0, 48 * 7200.0)], 48 * 7200.0, 0, 0),
        ("coherent_prefix", [(30 * day, 30 * day), (120 * day, 120 * day), (365 * day, 365 * day)], 365 * day, 0, 0),
        ("delta_tracked", [(13.65 * 3600.0, 64 * 13.65 * 3600.0)], 64 * 13.65 * 3600.0, 1, 1),
    ]
    for sh, lad, tr, delta, j_flag in configs:
        p = planner_shapes.build_plan_from_ladder(
            sh, lad, tr, delta=delta, jump_J=j_flag, price_set="paper-V2", budget=1e15,
        )
        plan.validate(p)
        assert plan.uncertifiable_reasons(p) == []
        ram = planner_shapes.estimate_ram_bytes(p)
        assert ram > 0
        est = planner_shapes.estimate_plan_units(p)
        c = prices.cost({"units": est["units"], "fft_calls": est["fft_calls"]}, v2, key="b")
        assert c["missing"] == [], f"{sh} had unpriced units: {c['missing']}"
        assert c["incl"] >= c["excl"] > 0
        # Conformance with C plan decoder
        cp = lowlevel.Plan(vernier_lib, plan.canonical_bytes(p))
        assert cp.sha256 == plan.sha256(p)
        assert cp.n_tiles() >= 1
        del cp


def test_plan_fast_atlas_shapes_and_chain_zone():
    # 1e9: AZF-zoom; 1e10.5 (3.16e10): SS-chain closes the -3.7% deficit of the unified-design table; 1e23: coherent_prefix
    cases = [
        (1e9, ["azf_zoom"], 0.97),        # joint off-bin law: 1.02 before; window antenna factor: 1.18 before
        (10.0 ** 10.5, ["ss_chain"], 3.95),   # re-derived SS-chain rows on main
    ]
    # coherent_prefix at 1e23 must either return a certified cap-free plan or fail closed
    try:
        p23, c23, _ = planner.plan(planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e23, prices="paper-V2",
                                   objective="b_incl", shapes=["coherent_prefix"], sa_steps=3, time_limit_s=5)
        assert not ((p23.get("meta") or {}).get("planfix") or {}).get("uncertified")
        assert float(c23["power"]["D_P"]) > 0
    except RuntimeError as e:
        assert "no feasible certified plan" in str(e)
    for bud, sh, min_d in cases:
        p, c, r = planner.plan(
            planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, bud,
            prices="paper-V2", objective="b_incl", shapes=sh, sa_steps=3, time_limit_s=5,
        )
        plan.validate(p)
        cert.validate(c)
        assert cert.check_against_plan(c, p) == []
        assert r["cost_cert"] <= bud * (1.0 + 1e-9)
        assert r["D_cert"] >= min_d * 0.99


def test_plan_delta_tracked_with_glitch_jump():
    p, c, r = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e14,
        prices="paper-N5", objective="b_incl", shapes=["delta_tracked"],
        knobs={"delta": 2, "J": 1, "wander_q": 1e-16},
        # ~6 s on a free core; the limit only matters under CPU contention, where 5 s cut the knob profiles short
        sa_steps=5, time_limit_s=60, compute_profiles=True,
    )
    plan.validate(p)
    cert.validate(c)
    assert cert.check_against_plan(c, p) == []
    st0 = p["stages"][0]
    assert st0["combine"]["kind"] == "MAXPLUS_TRACK"
    assert st0["wander"]["delta"] == [2, 2]
    assert st0["wander"]["J"] == 1
    term_kinds = {t["kind"] for t in c["size"]["terms"]}
    assert "delta_tracks" in term_kinds
    assert "jump_union" in term_kinds
    assert r["cost_cert"] <= 1e14 * (1.0 + 1e-9)
    assert r["D_cert"] > 1.0
    assert "T_read" in r["knob_profiles"] and "T_0" in r["knob_profiles"]


@pytest.mark.timeout(300)   # > 30 s under make test-full load
@pytest.mark.slow
def test_plan_default_core_s_and_wall_8t_and_b_excl(quick_calibrated_prices):
    # At 1e10, b_excl (no pass charge) achieves deeper search than b_incl
    _, _, r_in = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e10,
        prices="paper-V2", objective="b_incl", shapes=["azf_zoom"], sa_steps=2, time_limit_s=5,
    )
    _, _, r_ex = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e10,
        prices="paper-V2", objective="b_excl", shapes=["azf_zoom"], sa_steps=2, time_limit_s=5,
    )
    assert r_ex["D_cert"] >= r_in["D_cert"]

    # Default objective is measured single-thread wall-clock time (core_s) on a calibrated host table
    local_tab = quick_calibrated_prices
    p, c, r_1t = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 20.0,
        prices=local_tab, shapes=["azf_zoom"], sa_steps=2, time_limit_s=5,
    )
    plan.validate(p)
    cert.validate(c)
    assert cert.check_against_plan(c, p) == []
    assert r_1t["objective"] == "core_s"
    assert r_1t["cost_cert"] <= 20.0 * (1.0 + 1e-9)
    assert r_1t["cost_core_s"] > 0 and r_1t["cost_core_s_norm"] > 0
    assert r_1t["cost_wall_8t_s"] > 0 and r_1t["cost_wall_8t_s"] <= r_1t["cost_core_s"]
    assert r_1t["cost_incl_b"] > r_1t["cost_excl_b"] > 0
    assert "flagged" in r_1t["b_time_consistency"]
    assert r_1t["architecture"]["fingerprint_id"] is not None
    assert r_1t["architecture"]["ref_cpu"] == prices.REFERENCE_CPU

    # Second wall-clock objective: 8-thread wall seconds achieves >= depth for the same wall budget
    p8, c8, r_8t = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 20.0,
        prices=local_tab, objective="wall_8t", shapes=["azf_zoom"], sa_steps=2, time_limit_s=5,
    )
    plan.validate(p8)
    cert.validate(c8)
    assert cert.check_against_plan(c8, p8) == []
    assert r_8t["objective"] == "wall_8t"
    assert r_8t["cost_cert"] <= 20.0 * (1.0 + 1e-9)
    assert r_8t["D_cert"] >= r_1t["D_cert"] - 1e-9


def test_plan_ram_limit_and_custom_box():
    # Impossible RAM limit fails cleanly
    with pytest.raises(RuntimeError):
        planner.plan(
            planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e10,
            prices="paper-V2", objective="b_incl", shapes=["azf_zoom"], max_ram_bytes=1, sa_steps=0, time_limit_s=3,
        )

    # Custom narrow I100-like box (0.1 Hz, 60 days)
    narrow_box = copy.deepcopy(planner_shapes.REF_BOX)
    narrow_box["f"] = [200.0, 200.1]
    narrow_dl = copy.deepcopy(planner_shapes.REF_DATA_LAYOUT)
    t0 = narrow_dl["window_gps"][0]
    narrow_dl["window_gps"] = [t0, t0 + 60.0 * planner_shapes.DAY]
    narrow_dl["T_read"] = 60.0 * planner_shapes.DAY

    p, c, r = planner.plan(
        narrow_box, narrow_dl, 1e12,
        prices="paper-M2", objective="b_incl", shapes=["ss_chain", "delta_tracked"],
        max_ram_bytes=512 * 1024 * 1024, sa_steps=4, time_limit_s=5,
    )
    plan.validate(p)
    cert.validate(c)
    assert cert.check_against_plan(c, p) == []
    assert p["box"]["f"] == [200.0, 200.1]
    assert p["data"]["T_read"] <= 60.0 * planner_shapes.DAY + 1.0
    assert r["ram_bytes"] <= 512 * 1024 * 1024


def test_paper_hi_and_cli_plan(tmp_path):
    _, _, r_v2 = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e10,
        prices="paper-V2", objective="b_incl", shapes=["azf_zoom"], sa_steps=0, time_limit_s=4,
    )
    _, _, r_hi = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e10,
        prices="paper-hi", objective="b_incl", shapes=["azf_zoom"], sa_steps=0, time_limit_s=4,
    )
    assert r_hi["pass_b_per_sample"] == pytest.approx(228.0)
    assert r_hi["D_cert"] <= r_v2["D_cert"] + 1e-9

    p_out = tmp_path / "plan.json"
    c_out = tmp_path / "cert.json"
    r_out = tmp_path / "report.json"
    from vernier import cli
    rc = cli.main([
        "plan", "--budget", "2.0", "--prices", "paper-V2", "--shapes", "azf_zoom",
        "--time-limit", "4", "--out-plan", str(p_out), "--out-cert", str(c_out), "--out-report", str(r_out),
    ])
    assert rc == 0
    assert cli.main(["calibrate", "--quick", "--host", "cliunit"]) == 0
    pdoc = plan.load(p_out)
    cdoc = cert.load(c_out)
    plan.validate(pdoc)
    cert.validate(cdoc)
    assert cert.check_against_plan(cdoc, pdoc) == []

    # Determinism check: identical inputs produce bit-identical plan SHA-256
    p1, _, _ = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e9,
        prices="paper-V2", objective="b_incl", shapes=["azf_zoom"], sa_steps=2, time_limit_s=4, seed=4711,
    )
    p2, _, _ = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e9,
        prices="paper-V2", objective="b_incl", shapes=["azf_zoom"], sa_steps=2, time_limit_s=4, seed=4711,
    )
    assert plan.sha256(p1) == plan.sha256(p2)


def test_wp7_plan_runs_certified_in_wp5_mock(tmp_path, builtin_prices):
    """Executor conformance: planned design + certificate + paper-M2 runs certified in the mock executor."""
    import hashlib
    from vernier import report as reportmod, run as vrun

    box = copy.deepcopy(planner_shapes.REF_BOX)
    box["f"] = [200.0, 200.2]
    dl = copy.deepcopy(planner_shapes.REF_DATA_LAYOUT)
    t0 = dl["window_gps"][0]
    dl["window_gps"] = [t0, t0 + 10.0 * planner_shapes.DAY]
    dl["T_read"] = 10.0 * planner_shapes.DAY
    dl["layout_sha256"] = hashlib.sha256(b"vernier-mock-data/1").hexdigest()

    p, c, _ = planner.plan(
        box, dl, 1e11, prices="paper-M2", objective="b_incl", shapes=["azf_zoom"], sa_steps=2, time_limit_s=4,
    )
    assert c["software"]["abi"] == 4   # ABI 4 certificate format
    assert "survivor_bounds" in c and len(c["survivor_bounds"]) == len(p["stages"])
    p["prep"]["tile"]["df_hz"] = 0.1
    c["plan_sha256"] = plan.sha256(p)

    res = vrun.run(
        p, data=None, certificate=c, nthreads=1, processes=1,
        out_dir=tmp_path / "run_out", price_table=builtin_prices("paper-M2"), mock=True,
    )
    reportmod.validate(res.report)
    assert res.report["status"] == "certified"
    assert res.report["cost"]["b_incl"] > res.report["cost"]["b_excl"] > 0


def test_plan_translation_fidelity_i10_contraction_zoom_and_refinement(vernier_lib, atlas_by_id):
    """Lever 1 regressions: I10 compatibility, A3* Lemma F3 integer f-stride contraction,
    azf/ss_chain T_read >= T_sft and zoom tile width, coherent_prefix stage 0, and N2/N3 refinement stages."""
    from vernier import lowlevel, planner_adapters

    ll = vernier_lib

    # 1. N4 SC-BCC with independent coarse segment h_ss_d and small mu: integer f-stride + I10 decode
    n4_params = {
        "Tp_d": 365.0, "nseg": 160, "k0_ss": 0, "shared_ss": False, "h_ss_d": 9.528,
        "stages": [
            {"G": 38, "m": 1, "mu": 0.1767, "p": 1.1e-4},
            {"G": 13, "m": 12, "mu": 0.1796, "p": 1.0e-6},
            {"G": 4, "m": 40, "mu": 0.231, "p": 3.7e-9},
            {"G": 1, "m": 160, "mu": 0.042, "p": None},
        ],
    }
    p_n4 = planner_shapes.n4_to_plan(n4_params, price_set="paper-M2", budget=1e22)
    plan.validate(p_n4)
    st0_b = p_n4["stages"][0]["bank"]
    assert st0_b["kind"] == "a3star"
    assert st0_b.get("f_stride_q0", 0) >= 1
    assert 0.0 < st0_b.get("contraction", 0.0) <= 1.0
    assert p_n4["stages"][0]["T"] == pytest.approx(9.528 * planner_shapes.DAY, rel=1e-4)
    cp_n4 = lowlevel.Plan(ll, plan.canonical_bytes(p_n4))
    # Verify realised bank has exact integer f-step in provider bins
    st0 = cp_n4.stage(0)
    sp0 = cp_n4.spectra(st0.spectra)
    box = ll.ffi.new("vn_box *", cp_n4.box())
    tile = ll.ffi.new("vn_tile_geom *")
    ll.check(ll.lib.vn_plan_tile(cp_n4.ptr, ll.ffi.NULL, cp_n4.n_tiles() // 2, tile), "tile")
    rng = ll.ffi.new("vn_rng_stream *", ll.lib.vn_rng_stream_make(4711, 0, 0xFFFFFFFF, 0, 0))
    bank = ll.ffi.new("vn_bank_tile *")
    ll.check(ll.lib.vn_bank_realise(ll.ffi.new("vn_stage_spec *", st0), box, tile, rng, bank), "realise")
    f_step_bins = 2.0 * bank.gen[0][0] * sp0.P * sp0.T_seg
    assert f_step_bins == pytest.approx(float(st0_b["f_stride_q0"]), rel=1e-9)

    # 2. AZF zoom: T_read >= T_sft, stage 0 is NOT zoom, tile df_hz is narrow (<= 10 Hz)
    p_azf = planner_shapes.build_plan_from_ladder(
        "azf_zoom", [(708.4973, 708.4973), (2833.9892, 2833.9892)], 708.497297,
        price_set="paper-M2", budget=1e9,
    )
    assert p_azf["data"]["T_read"] >= p_azf["data"]["T_sft"]
    assert p_azf["prep"]["merge_detectors"] is False
    assert p_azf["stages"][0]["combine"]["kind"] == "INCOH_DIRECT"
    assert p_azf["stages"][1]["combine"]["kind"] == "COH_DIRECT"
    assert p_azf["prep"]["tile"]["df_hz"] <= 10.0
    lowlevel.Plan(ll, plan.canonical_bytes(p_azf))

    # 3. SS-chain with rounded ladder L slightly > T_read: must NOT flip to zoom
    p_ss = planner_shapes.build_plan_from_ladder(
        "ss_chain", [(2834.0, 22672.0), (2834.0, 22672.0)], 22671.9135,
        price_set="paper-M2", budget=3e10,
    )
    assert p_ss["prep"]["merge_detectors"] is False
    assert all(sp["kind"] != "zoom" for sp in p_ss["spectra"])
    assert p_ss["stages"][0]["combine"]["kind"] == "INCOH_DIRECT"
    assert p_ss["stages"][1]["combine"]["kind"] == "INCOH_DIRECT"
    lowlevel.Plan(ll, plan.canonical_bytes(p_ss))

    # 4. Coherent prefix (family C): stage 0 is coherent COH_SEGCOMB (N=1) and passes I10
    p_cp = planner_shapes.build_plan_from_ladder(
        "coherent_prefix",
        [(606461.5385, 7884000.0), (7884000.0, 7884000.0), (15768000.0, 15768000.0), (31536000.0, 31536000.0)],
        31536000.0, mu_stages=[0.02, 0.02, 0.02, 0.02], price_set="paper-M2", budget=1e25,
    )
    assert p_cp["prep"]["merge_detectors"] is True
    assert p_cp["stages"][0]["N"] == 1
    assert p_cp["stages"][0]["combine"]["kind"] == "COH_SEGCOMB"
    lowlevel.Plan(ll, plan.canonical_bytes(p_cp))

    # 5. N2/N3 refinement stages at ms == M0 / mf == M0 are preserved and pass I10
    n2_spec = {
        "Ns": 8388608, "Js": 3, "spec_chirp": True, "mode": "IB_RAND",
        "L_tree": 6, "G_inc": 1, "L_fdd": 1, "M_tot": 64, "p0": 0.005,
        "ss_stages": [{"M": 64, "gam": 5.5, "r_fd": 1, "r_fdd": 1, "p": 0.0004}],
        "subcoh_stages": [{"G": 8, "P_f": 6.0, "use_xfft": True, "p": 2e-6}, {"G": 64, "P_f": 6.0, "use_xfft": True, "p": 1e-5}],
        "r_zoom": 3.0, "R_extra": 0,
    }
    p_n2 = planner_shapes.n2_to_plan(n2_spec, price_set="paper-M2", budget=1e12)
    assert p_n2["stages"][1]["combine"]["variant"] == "child_batch"
    lowlevel.Plan(ll, plan.canonical_bytes(p_n2))

    # 5b. N3 MTF translation: fex Mf interpolates M0..M_max_fft (deduped), sorted sfs/Gfs, tree.Ms = M_s
    n3_params = {
        "m0": 25, "r0": 1, "L_tree": 9, "G_inc": 1, "S_sub": 2, "M_s": 1, "Ps": 8,
        "T_d": 268.7041602, "nseg": 12288, "p0": 1.2e-4,
        "fex": [{"Mf": 1.0, "g": 3, "p": 4.2e-9}, {"Mf": 1.0, "g": 2, "p": 1.9e-9}],
        "st": [
            {"sf": 1.0, "Gf": 0.018, "g": 4, "p": 1.5e-15},
            {"sf": 0.8, "Gf": 0.0018, "g": 2, "p": 4.0e-7},
            {"sf": 1.0, "Gf": 0.0023, "g": 4, "p": 1.2e-17},
            {"sf": 1.0, "Gf": 0.0, "g": 4, "p": None},
        ],
    }
    with planner_shapes.mtf_geom_set("plan"):   # synthetic params without the family keys; the old generic translation
        p_n3 = planner_shapes.n3_to_plan(n3_params, price_set="paper-M2", budget=1e16)
    plan.validate(p_n3)
    assert p_n3["stages"][0]["combine"]["tree"]["Ms"] == 1
    assert p_n3["stages"][1]["N"] == 1024
    assert p_n3["stages"][2]["combine"]["kind"] == "COH_SEGCOMB"
    specs_n3 = {s["id"]: s for s in p_n3["spectra"]}
    assert specs_n3["coarse"]["P"] == 4 and specs_n3["fine"]["P"] == 8
    lowlevel.Plan(ll, plan.canonical_bytes(p_n3))

    # 6. Atlas row delegation preserves params for sc_bcc and mtf and passes I10
    for aid in ("u2-phase1-0086", "n4-cert-061", "u2-phase2-0346", "unify-0538"):
        r = atlas_by_id.get(aid)
        if r is None:
            continue
        ad = planner_adapters.AtlasShapeAdapter(r["shape"])
        pdoc, _, _, _, _ = ad._plan_from_row(
            copy.deepcopy(r), planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT,
            "paper-M2", "b_incl", r["C_incl"], validate=True,
        )
        lowlevel.Plan(ll, plan.canonical_bytes(pdoc))


# ---- P2 / P5 wall-clock planning (split into independent parallelizable tests) --------------------------------------
@pytest.mark.timeout(300)   # > 30 s under make test-full load
@pytest.mark.slow
def test_p2_p5_wall_clock_planning_budgets(ref_p_table):
    """Lever 2/3: planner with P2 shape-resolved kernel prices finds feasible certified plans across budgets."""
    prev_d = 0.0
    for bud_s in (10.0, 2000.0, 1.0e10):
        p, c, r = planner.plan(
            planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, bud_s,
            prices=ref_p_table, objective="core_s", sa_steps=0, time_limit_s=6,
        )
        plan.validate(p)
        cert.validate(c)
        assert cert.check_against_plan(c, p) == []
        assert r["pricing_mode"] in ("kernels", "kernels+rows")     # price_rows default on: SC-BCC picks carry rows
        assert r["cost_cert"] <= bud_s * (1.0 + 1e-9)
        assert r["D_cert"] >= prev_d - 1e-6
        prev_d = r["D_cert"]


def test_p2_p5_wall_tile_width_polish_and_n2_coh_step(ref_p_table, vernier_lib):
    """EXACT tile-width polish picks cache-friendly df_hz < 50 Hz; N2 coherent stages get metric-matched step & win."""
    from vernier import lowlevel

    p_wide, c_wide, _ = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e10,
        prices="paper-M2", objective="b_incl", shapes=["azf_zoom"], sa_steps=0, time_limit_s=5,
    )
    assert p_wide["prep"]["tile"]["df_hz"] <= 20.0
    p_wide["prep"]["tile"]["df_hz"] = 1480.0
    p_wide["prep"]["dechirp"] = "none"
    c_wide["plan_sha256"] = plan.sha256(p_wide)
    p_opt, c_opt = planner._optimize_wall_tile_width(p_wide, c_wide, ref_p_table, "core_s")
    assert p_opt["prep"]["tile"]["df_hz"] <= 50.0
    assert cert.check_against_plan(c_opt, p_opt) == []

    p_n2, _, _ = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e12,
        prices="paper-M2", objective="b_incl", shapes=["fdmt_subcoh_zoom"], sa_steps=0, time_limit_s=6,
    )
    coh_st = [st for st in p_n2["stages"] if st["combine"]["kind"] in ("COH_SEGCOMB", "COH_DIRECT")]
    assert any(st["bank"].get("step", [0, 0, 1])[2] == 0.0 for st in coh_st)
    p_lin = planner_shapes.build_plan_from_ladder(
        "fdmt_subcoh_zoom", [(5668.0, 362752.0), (45344.0, 362752.0), (362752.0, 362752.0)], 362752.0,
        price_set="paper-M2", objective="b_incl", budget=1e12,
    )
    assert p_lin["stages"][1]["bank"]["step"][2] == 0.0
    assert p_lin["stages"][2]["bank"]["win"][1] >= 3
    lowlevel.Plan(vernier_lib, plan.canonical_bytes(p_n2))
    lowlevel.Plan(vernier_lib, plan.canonical_bytes(p_lin))


@pytest.mark.timeout(300)   # > 30 s under make test-full load
@pytest.mark.slow
def test_p2_p5_ram_fit_and_monotone(ref_p_table, vernier_lib):
    """EXACT RAM-fit tile narrowing under 1 GiB cap and monotone depth across budgets (rectangle box: the band check
    below compares the middle tile with the planner's read band, which is the top tile's for per-tile boxes)."""
    from vernier import lowlevel

    _, _, r_ram1 = planner.plan(
        planner_shapes.ATLAS_BOX, planner_shapes.REF_DATA_LAYOUT, 1.0e6,
        prices=ref_p_table, objective="core_s", max_ram_bytes=1 << 30, sa_steps=0, time_limit_s=8,
    )
    p_ram, c_ram, r_ram = planner.plan(
        planner_shapes.ATLAS_BOX, planner_shapes.REF_DATA_LAYOUT, 5.0e6,
        prices=ref_p_table, objective="core_s", max_ram_bytes=1 << 30, sa_steps=0, time_limit_s=8,
    )
    assert r_ram1["ram_bytes"] <= (1 << 30) and r_ram["ram_bytes"] <= (1 << 30)
    assert r_ram["D_cert"] >= r_ram1["D_cert"] - 1e-6
    assert r_ram["D_cert"] >= 29.5   # antenna-capture factor of per-detector power stages: 29.78 (was >= 35)
    assert p_ram["prep"]["tile"]["df_hz"] < 2.0 or p_ram["prep"]["tile"].get("dfd") is not None
    assert cert.check_against_plan(c_ram, p_ram) == []
    cp_ram = lowlevel.Plan(vernier_lib, plan.canonical_bytes(p_ram))
    tc_ram = planner_shapes._tile_band_components(p_ram)
    assert cp_ram.tile(cp_ram.n_tiles() // 2)["band_hz"] == pytest.approx(tc_ram["read_bw"], rel=1e-4)


@pytest.mark.timeout(300)   # > 30 s under make test-full load
@pytest.mark.slow
def test_p2_p5_wall_8t_and_delta_tracked(ref_p_table):
    """wall_8t and delta_tracked (MAXPLUS_TRACK) under P2 kernel prices."""
    p_8t, c_8t, r_8t = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 50.0,
        prices=ref_p_table, objective="wall_8t", sa_steps=0, time_limit_s=6,
    )
    assert r_8t["cost_cert"] <= 50.0 * (1.0 + 1e-9)
    assert r_8t["ram_bytes"] == planner_shapes.estimate_ram_bytes(p_8t)
    assert cert.check_against_plan(c_8t, p_8t) == []

    p_d, c_d, r_d = planner.plan(
        planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 5000.0,
        prices=ref_p_table, objective="core_s", shapes=["delta_tracked"], knobs={"delta": 1}, sa_steps=2, time_limit_s=6,
    )
    assert r_d["shape"] == "delta_tracked"
    assert r_d["cost_cert"] <= 5000.0 * (1.0 + 1e-9)
    assert cert.check_against_plan(c_d, p_d) == []


def test_p2_p5_sc_bcc_fd_tiling_sa_ridge_and_tree_invariants(vernier_lib, atlas_rows):
    """Deep sc_bcc fd-tiling under 4 GiB, soft-ridge SA objective, full-span sc_bcc, and INCOH_TREE invariants."""
    from vernier import lowlevel, planner_sa, twins as _twins

    p_bcc, _, _ = planner.plan(
        planner_shapes.ATLAS_BOX, planner_shapes.REF_DATA_LAYOUT, 1e20,
        prices="paper-M2", objective="b_incl", shapes=["sc_bcc"], sa_steps=0, time_limit_s=6,
    )
    orig_cfd = int(p_bcc["spectra"][0]["cols"]["fd"])
    ram_bcc = planner_shapes.fit_tile_to_ram(p_bcc, 4 * (1 << 30))
    tc_bcc = planner_shapes._tile_band_components(p_bcc)
    assert ram_bcc <= 4 * (1 << 30)
    assert tc_bcc["n_fd"] >= 2
    assert int(p_bcc["spectra"][0]["cols"]["fd"]) * tc_bcc["n_fd"] >= orig_cfd
    cp_bcc = lowlevel.Plan(vernier_lib, plan.canonical_bytes(p_bcc))
    assert cp_bcc.tile(cp_bcc.n_tiles() // 2)["band_hz"] == pytest.approx(tc_bcc["read_bw"], rel=1e-4)

    # Soft-ridge SA objective smoothly penalizes slight (<=1.5x) over-budget moves without a hard cliff
    o_feas, _ = planner_sa._sa_objective({"feas": True, "ram_ok": True, "D": 60.0, "D_cal": 60.0, "cost": 100.0}, None, 100.0)
    o_near, _ = planner_sa._sa_objective({"feas": False, "ram_ok": True, "D": -0.02, "D_cal": 60.5, "cost": 105.0}, None, 100.0)
    o_far, _ = planner_sa._sa_objective({"feas": False, "ram_ok": True, "D": -0.3, "D_cal": 0.0, "cost": 200.0}, None, 100.0)
    assert o_near < o_feas and o_near > o_feas - 3.0 and o_near > o_far

    # Full-span sc_bcc (N == floor(T_read/T)) emits select="all" so twins.ladder_model avoids dt=1 rounding IndexError
    p_b22 = planner_shapes.build_plan_from_ladder(
        "sc_bcc",
        [(823226.0537374894, 31282590.0420246), (2469678.161212468, 29636137.9345496),
         (7820647.510506149, 31282590.0420246), (31488396.55545897, 31488396.55545897)],
        31536000.0, budget=1e22, T_fine_target=205806.51343437235,
    )
    sp_coarse = next(sp for sp in p_b22["spectra"] if sp["id"] == "coarse")
    assert sp_coarse["segments"]["select"] == "all"
    p_b22_m = copy.deepcopy(p_b22)
    p_b22_m["box"]["f"] = [20.0, 22.0]
    p_b22_m["meta"].pop("model", None)
    assert _twins.ladder_model(p_b22_m).stages[0].K > 0

    # INCOH_TREE invariant (src/combine/incoh_tree.c:1104-1119): 0 <= L <= 15, (1<<L)*G_inc >= N, (Ms == 0 or L >= 2)
    p_n20 = planner_shapes.build_plan_from_ladder(
        "fdmt_subcoh_zoom", [(2125.49, 42509.84), (42509.84, 42509.84)], 42509.84, budget=1e10, G_inc=1,
    )
    tr20 = p_n20["stages"][0]["combine"]["tree"]
    assert p_n20["stages"][0]["N"] == 20 and tr20["L"] == 5 and (1 << tr20["L"]) * tr20["G_inc"] >= 20
    for r in atlas_rows:
        for st in r["plan"]["stages"]:
            if st["combine"]["kind"] == "INCOH_TREE":
                tr = st["combine"]["tree"]
                assert 0 <= tr["L"] <= 15
                assert (1 << tr["L"]) * tr["G_inc"] >= st["N"], f"{r['id']}: M_seg < N"
                assert tr["Ms"] == 0 or tr["L"] >= 2


@pytest.mark.timeout(300)   # > 30 s under make test-full load
@pytest.mark.slow
def test_p2_p5_high_budget_cohpref_and_mtf_label_audit(ref_p_table, atlas_rows, builtin_prices):
    """Unified-design (unify-*) label parser + MTF atlas undercount check + high-budget coherent_prefix planning."""
    parsed = planner_atlas._parse_unify_label(
        "MTF: MC-FDMT CS(R=3) h0 0.262d L_tr 8 G_inc 1 S_sub 2 p 5.2e-04 > [p 2.4e-06] | fine Ps 8", "mtf",
    )
    assert parsed["P_spec"] == 4 and parsed["P_fine_spec"] == 8
    assert parsed["L_tree"] == 8 and parsed["G_inc"] == 1 and parsed["tree_Ms"] == 3
    assert parsed["p_stages"] == [5.2e-4, 2.4e-6]

    tbl_v2 = builtin_prices("paper-V2")
    for r in atlas_rows:
        if r.get("certified") and r["shape"] == "mtf" and r.get("C_incl", 0) > 0:
            bt = prices.plan_wall_cost(r["plan"], tbl_v2, objective="b_incl", pick_variants=False, best_exact=False)["b_incl"]
            assert bt / float(r["C_incl"]) >= 0.45, f"{r['id']} undercounted: {bt / float(r['C_incl']):.3f}"

    p_hi, c_hi, _ = planner.plan(
        planner_shapes.ATLAS_BOX, planner_shapes.REF_DATA_LAYOUT, 1.5e14,   # rectangle: box-independent check, runtime
        prices=ref_p_table, objective="core_s", sa_steps=0, time_limit_s=8,
    )
    b_hi = float(prices.plan_wall_cost(p_hi, tbl_v2, objective="b_incl", pick_variants=False, best_exact=False)["b_incl"])
    assert b_hi >= 0.45 * float(c_hi["cost"]["E0_b_incl"])


def test_fc1_rows_do_not_drop_the_shape(ref_p_table):
    """A certified=True atlas row that fail-closed intermediate-q checks refuse (label-only fdmt row) must not
    be the shape's single certification candidate: at b_incl 4e13 the fdmt_subcoh_zoom shape stays (n2-cert-074,
    D_cert 26.53) instead of falling back to ss_chain (24.77).  Under the joint off-bin law n2-cert-074 is 24.89 and an mtf
    row now wins at this budget; the check is that the planner does not fall back below the fdmt row."""
    p, c, r = planner.plan(planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 4e13, prices=ref_p_table,
                           objective="b_incl", sa_steps=0, time_limit_s=12)
    assert cert.check_against_plan(c, p) == []
    assert p["meta"].get("shape") in ("fdmt_subcoh_zoom", "mtf") and r["D_cert"] >= 24.88


def test_default_reference_ram_limit(monkeypatch):
    """plan() without max_ram_bytes uses the 59 GiB reference RAM (or VERNIER_PLAN_MAX_RAM_GB), so a
    high-budget plan fits it (565 TB at 1e21 b_incl without a limit); an explicit None means no limit."""
    monkeypatch.delenv("VERNIER_PLAN_MAX_RAM_GB", raising=False)
    assert planner.default_max_ram_bytes() == planner.REF_RAM_BYTES == 59 * (1 << 30)
    monkeypatch.setenv("VERNIER_PLAN_MAX_RAM_GB", "none")
    assert planner.default_max_ram_bytes() is None
    monkeypatch.setenv("VERNIER_PLAN_MAX_RAM_GB", "8")
    assert planner.default_max_ram_bytes() == 8 * (1 << 30)
    monkeypatch.delenv("VERNIER_PLAN_MAX_RAM_GB")
    p, c, r = planner.plan(planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, 1e21, prices="paper-V2",
                           objective="b_incl", sa_steps=0, time_limit_s=20)
    assert r["max_ram_bytes"] == planner.REF_RAM_BYTES
    assert planner_shapes.estimate_ram_bytes(p) <= planner.REF_RAM_BYTES
    assert cert.check_against_plan(c, p) == []


def test_fit_tile_to_ram_fd_tiling_beyond_256():
    """fit_tile_to_ram searches fd / fdd splits up to 4096 x 64 cells, so the D = 134.44 sc_bcc
    design smb-b2300_It_3Ct_dopt fits the 59 GiB reference RAM (with the old 256 cap it reverted to ~2e5 GiB); the fitted
    plan is still checked against the limit, so a cap it cannot meet stays infeasible (fail-closed)."""
    import json
    from vernier import planner_adapters, planner_atlas
    atlas = planner_atlas.default_atlas_path()
    row = next(json.loads(l) for l in atlas.open() if '"smb-b2300_It_3Ct_dopt"' in l)
    row = dict(row, certified=True)
    ad = planner_adapters.AtlasShapeAdapter(row["shape"])
    tab = prices.resolve_table("paper-V2")

    def ev_at(gib):
        return ad.evaluate({"atlas_row": row}, 1e40, planner_shapes.REF_BOX, planner_shapes.REF_DATA_LAYOUT, tab,
                           objective="b_incl", alpha=0.01, p_det=0.9, max_ram_bytes=int(gib * (1 << 30)))

    ev = ev_at(59)
    assert ev["feas"] and ev["ram_ok"]
    p = ev["plan"]
    assert planner_shapes.estimate_ram_bytes(p) <= 59 * (1 << 30)
    assert planner_shapes._tile_band_components(p)["n_fd"] > 256
    tight = ev_at(1)
    assert not tight["feas"] and not tight["ram_ok"]

    # the split is the cheapest predicted one, not the largest n_fd: no more tiles than the n_fd = 4096 split
    # than the naive 2.13e9-tile split, and the same fitted search with every n_fd forced to 4096 is not cheaper
    n_pick = planner_shapes._tile_band_components(p)["n_tiles"]
    assert n_pick <= 2.2e9
    q0 = copy.deepcopy(p)
    c_pick = planner_shapes._tiling_cost_s(q0)
    old_n = planner_shapes.TILE_SEARCH_N_FD
    try:
        planner_shapes.TILE_SEARCH_N_FD = (4096,)
        q1 = ev_at(59)["plan"]
    finally:
        planner_shapes.TILE_SEARCH_N_FD = old_n
    assert planner_shapes._tiling_cost_s(q1) >= c_pick * (1.0 - 1e-9)

    # Working-set penalty makes fine n_fdd / L3-resident tilings beat DRAM-spilling wide-df splits
    q_wide = copy.deepcopy(p)
    q_wide["prep"]["tile"]["df_hz"] = 0.08
    assert planner_shapes._tiling_cost_s(q_wide) > c_pick
