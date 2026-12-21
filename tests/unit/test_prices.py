# SPDX-License-Identifier: GPL-3.0-or-later
"""Price table unit tests: shipped paper price tables, drift check, fpcount, and calibrate."""
import copy
import json
import math
import os
from pathlib import Path

import pytest

from vernier import prices

GW_ROOT = Path(os.environ.get("VERNIER_EXTERNAL_ROOT", "benchmark/external"))


def test_shipped_paper_tables_valid_and_complete():
    listed = prices.list_tables()
    for name in ("paper-V2", "paper-M2", "paper-N5", "paper-hi"):
        assert name in listed
        tab = prices.load_builtin(name)
        prices.check_table(tab)
        assert tab["kind"] == "paper"
        assert "pass_sample" in tab["units"]
        # Every search unit in units.json must be priced
        cats = prices.categories()
        for uname, cat in cats.items():
            if cat == "search":
                assert uname in tab["units"], f"{name} missing search unit {uname}"
                assert tab["units"][uname]["b"] > 0
        # Every FFT class r * 2^m must have a positive rate
        for r in prices.FFT_RADICES:
            for m in (0, 10, 16, 18, 19, 20, 24, 30, 36, 39):
                rate = prices.fft_rate(tab, r << m, key="b")
                assert rate is not None and rate > 0


def test_paper_table_key_numbers():
    v2 = prices.load_builtin("paper-V2")
    m2 = prices.load_builtin("paper-M2")
    n5 = prices.load_builtin("paper-N5")
    hi = prices.load_builtin("paper-hi")

    assert v2["units"]["pass_sample"]["b"] == pytest.approx(202.0)
    assert m2["units"]["pass_sample"]["b"] == pytest.approx(202.0)
    assert n5["units"]["pass_sample"]["b"] == pytest.approx(202.0)
    assert hi["units"]["pass_sample"]["b"] == pytest.approx(228.0)

    # 2^18 -> 2^19 FFT jump captured in paper-V2
    assert prices.fft_rate(v2, 1 << 18) == pytest.approx(4.57)
    assert prices.fft_rate(v2, 1 << 19) == pytest.approx(8.32)
    assert prices.fft_rate(v2, 1 << 24) == pytest.approx(7.72)
    assert prices.fft_rate(v2, 3 << 20) == pytest.approx(math.sqrt(7.72 * 8.29), rel=1e-5)

    # N5 AVX2 sum_term and tree_node cheaper than M2/V2 scalar-conservative inc
    assert n5["units"]["sum_term"]["b"] < m2["units"]["sum_term"]["b"]
    assert n5["units"]["tree_node"]["b"] < m2["units"]["tree_node"]["b"]
    # paper-hi dominates central tables
    assert hi["units"]["sum_term"]["b"] > m2["units"]["sum_term"]["b"]
    assert prices.fft_rate(hi, 1 << 20) > prices.fft_rate(v2, 1 << 20)


def test_wp6_family_paper_tables():
    from importlib import resources
    listed = prices.list_tables()
    for name in prices.FAMILY_TABLES:
        assert name in listed
        tab = prices.load_builtin(name)
        prices.check_table(tab)
        assert tab["kind"] == "paper"
        # Also readable via importlib.resources
        raw = json.loads((resources.files("vernier") / "data" / "prices" / f"{name}.json").read_text())
        assert raw["name"] == name
    r2 = prices.load_builtin("paper-R2")
    assert r2["units"]["pass_sample"]["b"] == pytest.approx(1.0)
    assert r2["units"]["sum_term"]["b"] == pytest.approx(1.0)
    assert r2["units"]["child"]["b"] == pytest.approx(1.0)
    r5 = prices.load_builtin("paper-R5")
    assert set(r5["units"]) == {"pass_sample", "demod_sample", "segcomb_flop", "child_term"}
    m2n4 = prices.load_builtin("paper-M2-n4")
    assert m2n4["units"]["pass_sample"]["b"] == pytest.approx(1.0)
    assert m2n4["units"]["sum_term"]["b"] == pytest.approx(4.172289539329696, rel=1e-9)
    assert prices.fft_rate(m2n4, 3 << 30) == pytest.approx(12.619516871390013, rel=1e-9)


def test_fft_class_roundtrip_and_nearest():
    for r in prices.FFT_RADICES:
        for m in (0, 5, 18, 19, 25, 39):
            n = r << m
            cls = prices.fft_class_index(n)
            assert prices.fft_class_size(cls) == n
    with pytest.raises(ValueError):
        prices.fft_class_index(7 * 1024)
    assert prices.nearest_fft_size(1000) == 1024
    assert prices.nearest_fft_size(3000) == 3 * 1024


@pytest.mark.external_data
@pytest.mark.skipif(not (GW_ROOT / "m2/measurements_m2.json").is_file(),
                    reason="external M2 calibration data not present")
def test_paper_m2_and_hi_match_measurements_m2():
    m2_ref = json.loads((GW_ROOT / "m2/measurements_m2.json").read_text())["price_sets"]
    for name, ref_key in (("paper-M2", "M2"), ("paper-hi", "M2_hi")):
        tab = prices.load_builtin(name)
        ref = m2_ref[ref_key]
        for k, v in ref["fft"].items():
            N = (3 << 36) if k == "3*2^36" else (1 << int(k.split("^")[1]))
            assert prices.fft_rate(tab, N) == pytest.approx(v, rel=1e-6)


def test_drift_check():
    v2 = prices.load_builtin("paper-V2")
    res = prices.check_drift(v2, v2, key="b", tol=0.10)
    assert res["ok"] and res["max_rel_diff"] == 0.0

    drifted = copy.deepcopy(v2)
    drifted["units"]["sum_term"]["b"] *= 1.15
    res2 = prices.check_drift(drifted, v2, key="b", tol=0.10)
    assert not res2["ok"]
    assert any(v["name"] == "sum_term" for v in res2["violations"])


def test_classify_x86_fp():
    assert prices.classify_x86_fp("vfmadd231ps", "%ymm0,%ymm1,%ymm2") == ("fma", 16, "ps")
    assert prices.classify_x86_fp("vaddpd", "%ymm0,%ymm1,%ymm2") == ("arith", 4, "pd")
    assert prices.classify_x86_fp("mulss", "%xmm0,%xmm1") == ("arith", 1, "ss")
    assert prices.classify_x86_fp("movq", "%rax,%rbx") is None


def test_fpcount_callgrind_parser(tmp_path):
    cg = tmp_path / "sample.cg"
    cg.write_text(
        "events: Ir\n"
        "ob=(1) /nonexistent/obj\n"
        "fn=(1) kernel\n"
        "0x1000 500\n"
        "+4 300\n"
        "* 200\n"
        "calls=1 0x2000\n"
        "0x1004 999\n"
    )
    res = prices.fpcount_callgrind(cg)
    assert res["Ir"] == 1000
    assert res["unresolved_Ir"] == 1000
    assert res["b"] == 1000


def test_calibrate_quick(tmp_path):
    out_json = tmp_path / "local_prices.json"
    wisdom = tmp_path / "fftw.wisdom"
    state_json = tmp_path / "session_fp.json"
    tab, sess = prices.calibrate(
        host_tag="testhost", quick=True, out_path=out_json, wisdom_path=wisdom,
        session_state_path=state_json, return_session=True,
    )
    prices.check_table(tab)
    assert tab["kind"] == "local"
    fp_id = sess["fingerprint"]["fingerprint_id"]
    assert tab["name"].startswith(f"local-testhost-{fp_id}-")
    assert f"fp={fp_id}" in tab["host"]
    assert "ref_cpu=AMD EPYC 7B12" in tab["source"]
    assert sess["reference_score"] > 0
    assert sess["cpu_changed"] is False
    assert "pass_sample" not in tab["units"]
    for u in prices.PASS_BREAKDOWN:
        assert tab["units"][u]["ns"] > 0
        assert tab["units"][u]["b"] > 0
    assert out_json.is_file()
    loaded = prices.load_table(out_json)
    meta = prices.table_metadata(loaded)
    assert meta["fingerprint_id"] == fp_id
    assert meta["ref_cpu"] == prices.REFERENCE_CPU
    assert meta["ref_score"] == pytest.approx(sess["reference_score"], rel=1e-5)
    assert meta["scale8"] >= 1.0

    # Cost calculation with local table in ns and b has no missing units
    counted = {
        "units": {u: 100 for u, cat in prices.categories().items() if cat in ("search", "pass")},
        "fft_calls": {str(prices.fft_class_index(4096)): 4, str(prices.fft_class_index(3 * 4096)): 2},
    }
    c = prices.cost(counted, tab, key="ns")
    assert c["missing"] == []
    assert c["pass"] > 0 and c["excl"] > 0 and c["incl"] == pytest.approx(c["pass"] + c["excl"])
    wc = prices.wall_cost(counted, tab)
    assert wc["missing"] == []
    assert wc["core_s_raw"] > 0 and wc["core_s_norm"] == pytest.approx(wc["core_s_raw"] * meta["ref_score"])
    assert wc["wall_8t_s_raw"] == pytest.approx(wc["core_s_raw"] / meta["scale8"])
    assert wc["b_incl"] > wc["b_excl"] > 0

    # CLI entry point round-trip (calibrate + --benchmark-only)
    out_cli = tmp_path / "cli_prices.json"
    rc = prices.cli_calibrate(["--host", "clitest", "--quick", "--out", str(out_cli), "--session-state", str(state_json)])
    assert rc == 0
    assert out_cli.is_file()
    prices.load_table(out_cli)
    assert prices.cli_calibrate(["--benchmark-only", "--quick", "--session-state", str(state_json)]) == 0


def test_fingerprint_cpu_change_and_b_time_consistency(tmp_path):
    fp = prices.machine_fingerprint()
    assert fp["cpu_model"] and fp["cores"] >= 1 and fp["memory_bytes"] > 0
    assert len(fp["fingerprint_id"]) == 12
    assert prices.compare_fingerprints(fp, fp)["changed"] is False

    # Simulate a host restart onto a different CPU architecture
    other = dict(fp, cpu_model="Intel(R) Xeon(R) CPU @ 2.20GHz", cores=2, avx512=not fp["avx512"])
    cmp_res = prices.compare_fingerprints(fp, other)
    assert cmp_res["changed"] is True
    assert any("cpu_model" in r for r in cmp_res["reasons"])

    # Session restart check flags a changed CPU recorded in state file
    state_path = tmp_path / "restart_state.json"
    state_path.write_text(json.dumps({"fingerprint": other}))
    rec = prices.session_start_check(state_path=state_path, quick=True)
    assert rec["cpu_changed"] is True
    assert rec["benchmark"]["avx2_sliding_sum"]["ns_per_term"] > 0
    assert rec["benchmark"]["membw_copy"]["gb_per_s"] > 0
    assert rec["reference_cpu"] == "AMD EPYC 7B12"
    assert rec["reference_score"] > 0

    # Normalisation helper reports both raw and normalised seconds
    nm = prices.normalise_time_s(10.0, 1.25)
    assert nm["raw_s"] == 10.0 and nm["norm_s"] == pytest.approx(12.5)

    # b-vs-time consistency check flags >2x disagreement
    m2 = prices.load_builtin("paper-M2")
    ok = prices.check_b_time_consistency(6.0e9, 1.0, m2)  # 6.0 b/ns == expected
    assert ok["consistent"] is True and ok["flagged"] is False
    bad = prices.check_b_time_consistency(20.0e9, 1.0, m2)  # 20.0 b/ns -> 3.33x > 2x
    assert bad["consistent"] is False and bad["flagged"] is True and bad["ratio"] > 2.0


def test_p2_shape_resolved_kernel_prices_and_variant_selection():
    """P2: vernier-prices/1 with shape-resolved `kernels`, bench prices/baseline conversion,
    EXACT variant selection, and CUDA device table support."""
    ref_p = Path(__file__).resolve().parents[2] / "tests/data/prices/bench_prices_ref.json"
    base_p = Path(__file__).resolve().parents[2] / "tests/data/prices/bench_baseline_ref.json"
    if not ref_p.is_file():
        pytest.skip("reference prices file not present")

    # resolve_table auto-converts vernier-bench-prices/1 and vernier-bench-baseline/1; table_from_bench is idempotent
    tab = prices.resolve_table(ref_p)
    assert prices.table_from_bench(tab)["kernels"] == tab["kernels"]
    assert prices.table_has_kernels(tab)
    assert prices.table_has_ns(tab)
    assert prices.table_device(tab) == "cpu"
    assert len(tab["kernels"]) >= 50
    prices.check_table(tab)

    if base_p.is_file():
        btab = prices.resolve_table(base_p)
        assert prices.table_has_kernels(btab)
        assert len(btab["kernels"]) >= 50

    # Validation rejects malformed kernel entries
    bad = dict(tab, kernels=[{"kernel": "pass"}])
    with pytest.raises(prices.SchemaError):
        prices.check_table(bad)

    # plan_wall_cost uses shape-resolved kernels and chooses cheaper EXACT variant when present
    from vernier import bench_calls, planner_shapes
    p = planner_shapes.build_plan_from_ladder("azf_zoom", [(708.5, 708.5), (2834.0, 2834.0)], 708.5, budget=1e9)
    # _fast_kernel_calls matches bench_calls.kernel_calls identically (incl. non-integer B/df_hz and dfd tiling)
    tc_p = planner_shapes._tile_band_components(p)
    g_ref, _ = bench_calls.kernel_calls(p, device="cpu", band_hz=tc_p["read_bw"])
    assert prices._fast_kernel_calls(p, planner_shapes.estimate_plan_units(p), tc_p, "cpu") == g_ref
    import copy
    p_nonint = copy.deepcopy(p)
    p_nonint["prep"]["tile"]["df_hz"] = 3.0
    p_nonint["prep"]["tile"]["dfd"] = planner_shapes.box_fd_span(p_nonint["box"]) / 3.0
    tc_ni = planner_shapes._tile_band_components(p_nonint)
    g_ni, _ = bench_calls.kernel_calls(p_nonint, device="cpu", band_hz=tc_ni["read_bw"])
    assert prices._fast_kernel_calls(p_nonint, planner_shapes.estimate_plan_units(p_nonint), tc_ni, "cpu") == g_ni
    wc = prices.plan_wall_cost(p, tab, objective="core_s")
    assert wc["pricing_mode"] == "kernels"
    assert wc["core_s_raw"] > 0 and wc["wall_8t_s_raw"] > 0

    # Inject a much faster EXACT variant (blk64 vs row) for stage 0 and confirm pick_variants selects it
    groups, _ = bench_calls.kernel_calls(p)
    g0 = next(g for g in groups if g.get("stage") == 0)
    tab_fast = dict(tab, kernels=list(tab["kernels"]) + [
        {"kernel": "INCOH_DIRECT", "variant": "row", "impl": "default", "device": "cpu",
         "shape": g0["shape"], "unit": "template", "ns": 100.0, "threads": 1},
        {"kernel": "INCOH_DIRECT", "variant": "blk64", "impl": "default", "device": "cpu",
         "shape": g0["shape"], "unit": "template", "ns": 2.0, "threads": 1},
    ])
    wc_v = prices.plan_wall_cost(p, tab_fast, objective="core_s", pick_variants=True)
    assert 0 in wc_v["variant_choice"]
    assert wc_v["variant_choice"][0]["variant"] == "blk64"
    assert wc_v["plan"]["stages"][0]["combine"]["variant"] == "blk64"

    # Device detection for CUDA tables and hybrid CPU+CUDA EXACT variant/impl selection (P1/G1)
    cuda_tab = dict(tab, name="local-cuda-gpu", host="fp=gpu000000000 | device=cuda:gpu",
                    kernels=[dict(k, device="cuda") for k in tab["kernels"][:5]])
    prices.check_table(cuda_tab)
    assert prices.table_device(cuda_tab) == "cuda"

    from vernier import bench_variants as bv
    old_incoh = copy.deepcopy(bv.IMPLS.get(("INCOH_DIRECT", "row")))
    old_pass = copy.deepcopy(bv.IMPLS.get(("pass", "wls")))
    bv.register_impl("INCOH_DIRECT", "row", "cuda_row", exact=True, owner="test", device="cuda")
    bv.register_impl("pass", "wls", "cuda_wls", exact=True, owner="test", device="cuda")
    try:
        groups_b, _ = bench_calls.kernel_calls(p, band_hz=bench_calls.tile_band_hz(p))
        gp = next(g for g in groups_b if g["kernel"] == "pass")
        hybrid_tab = dict(tab_fast, kernels=list(tab_fast["kernels"]) + [
            {"kernel": "INCOH_DIRECT", "variant": "row", "impl": "cuda_row", "device": "cuda",
             "shape": g0["shape"], "unit": "template", "ns": 0.1, "threads": 1},
            {"kernel": "pass", "variant": "wls", "impl": "default", "device": "cpu",
             "shape": gp["shape"], "unit": "pass_sample", "ns": 80.0, "threads": 1},
            {"kernel": "pass", "variant": "wls", "impl": "cuda_wls", "device": "cuda",
             "shape": gp["shape"], "unit": "pass_sample", "ns": 6.0, "threads": 1},
        ])
        wc_gpu = prices.plan_wall_cost(p, hybrid_tab, objective="core_s", pick_variants=True)
        assert wc_gpu["variant_choice"][0]["device"] == "cuda"
        assert wc_gpu["variant_choice"][0]["impl"] == "cuda_row"
        assert wc_gpu["variant_choice"]["pass"]["impl"] == "cuda_wls"
        assert wc_gpu["core_s_raw"] < wc_v["core_s_raw"]

        # best_exact=True sees the exact same cheaper GPU cost WITHOUT mutating p (fast path for SA)
        wc_be = prices.plan_wall_cost(p, hybrid_tab, objective="core_s", pick_variants=False, best_exact=True)
        assert wc_be["plan"] is p
        assert wc_be["core_s_raw"] == pytest.approx(wc_gpu["core_s_raw"], rel=1e-9)

        # Post-selection pricing with pick_variants=False respects explicit impl/device already on wc_gpu["plan"]
        wc_post = prices.plan_wall_cost(wc_gpu["plan"], hybrid_tab, objective="core_s", pick_variants=False)
        assert wc_post["core_s_raw"] == pytest.approx(wc_gpu["core_s_raw"], rel=1e-9)

        # Strict (impl, device) lookup isolation: slow impl="ref" must NOT leak into impl="default" off-panel lookup
        p_off = copy.deepcopy(p)
        p_off["prep"]["tile"]["df_hz"] = 12.0  # off-panel shape
        ref_only_tab = dict(tab_fast, kernels=[
            {"kernel": "pass", "variant": "wls", "impl": "default", "device": "cpu",
             "shape": gp["shape"], "unit": "pass_sample", "ns": 15.0, "threads": 1},
            {"kernel": "pass", "variant": "wls", "impl": "ref", "device": "cpu",
             "shape": dict(gp["shape"], tile_df_hz=12.0), "unit": "pass_sample", "ns": 5000.0, "threads": 1},
        ])
        wc_iso = prices.plan_wall_cost(p_off, ref_only_tab, objective="core_s", pick_variants=False)
        # Must match default (15 ns/pass_sample), NOT closer-shape ref (5000 ns/pass_sample)
        assert wc_iso["families"]["pass"] < 5.0 * wc_gpu["families"]["pass"]

        # Hybrid CPU+CUDA table where GPU entries use impl="default", device="cuda" (as emitted by bench kernels --device cuda)
        hyb_def_tab = dict(tab_fast, host=tab_fast["host"], kernels=[
            {"kernel": "pass", "variant": "wls", "impl": "default", "device": "cpu",
             "shape": gp["shape"], "unit": "pass_sample", "ns": 50.0, "threads": 1},
            {"kernel": "pass", "variant": "wls", "impl": "default", "device": "cuda",
             "shape": gp["shape"], "unit": "pass_sample", "ns": 5.0, "threads": 1},
        ])
        wc_hyb_def = prices.plan_wall_cost(p, hyb_def_tab, objective="core_s", pick_variants=True)
        assert wc_hyb_def["variant_choice"]["pass"]["device"] == "cuda"
        # GPU registry auto-promotes registered cuda_* impl name (cuda_wls) and re-prices idempotently
        assert wc_hyb_def["plan"]["prep"]["resampler"].get("impl") == "cuda_wls"
        wc_hyb_re = prices.plan_wall_cost(wc_hyb_def["plan"], hyb_def_tab, objective="core_s", pick_variants=False)
        assert wc_hyb_re["families"]["pass"] == pytest.approx(wc_hyb_def["families"]["pass"], rel=1e-9)
        wc_hyb_be = prices.plan_wall_cost(p, hyb_def_tab, objective="core_s", pick_variants=False, best_exact=True)
        assert wc_hyb_be["families"]["pass"] == pytest.approx(wc_hyb_def["families"]["pass"], rel=1e-9)

        # Pure-CUDA table also promotes registered cuda_* impl onto plan_doc
        pure_cuda_tab = dict(tab_fast, host="fp=gpu000000000 | device=cuda:gpu", kernels=[
            {"kernel": "pass", "variant": "wls", "impl": "default", "device": "cuda",
             "shape": gp["shape"], "unit": "pass_sample", "ns": 5.0, "threads": 1},
        ])
        wc_pc = prices.plan_wall_cost(p, pure_cuda_tab, objective="core_s", pick_variants=True)
        assert wc_pc["plan"]["prep"]["resampler"].get("impl") == "cuda_wls"

        # Reverting a plan with stale non-default impl back to default via pick_variants=True pops the impl field
        p_ref = copy.deepcopy(p)
        p_ref["prep"]["resampler"]["impl"] = "ref"
        wc_rev = prices.plan_wall_cost(p_ref, ref_only_tab, objective="core_s", pick_variants=True)
        assert "impl" not in wc_rev["plan"]["prep"]["resampler"]

        # COH_DIRECT full-bank (list=False, span_fft) must never cross over to lazy list=True zoom (~5e7 ns/tpl)
        p_cp = planner_shapes.build_plan_from_ladder("coherent_prefix", [(31536000.0, 31536000.0)], 31536000.0, budget=1e27)
        c_df2 = prices.plan_wall_cost(p_cp, tab, objective="core_s", pick_variants=False)["core_s_raw"]
        p_cp50 = copy.deepcopy(p_cp)
        p_cp50["prep"]["tile"]["df_hz"] = 50.0
        c_df50 = prices.plan_wall_cost(p_cp50, tab, objective="core_s", pick_variants=False)["core_s_raw"]
        assert 0.1 < c_df2 / c_df50 < 10.0

        # Unmerged (merge_detectors=False) COH_DIRECT/zoom falls back to CPU on GPU (gpu_zoom.cu:862 VN_ENOTIMPL):
        # hybrid CPU+CUDA must price & emit CPU for merge_detectors=False, while selecting cuda_zoom for merge_detectors=True.
        p_unm = planner_shapes.build_plan_from_ladder(
            "fdmt_subcoh_zoom", [(2125.49, 42509.84), (85019.68, 85019.68)], 42509.84, budget=1e10,
        )
        assert p_unm["prep"]["merge_detectors"] is False
        z_groups, _ = bench_calls.kernel_calls(p_unm, band_hz=bench_calls.tile_band_hz(p_unm))
        gz = next(g for g in z_groups if g["kernel"] == "COH_DIRECT")
        z_hyb_tab = dict(tab_fast, kernels=[
            {"kernel": "COH_DIRECT", "variant": "zoom", "impl": "default", "device": "cpu",
             "shape": gz["shape"], "unit": "template", "ns": 50000.0, "threads": 1},
            {"kernel": "COH_DIRECT", "variant": "zoom", "impl": "default", "device": "cuda",
             "shape": gz["shape"], "unit": "template", "ns": 500.0, "threads": 1},
        ])
        wc_unm = prices.plan_wall_cost(p_unm, z_hyb_tab, objective="core_s", pick_variants=True)
        z_st = next(st for st in wc_unm["plan"]["stages"] if st["combine"]["kind"] == "COH_DIRECT")
        assert z_st["combine"].get("impl") is None
        wc_unm_be = prices.plan_wall_cost(p_unm, z_hyb_tab, objective="core_s", pick_variants=False, best_exact=True)
        assert wc_unm_be["core_s_raw"] == pytest.approx(wc_unm["core_s_raw"], rel=1e-9)
        p_mrg = copy.deepcopy(p_unm)
        p_mrg["prep"]["merge_detectors"] = True
        wc_mrg = prices.plan_wall_cost(p_mrg, z_hyb_tab, objective="core_s", pick_variants=True)
        z_st_m = next(st for st in wc_mrg["plan"]["stages"] if st["combine"]["kind"] == "COH_DIRECT")
        assert z_st_m["combine"].get("impl") == "cuda_zoom"
        zfam = bench_calls.family("COH_DIRECT")
        assert wc_mrg["families"][zfam] < wc_unm["families"][zfam] * 0.05
    finally:
        if old_incoh is None:
            bv.IMPLS.pop(("INCOH_DIRECT", "row"), None)
        else:
            bv.IMPLS[("INCOH_DIRECT", "row")] = old_incoh
        if old_pass is None:
            bv.IMPLS.pop(("pass", "wls"), None)
        else:
            bv.IMPLS[("pass", "wls")] = old_pass


def test_fp16_default_only_with_cuda_prices():
    """The GPU planner defaults to allow_approximate (fp16) only when the price table prices
    cuda kernels (cuda or hybrid table); CPU-only tables keep EXACT-only planning."""
    from vernier import prices as pr
    cpu = {"name": "cpu ref", "host": "cpu-ref", "kernels": [{"kernel": "pass", "device": "cpu"}]}
    cuda = {"name": "gpu", "host": "cuda:gpu", "kernels": [{"kernel": "pass", "device": "cuda"}]}
    hybrid = {"name": "hybrid", "host": "cpu-ref", "kernels": [{"kernel": "pass", "device": "cpu"},
                                                                {"kernel": "INCOH_TREE", "device": "cuda"}]}
    assert pr.table_has_cuda(cpu) is False
    assert pr.table_has_cuda(cuda) is True
    assert pr.table_has_cuda(hybrid) is True
    assert pr.table_has_cuda("paper-M2") is False
    import inspect
    from vernier import planner
    assert inspect.signature(planner.plan).parameters["allow_approximate"].default is None
