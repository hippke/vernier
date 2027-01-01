# SPDX-License-Identifier: GPL-3.0-or-later
"""Fast soundness, correctness, thread-safety, and vn_last_error regression tests.

Runs in < 1 s per test and is pytest-xdist parallel-safe.
"""
import concurrent.futures
import copy
import json
import logging
from decimal import Decimal
from pathlib import Path

import pytest

from vernier import (
    cert,
    lowlevel,
    plan as planmod,
    planner,
    planner_adapters as adapters,
    planner_shapes as shapes,
    price_counts as pc,
    prices,
    twins_survivor as ts,
)

# Fast soundness regression tests (< 1 s each) -> make test-smoke
pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]


def _small_box_and_layout(f_lo=200.0, f_hi=210.0, days=30.0):
    box = copy.deepcopy(shapes.REF_BOX)
    box["f"] = [float(f_lo), float(f_hi)]
    dl = copy.deepcopy(shapes.REF_DATA_LAYOUT)
    t0 = float(dl["window_gps"][0])
    dl["window_gps"] = [t0, t0 + float(days) * shapes.DAY]
    dl["T_read"] = float(days) * shapes.DAY
    return box, dl


def _wp6_single_stage_plan(x=65.0, *, taps=12, fob=1.25):
    """Minimal schema-valid 1-stage plan with an explicit meta.model block (certifies in < 0.05 s)."""
    return {
        "schema": "vernier-plan/1",
        "meta": {
            "name": "cert-model-unit",
            "model": {
                "stages": [{
                    "K": 1e4,
                    "dof": 4 * 4,
                    "L": 4 * 3600.0,
                    "law": {"kind": "point", "r": 0.9, "lemma": "unit test point law"},
                    "units_eval": {"sum_term": 4.0},
                }],
                "fixed": {"units": {"pass_sample": 1e5}},
            },
        },
        "box": {
            "sky": {"ra": 6.1237, "dec": 1.0267},
            "ref_time_gps": 1368975618.0,
            "f": [200.0, 201.0],
            "fd": {"rule": "range", "lo": -1e-10, "hi": 0.0},
            "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
        },
        "data": {
            "detectors": ["H1", "L1"],
            "window_gps": [1368975618.0, 1368975618.0 + 4 * 3600.0],
            "T_read": 4 * 3600.0,
            "T_sft": 1800.0,
            "noise": "known",
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": int(taps)},
            "fs_over_band": float(fob),
            "dechirp": "tile_centre",
            "merge_detectors": True,
            "tile": {"df_hz": 1.0},
        },
        "spectra": [{
            "id": "s0",
            "kind": "fstat_seg",
            "emit": "power",
            "T_seg": 3600.0,
            "segments": {"select": "all", "count": 4},
            "P": 2,
        }],
        "stages": [{
            "k": 0,
            "T": 3600.0,
            "L": 4 * 3600.0,
            "N": 4,
            "spectra": "s0",
            "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
            "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
            "select": {"kind": "union_final", "alpha": 0.01, "x": float(x), "dof": 16},
        }],
        "rng": {"seed": 4711, "generator": "philox4x32-10"},
    }


def _tiny_price_table(name="test-cert-prices"):
    return {
        "schema": "vernier-prices/1",
        "name": name,
        "kind": "paper",
        "source": "unit-test",
        "units": {"pass_sample": {"b": 1.0}, "sum_term": {"b": 1.0}},
        "fft": [],
    }


# ---------------------------------------------------------------------------
# Fix 1: _build_certificate size_terms branch must fail closed (never rescale)
# ---------------------------------------------------------------------------

def test_fix1_build_certificate_size_terms_fails_closed():
    box, dl = _small_box_and_layout(200.0, 202.0, days=30.0)
    tab = prices.resolve_table("paper-M2")
    ad = adapters.DeltaTrackedAdapter()
    spec = {"T": 6.0 * 3600.0, "L": 32 * 6.0 * 3600.0, "delta": 1, "J": 0, "P": 2}
    pdoc = ad.to_plan(spec, box, dl, 0.01, "paper-M2", "b_incl", 1e12)

    # Direct oversize term must fail closed instead of rescaling to 0.99 * alpha
    bad_terms = [{
        "kind": "delta_tracks",
        "stage": 0,
        "tracks": "1e10",
        "value": {"lo": "0.011000", "hi": "0.012000"},
        "lemma": "UNIFY2.delta_union_bound",
    }]
    bad_snapshot = copy.deepcopy(bad_terms)
    with pytest.raises(ValueError, match="exceeds alpha"):
        adapters._build_certificate(
            pdoc, dl, 5.0, 1e9, 1.1e9, tab,
            alpha=0.01, p_det=0.9, size_terms=bad_terms, lineage_kind="MaxPlusTrack",
        )
    assert bad_terms == bad_snapshot

    # _build_certificate with a declaring cap + 0.97*alpha size_terms (0.97 + 0.05 = 1.02*alpha) must fail closed
    p_capped = copy.deepcopy(pdoc)
    p_capped["stages"][0]["select"]["cap"] = {"per_tile": 1000, "overflow": "declare"}
    shapes.conform_caps(p_capped, alpha=0.01)
    ok_terms_97 = [{
        "kind": "delta_tracks",
        "stage": 0,
        "tracks": "1e10",
        "value": {"lo": "0.009400", "hi": "0.009700"},
        "lemma": "UNIFY2.delta_union_bound",
    }]
    with pytest.raises(ValueError, match="exceeds alpha"):
        adapters._build_certificate(
            p_capped, dl, 5.0, 1e9, 1.1e9, tab,
            alpha=0.01, p_det=0.9, size_terms=ok_terms_97, lineage_kind="MaxPlusTrack",
        )
    # DeltaTrackedAdapter.certify now uses exact arb bounds and certifies cleanly with total <= alpha
    _, _, c_mp = ad.certify(spec, p_capped, box, dl, tab, "b_incl", 0.01, 0.9)
    assert Decimal(c_mp["size"]["total"]["hi"]) <= Decimal("0.01")

    # Valid size_terms <= alpha still certifies cleanly without mutating caller input
    ok_terms = [{
        "kind": "delta_tracks",
        "stage": 0,
        "tracks": "1e10",
        "value": {"lo": "0.009400", "hi": "0.009700"},
        "lemma": "UNIFY2.delta_union_bound",
    }]
    ok_snapshot = copy.deepcopy(ok_terms)
    cdoc = adapters._build_certificate(
        pdoc, dl, 5.0, 1e9, 1.1e9, tab,
        alpha=0.01, p_det=0.9, size_terms=ok_terms, lineage_kind="MaxPlusTrack",
    )
    assert ok_terms == ok_snapshot
    assert Decimal(cdoc["size"]["total"]["hi"]) == Decimal("0.00970000")


# ---------------------------------------------------------------------------
# Fix 2: _optimize_wall_tile_width keeps proven survivor_bounds & guards dechirp
# ---------------------------------------------------------------------------

def test_fix2_tile_width_polish_preserves_proven_survivor_bounds():
    ref_p = ROOT / "tests/data/prices/bench_prices_ref.json"
    if not ref_p.is_file():
        pytest.skip("reference prices file not present")
    tab = prices.resolve_table(ref_p)

    # Small 2-stage ss_chain plan with artificially wide df_hz = B so tile-width polish narrows it (rectangle box: the
    # templates do not depend on the tiling)
    box, dl = _small_box_and_layout(200.0, 300.0, days=20.0)
    box["rect_at_fmax"] = True
    p_wide = shapes.build_plan_from_ladder(
        "ss_chain",
        [(3600.0, 64 * 3600.0), (14400.0, 64 * 3600.0)],
        64 * 3600.0,
        box=box,
        data_layout=dl,
        alpha=0.01,
        price_set=tab["name"],
        objective="core_s",
        budget=1e6,
    )
    p_wide["prep"]["tile"]["df_hz"] = 100.0
    p_wide["prep"]["dechirp"] = "none"
    planmod.validate(p_wide)
    c_wide = adapters._build_certificate(
        p_wide, dl, 10.0, 1e10, 1.1e10, tab, alpha=0.01, p_det=0.9,
    )

    p_opt, c_opt = planner._optimize_wall_tile_width(p_wide, c_wide, tab, "core_s")
    assert p_opt["prep"]["tile"]["df_hz"] < 100.0
    assert cert.check_against_plan(c_opt, p_opt) == []

    sb_proven = shapes.survivor_bounds(p_opt)
    n_tiles = max(1, int(shapes._tile_band_components(p_opt)["n_tiles"]))
    assert n_tiles > 1
    for i, (cb, pb) in enumerate(zip(c_opt["survivor_bounds"], sb_proven)):
        want_box = max(1e-12, float(pb["E_surv"]))
        want_tile = max(1e-12, want_box / n_tiles)
        assert float(cb["E0_surv_box"]) == pytest.approx(want_box, rel=1e-6), f"stage {i} E0_surv_box mismatch"
        assert float(cb["E0_surv_tile"]) == pytest.approx(want_tile, rel=1e-6), f"stage {i} E0_surv_tile not proven"


def test_fix2_tile_width_polish_guards_dechirp_toggle(monkeypatch):
    box, dl = _small_box_and_layout(200.0, 210.0, days=30.0)
    tab = prices.resolve_table("paper-M2")

    # Guarded fdmt_subcoh_zoom plan (single-column fft_seg, tight dechirp_yc): df = B toggles dechirp -> 'none',
    # which doubles residual spindown beyond yc_design and must be rejected even if priced cheaper.
    yc_tight = 0.5 * shapes.box_fd_span(box) * (3600.0 ** 2)
    p_n2 = shapes.build_plan_from_ladder(
        "fdmt_subcoh_zoom",
        [(3600.0, 64 * 3600.0), (28800.0, 64 * 3600.0)],
        64 * 3600.0,
        box=box,
        data_layout=dl,
        alpha=0.01,
        price_set=tab["name"],
        objective="core_s",
        budget=1e12,
        meta={"dechirp_yc": yc_tight},
    )
    p_n2["prep"]["tile"]["df_hz"] = 2.0
    p_n2["prep"]["dechirp"] = "tile_centre"
    sp0 = {s["id"]: s for s in p_n2["spectra"]}[p_n2["stages"][0]["spectra"]]
    h0 = float(sp0["T_seg"])
    p_n2["meta"]["dechirp_yc"] = 0.5 * shapes.box_fd_span(box) * h0 * h0
    planmod.validate(p_n2)
    c_n2 = adapters._build_certificate(p_n2, dl, 10.0, 1e10, 1.1e10, tab, alpha=0.01, p_det=0.9)

    # Price df=B (dechirp='none') much cheaper so the old unguarded code eagerly picks it
    def _fake_wall_cost(pdoc, table, objective="core_s", pick_variants=False, best_exact=True):
        cost = 10.0 if pdoc["prep"]["dechirp"] == "none" else 100.0
        return {
            "core_s_raw": cost,
            "wall_8t_s_raw": cost / 4.0,
            "scale8": 4.0,
            "families": {"pass": 0.0},
            "est": {"tiling_overhead": 1.0},
        }

    monkeypatch.setattr(prices, "plan_wall_cost", _fake_wall_cost)
    p_out, c_out = planner._optimize_wall_tile_width(p_n2, c_n2, tab, "core_s")
    assert p_out["prep"]["dechirp"] == "tile_centre"
    assert cert.check_against_plan(c_out, p_out) == []

    # Also test conform_dechirp_guard failure when toggling none -> tile_centre on a plan with unknown yc
    p_bad_yc = copy.deepcopy(p_n2)
    p_bad_yc["prep"]["tile"]["df_hz"] = 10.0
    p_bad_yc["prep"]["dechirp"] = "none"
    p_bad_yc["meta"].pop("dechirp_yc", None)
    p_bad_yc["meta"].pop("params", None)
    p_bad_yc["meta"].pop("Js", None)
    p_bad_yc["meta"]["label"] = "unknown-yc"
    c_bad_yc = copy.deepcopy(c_n2)
    c_bad_yc["plan_sha256"] = planmod.sha256(p_bad_yc)

    def _fake_wall_cost_tc_cheaper(pdoc, table, objective="core_s", pick_variants=False, best_exact=True):
        cost = 10.0 if pdoc["prep"]["dechirp"] == "tile_centre" else 100.0
        return {
            "core_s_raw": cost,
            "wall_8t_s_raw": cost / 4.0,
            "scale8": 4.0,
            "families": {"pass": 0.0},
            "est": {"tiling_overhead": 1.0},
        }

    monkeypatch.setattr(prices, "plan_wall_cost", _fake_wall_cost_tc_cheaper)
    p_out2, c_out2 = planner._optimize_wall_tile_width(p_bad_yc, c_bad_yc, tab, "core_s")
    assert p_out2["prep"]["dechirp"] == "none"
    assert cert.check_against_plan(c_out2, p_out2) == []


# ---------------------------------------------------------------------------
# Fix 3: fp16 variant path atomic (no pre-cert mutation) + full certify args + logging
# ---------------------------------------------------------------------------

def _fp16_planner_harness(monkeypatch, win_plan, win_cert, custom_dl, ptab):
    est_dummy = shapes.estimate_plan_units(win_plan)

    class _StubAdapter:
        def seeds(self, *a, **kw):
            return [{"stub": True}]

        def evaluate(self, *a, **kw):
            return {
                "D": 10.0, "D_raw": 10.0, "D_cal": 10.0, "cost": 1.0, "cost_incl": 1e6, "cost_excl": 1e6,
                "wall_s": 1.0, "T_read": win_plan["data"]["T_read"], "T0": 3600.0, "TK": 3600.0,
                "L0": win_plan["data"]["T_read"], "feas": True, "ram_bytes": 1 << 20, "ram_ok": True,
                "label": "stub", "spec": {"stub": True}, "plan": copy.deepcopy(win_plan), "_rank_only": False,
            }

        def certify(self, *a, **kw):
            return float(win_cert["power"]["D_P"]), 1.0, copy.deepcopy(win_cert)

    def _fake_wall_cost(pdoc, table, objective="core_s", pick_variants=False, allow_approximate=False, **kw):
        out = {
            "pricing_mode": "kernels",
            "core_s_raw": 10.0,
            "wall_8t_s_raw": 2.5,
            "scale8": 4.0,
            "families": {"pass": 1.0},
            "est": est_dummy,
            "plan": pdoc,
            "variant_choice": {},
        }
        if pick_variants and allow_approximate:
            fp_p = copy.deepcopy(pdoc)
            fp_p["spectra"][0]["storage"] = "f16c"
            fp_p["spectra"][0]["impl"] = "cuda_fstat_seg_fp16"
            fp_p["stages"][0]["combine"]["impl"] = "cuda_slide4_fp16"
            out["plan"] = fp_p
            out["variant_choice"] = {
                "s0": {"impl": "cuda_fstat_seg_fp16", "device": "cuda"},
                "stage0": {"impl": "cuda_slide4_fp16", "device": "cuda"},
            }
            out["core_s_raw"] = 4.0
            out["wall_8t_s_raw"] = 1.0
        return out

    monkeypatch.setattr(planner._atlas, "load_atlas", lambda *a, **kw: [])
    monkeypatch.setattr(adapters, "get_adapter", lambda sh: _StubAdapter())
    monkeypatch.setattr(prices, "plan_wall_cost", _fake_wall_cost)
    return planner.plan(
        win_plan["box"], custom_dl, 1e6,
        alpha=0.005, p_det=0.85, prices=ptab, objective="core_s",
        shapes=["ss_chain"], sa_steps=0, time_limit_s=5, allow_approximate=True,
    )


def _fp16_fixtures():
    base = _wp6_single_stage_plan(x=65.0)
    custom_dl = {
        "detectors": ["H1", "L1"],
        "window_gps": list(base["data"]["window_gps"]),
        "T_read": base["data"]["T_read"],
        "T_sft": 1800.0,
        "noise": "known",
        "tag": "custom-cert-layout",
    }
    ptab = {
        "schema": "vernier-prices/1",
        "name": "local-cert-fp16",
        "kind": "local",
        "source": "unit-test",
        "units": {"pass_sample": {"b": 1.0, "ns": 1.0}, "sum_term": {"b": 1.0, "ns": 1.0}},
        "fft": [],
        "kernels": [{
            "kernel": "INCOH_DIRECT", "variant": "row", "impl": "default", "device": "cpu",
            "shape": {}, "unit": "template", "ns": 10.0, "threads": 1,
        }],
    }
    return base, custom_dl, ptab


def test_fix3a_fp16_variant_atomic_on_certify_failure(monkeypatch, caplog):
    """When allow_approximate=True picks *_fp16 on a plan that cannot be model-certified, plan_doc must NOT be
    mutated before certification succeeds (an earlier version crashed at check_against_plan); keeps old plan + cert and logs."""
    base, custom_dl, ptab = _fp16_fixtures()
    c_wp6 = cert.certify(base, custom_dl, alpha=0.005, p_det=0.85, price_set=ptab["name"], price_table=ptab, n_c=20)
    p_nomodel = copy.deepcopy(base)
    p_nomodel["meta"].pop("model", None)
    c_nomodel = copy.deepcopy(c_wp6)
    c_nomodel["plan_sha256"] = planmod.sha256(p_nomodel)

    with caplog.at_level(logging.WARNING, logger="vernier.planner"):
        p_a, c_a, r_a = _fp16_planner_harness(monkeypatch, p_nomodel, c_nomodel, custom_dl, ptab)
    assert cert.check_against_plan(c_a, p_a) == []
    assert p_a["spectra"][0].get("storage", "f32") != "f16c"
    assert r_a["variant_choice"] == {}
    assert any("rejecting variant choice" in rec.message for rec in caplog.records)


def test_fix3b_fp16_variant_passes_full_certify_args(monkeypatch):
    """When model fp16 re-certification succeeds, planner.plan passes data_layout, alpha, p_det, price_set, price_table."""
    base, custom_dl, ptab = _fp16_fixtures()
    real_certify = cert.certify
    c_wp6 = real_certify(base, custom_dl, alpha=0.005, p_det=0.85, price_set=ptab["name"], price_table=ptab, n_c=20)
    monkeypatch.setattr(cert, "certify", lambda *a, **kw: real_certify(*a, **{**kw, "n_c": 20}))

    p_b, c_b, r_b = _fp16_planner_harness(monkeypatch, base, c_wp6, custom_dl, ptab)
    assert cert.check_against_plan(c_b, p_b) == []
    assert p_b["spectra"][0].get("storage") == "f16c"
    assert r_b["variant_choice"]
    assert c_b["alpha"] == 0.005
    assert c_b["p_det"] == 0.85
    # price_rows default on: the planner's table name carries the attached rows ("<name>+rows:<fingerprint>:sc_bcc")
    assert c_b["cost"]["price_set"].split("+rows:")[0] == "local-cert-fp16"
    assert c_b["data_layout_sha256"] == cert.layout_sha256(p_b, custom_dl)
    assert "fp16_storage" in c_b["model"]


# ---------------------------------------------------------------------------
# Fix 4: try_model_certify fails closed on ValueError refusals (only NotImplementedError falls back)
# ---------------------------------------------------------------------------

def test_fix4_try_model_certify_fails_closed_on_value_error():
    ptab = _tiny_price_table()
    dl = None

    # 1. Size-bound refusal (threshold too low -> size bound exceeds alpha): MUST raise ValueError, not return None
    p_low_x = _wp6_single_stage_plan(x=20.0)
    with pytest.raises(ValueError, match="size bound"):
        adapters.try_model_certify(p_low_x, dl, alpha=0.01, p_det=0.9, price_set=ptab["name"], price_table=ptab)

    # 2. Uncalibrated resampler refusal (pass_mismatch): MUST raise ValueError, not return None
    p_bad_rs = _wp6_single_stage_plan(x=65.0, taps=12, fob=1.25)
    p_bad_rs["prep"]["resampler"]["impl"] = "cuda_wls"
    with pytest.raises(ValueError, match="pass_mismatch"):
        adapters.try_model_certify(p_bad_rs, dl, alpha=0.01, p_det=0.9, price_set=ptab["name"], price_table=ptab)

    # 3. No model block & allow_pure_twins=False -> returns None cleanly
    p_nomodel = _wp6_single_stage_plan(x=65.0)
    p_nomodel["meta"].pop("model", None)
    assert adapters.try_model_certify(p_nomodel, dl, alpha=0.01, p_det=0.9, price_set=ptab["name"], price_table=ptab) is None

    # 4. allow_pure_twins=True when twin raises NotImplementedError -> falls back (returns None)
    assert adapters.try_model_certify(
        p_nomodel, dl, alpha=0.01, p_det=0.9, price_set=ptab["name"], price_table=ptab, allow_pure_twins=True
    ) is None


# ---------------------------------------------------------------------------
# Fix 5: price_counts passes rho2_scale explicitly without mutating twins_survivor.RHO2_SCALE
# ---------------------------------------------------------------------------

def test_fix5_price_counts_rho2_scale_thread_safe(monkeypatch):
    class _FrozenDict(dict):
        def _deny(self, *a, **kw):
            raise AssertionError("twins_survivor.RHO2_SCALE must never be mutated by price_counts")
        clear = update = pop = popitem = setdefault = __setitem__ = __delitem__ = _deny

    plan_path = sorted((ROOT / "tests/data/plans").glob("*.plan.json"))[0]
    p = json.loads(plan_path.read_text())
    assert len(p["stages"]) > 1
    cls = ts.transition_class(p, 1)

    monkeypatch.setattr(ts, "RHO2_SCALE", _FrozenDict())
    res_unscaled = pc._cond(p, 1, 1e6, 1e3, rho2_scale={})
    res_scaled = pc._cond(p, 1, 1e6, 1e3, rho2_scale={cls: 0.4})
    assert res_scaled["mean_rho2"] < res_unscaled["mean_rho2"]

    # Concurrent calls with distinct scales never race or contaminate each other
    def _worker(scale):
        vals = []
        for _ in range(12):
            r = pc._cond(p, 1, 1e6, 1e3, rho2_scale={cls: scale} if scale is not None else {})
            vals.append(r["mean_rho2"])
        return vals

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        f_a = pool.submit(_worker, 0.3)
        f_b = pool.submit(_worker, 0.9)
        f_c = pool.submit(_worker, None)
        f_d = pool.submit(_worker, 0.3)
        va, vb, vc, vd = f_a.result(), f_b.result(), f_c.result(), f_d.result()
    assert all(x == va[0] for x in va)
    assert all(x == vb[0] for x in vb)
    assert all(x == vc[0] for x in vc)
    assert va[0] == vd[0] < vb[0] < vc[0]


# ---------------------------------------------------------------------------
# Fix 6: public ABI vn_last_error() wired to executor/plan vn_x_last_error() buffer
# ---------------------------------------------------------------------------

def test_fix6_vn_last_error_wired_to_executor_buffer():
    ll = lowlevel.load()
    ffi, lib = ll.ffi, ll.lib

    # Trigger a schema/format failure in plan.c -> sets g_err via vn_x_set_error()
    bad_json = b'{"schema": "vernier-plan/1", "not_a_valid_field": 123}'
    pp = ffi.new("vn_plan **")
    st = lib.vn_plan_load_json(bad_json, len(bad_json), pp)
    assert st != 0
    assert pp[0] == ffi.NULL

    pub_msg = ffi.string(lib.vn_last_error()).decode()
    int_msg = ffi.string(lib.vn_x_last_error()).decode()
    assert len(pub_msg) > 0, "vn_last_error() returned empty string after vn_plan_load_json failure"
    assert pub_msg == int_msg

    # Verify thread-locality: a different failure on another thread does not clobber this thread's message
    def _other_thread():
        pp2 = ffi.new("vn_plan **")
        st2 = lib.vn_plan_load_json(b"{malformed", 10, pp2)
        assert st2 != 0
        return ffi.string(lib.vn_last_error()).decode()

    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
        other_msg = pool.submit(_other_thread).result()
    assert len(other_msg) > 0 and other_msg != pub_msg
    assert ffi.string(lib.vn_last_error()).decode() == pub_msg


def test_tile_width_polish_keeps_per_tile_plans():
    """Per-tile boxes: the tile width changes the searched templates, so the post-certification polish leaves the
    plan and its certificate unchanged."""
    ref_p = ROOT / "tests/data/prices/bench_prices_ref.json"
    if not ref_p.is_file():
        pytest.skip("reference prices file not present")
    tab = prices.resolve_table(ref_p)
    box, dl = _small_box_and_layout(200.0, 300.0, days=20.0)
    box["rect_at_fmax"] = "per_tile"
    p = shapes.build_plan_from_ladder(
        "ss_chain", [(3600.0, 64 * 3600.0), (14400.0, 64 * 3600.0)], 64 * 3600.0, box=box, data_layout=dl,
        alpha=0.01, price_set=tab["name"], objective="core_s", budget=1e6,
    )
    c = {"plan_sha256": planmod.sha256(p)}
    p2, c2 = planner._optimize_wall_tile_width(p, c, tab, "core_s")
    assert p2 is p and c2 is c
