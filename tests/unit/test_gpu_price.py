# SPDX-License-Identifier: GPL-3.0-or-later
"""Device GPU price model, device price tables and the planner knob gpu_device."""
import copy
import math

import pytest

from vernier import gpu_price, prices
from vernier import planner_adapters as PA


@pytest.fixture(scope="module")
def plans():
    import vernier
    a = vernier.atlas()
    out = {}
    for rid in ("n2-cert-021", "n4-cert-063"):
        out[rid] = copy.deepcopy(a[rid].to_design().raw_plan)
    return out


def test_model_document_and_aliases():
    doc = gpu_price.load_model()
    assert doc["schema"] == gpu_price.SCHEMA
    assert set(gpu_price.devices()) >= {"a100", "l4", "rtx5060"}
    assert gpu_price.resolve_device("A100-40GB")["key"] == "a100"
    assert gpu_price.resolve_device("rtx")["key"] == "rtx5060"
    for k in gpu_price.devices():
        e = gpu_price.resolve_device(k)
        assert e["vram_budget_mb"] > 0
        assert all(float(e["coef"].get(f, 0.0)) >= 0.0 for f in gpu_price.FEATURES)
    with pytest.raises(ValueError):
        gpu_price.resolve_device("h100-imaginary")


def test_features_and_prediction_positive(plans):
    for p in plans.values():
        f = gpu_price.plan_features(p)
        assert f["n_tiles"] >= 1 and f["cpu_core_s"] > 0
        assert set(f["x"]) == set(gpu_price.FEATURES) and f["x"]["const"] == 1.0
        for d in gpu_price.devices():
            g = gpu_price.plan_gpu_cost(p, d)
            assert math.isfinite(g["gpu_s"]) and g["gpu_s"] > 0
            assert g["gpu_s"] == pytest.approx(g["tile_s"] * g["n_tiles"])
            # the chosen tiling is the cheapest offered and fits the device budget
            assert g["gpu_s"] == pytest.approx(min(t["gpu_s"] for t in g["tilings"]))
            budget = gpu_price.resolve_device(d)["vram_budget_mb"]
            assert all(t["vram_mb"] <= budget * (1 + 1e-9) for t in g["tilings"])
            assert 0.0 <= g["host_share"] <= 1.0


def test_memo_returns_copies(plans):
    p = plans["n2-cert-021"]
    g1 = gpu_price.plan_gpu_cost(p, "a100")
    g1["gpu_s"] = -1.0
    assert gpu_price.plan_gpu_cost(p, "a100")["gpu_s"] > 0


def test_apply_tiling_keeps_stages_on_rect_box(plans):
    p = plans["n4-cert-063"]
    g = gpu_price.plan_gpu_cost(p, "rtx5060")
    q = gpu_price.apply_tiling(p, g["mode"], "rtx5060")
    from vernier import planner_shapes as PS
    assert int(PS._tile_band_components(q)["n_tiles"]) == g["n_tiles"]


def test_device_table_prices_device_seconds(plans):
    base = prices.resolve_table("local-epyc4565p-s3")
    tab = prices.with_gpu_device(base, "a100")
    assert tab["gpu_device"] == "a100" and "+gpu:a100" in tab["name"]
    prices.check_table(tab)                      # still a valid vernier-prices/1 table (extra key ignored by the schema)
    for p in plans.values():
        wc0 = prices.plan_wall_cost(p, base, best_exact=True)
        wc = prices.plan_wall_cost(p, tab, best_exact=True)
        assert wc["cpu_core_s_raw"] == pytest.approx(wc0["core_s_raw"])
        assert wc["core_s_raw"] == pytest.approx(gpu_price.plan_gpu_cost(p, "a100")["gpu_s"])
        assert wc["gpu"]["device"] == "a100"
    # caches keyed by the table signature must keep CPU and device prices apart
    assert PA._table_cache_sig(base) != PA._table_cache_sig(tab)
    with pytest.raises(ValueError):
        prices.with_gpu_device(prices.resolve_table("paper-M2"), "a100")    # scalar table: no kernel families


def test_planner_knob_helpers():
    from vernier import planner
    assert planner.gpu_device_knob(None) is None
    assert planner.gpu_device_knob({"gpu_device": "cpu"}) is None
    assert planner.gpu_device_knob({"gpu_device": "l4"}) == "l4"
    t = planner.gpu_device_table(prices.resolve_table("paper-M2"), None, "core_s", "l4")   # scalar -> kernels base
    assert t["gpu_device"] == "l4" and prices.table_has_kernels(t)
    with pytest.raises(ValueError):
        planner.gpu_device_table(t, None, "b_incl", "l4")
    assert planner._rebalance_enabled(None, "core_s", t) is False
    assert planner._rebalance_enabled({"rebalance": "q01"}, "core_s", t) is True


def test_plan_search_rejects_cpu_budget_for_gpu_model():
    import vernier
    from vernier import _design
    with pytest.raises(ValueError):
        _design._parse_budget("10 core-hours", "gpu")
