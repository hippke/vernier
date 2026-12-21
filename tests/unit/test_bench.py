# SPDX-License-Identifier: GPL-3.0-or-later
"""PANEL: kernel call lists of the frozen panel, kernel probes on the real library, re-pricing, A/B verdicts,
variant choice, and the I9 machine block of run reports."""
import copy
import json
from pathlib import Path

import pytest

from vernier import bench, bench_calls as bc, bench_variants as bv

ROOT = Path(__file__).resolve().parents[2]
PLANS = sorted((ROOT / "tests/data/plans").glob("*.plan.json"))


def _plan(name):
    return json.loads((ROOT / "tests/data/plans" / f"{name}.plan.json").read_text())


def _synthetic_panel(names=("b1e08", "b1e10", "b3e10", "b1e12", "delta_1e13")):
    """Build an in-memory panel dict from tests/data/plans/ without reading bench/panel/frontier.json."""
    points = []
    shapes = {}
    for name in names:
        p = _plan(name)
        groups, summ = bc.kernel_calls(p, ref=f"tests/data/plans/{name}.plan.json")
        for g in groups:
            shapes[g["id"]] = {k: g[k] for k in ("kernel", "variant", "impl", "device", "shape")}
        points.append({
            "id": name,
            "kind": "panel",
            "plan": f"tests/data/plans/{name}.plan.json",
            "tiling": {"n_tiles": summ["n_tiles"], "band_hz": summ.get("band_hz")},
            "calls": groups,
        })
    return {"points": points, "shapes": shapes}


@pytest.mark.parametrize("path", PLANS, ids=[p.name.split(".")[0] for p in PLANS])
def test_kernel_calls(path):
    plan = json.loads(path.read_text())
    groups, summ = bc.kernel_calls(plan)
    kinds = {g["kernel"] for g in groups}
    assert "pass" in kinds and kinds <= set(bc.FAMILIES)
    for g in groups:
        assert g["units"][bc.PRIMARY[g["kernel"]]] >= 0
        assert g["id"] == bc.shape_id(g["kernel"], g["variant"], g["shape"], g["impl"])
    # every stage of the plan has one combiner group
    assert sorted(g["stage"] for g in groups if g["kernel"] not in ("pass", "spectra", "children")) == \
        list(range(len(plan["stages"])))
    for g in groups:
        if g["kernel"] == "spectra":
            sp = next(s for s in plan["spectra"] if s["id"] == g["provider"])
            c = sp.get("cols", {})
            assert g["units"]["seg_col"] == summ["n_tiles"] * sp["segments"]["count"] * c.get("fd", 1) * c.get("fdd", 1)


@pytest.fixture(scope="module")
def ll():
    from vernier import lowlevel
    return lowlevel.load()


SMALL = [
    {"kernel": "INCOH_DIRECT", "variant": "row", "impl": "default",
     "shape": {"N": 16, "list": False, "emit": "power", "P": 2, "T_seg": 1800.0, "n_bins": 4096, "n_col": 2,
               "bank": "fftgrid"}},
    {"kernel": "INCOH_TREE", "variant": "fdmt", "impl": "default",
     "shape": {"N": 16, "list": False, "emit": "power", "P": 2, "T_seg": 1800.0, "n_bins": 2048, "L": 4, "G_inc": 1,
               "Ms": 0, "TF": 4096}},
    {"kernel": "COH_SEGCOMB", "variant": "rec", "impl": "default",
     "shape": {"N": 4, "list": True, "emit": "complex", "P": 4, "T_seg": 1800.0, "G": 4, "n_col": 1}},
    {"kernel": "MAXPLUS_TRACK", "variant": "vanherk", "impl": "default",
     "shape": {"N": 8, "list": False, "emit": "power", "P": 2, "T_seg": 1800.0, "n_bins": 4096, "delta": [1, 1],
               "J": 0}},
    {"kernel": "pass", "variant": "wls", "impl": "default",
     "shape": {"tile_df_hz": 2.0, "fs_over_band": 1.25, "taps": 12, "merge": True, "n_det": 2}},
    {"kernel": "spectra", "variant": "fft_seg", "impl": "default",
     "shape": {"emit": "power", "T_seg": 1800.0, "P": 2, "tile_df_hz": 2.0, "fs_over_band": 1.25, "n_col_fd": 1,
               "n_col_fdd": 1, "subbin": "none", "sc_R": 0, "n_det": 2}},
]


@pytest.mark.parametrize("key", SMALL, ids=[k["kernel"] for k in SMALL])
def test_probe_runs_real_kernel(ll, key):
    from vernier import bench_probes as bp
    r = bp.measure(ll, key, reps=2)
    assert r["unit"] == bc.PRIMARY[key["kernel"]] and r["median"] > 0 and len(r["ns_per_unit"]) == 2
    assert r["units"].get(r["unit"], 1) > 0          # the kernel's own counter saw the work


def _prices(points, scale=None):
    """Synthetic prices: 1 ns per primary unit, 5 samples each; scale {kernel: factor}."""
    ent = {}
    for p in points:
        for g in p["calls"]:
            f = (scale or {}).get(g["kernel"], 1.0)
            ent[g["id"]] = {"kernel": g["kernel"], "variant": g["variant"], "impl": g["impl"], "shape": g["shape"],
                            "unit": bc.PRIMARY[g["kernel"]], "ns": f, "samples": [f * x for x in
                                                                                 (0.99, 1.0, 1.0, 1.01, 1.0)]}
    return ent


def test_ab_verdicts():
    panel = _synthetic_panel()
    base = _prices(panel["points"])
    same = bench.ab_compare(panel, base, copy.deepcopy(base), n_boot=50)
    assert same["verdict"] == "NEUTRAL"
    faster = bench.ab_compare(panel, base, _prices(panel["points"], {"pass": 0.5}), n_boot=50)
    assert faster["verdict"] == "PASS" and faster["faster"]
    slower = bench.ab_compare(panel, base, _prices(panel["points"], {"spectra": 1e6}), n_boot=50)
    assert slower["verdict"] == "REGRESSION"
    for r in slower["points"]:
        if r["verdict"] == "slower":
            assert r["culprits"][0]["kernel"] == "spectra"
    md = bench.ab_md(slower)
    assert "REGRESSION" in md


def test_timeshare_sums_to_one():
    panel = _synthetic_panel()
    pr = {"threads": {"1": _prices(panel["points"])}, "machine": {"cpu_model": "x", "fingerprint_id": "f", "cores": 1},
          "reference": {"score": 1.0}, "created": "now"}
    rows = bench.timeshare(panel, pr)
    for r in rows:
        assert abs(sum(r["share"].values()) - 1.0) < 1e-9 or r["core_s"] == 0
    assert "| point |" in bench.timeshare_md(rows, pr)


def test_lookup_falls_back_to_nearest_shape():
    panel = _synthetic_panel()
    pt = _prices(panel["points"])
    g = copy.deepcopy(panel["points"][0]["calls"][-1])
    g["id"] = "not-measured"
    g["shape"] = dict(g["shape"])
    ns, unit, how = bench.lookup(pt, g)
    assert ns is not None and how in ("nearest-shape", "nearest-variant", "proxy")


def test_variant_choice_within_exact_class():
    plan = _plan("b3e10")      # stage 0: INCOH_DIRECT blk64 (EXACT class {row, blk64})
    groups, _ = bc.kernel_calls(plan)
    g0 = next(g for g in groups if g.get("stage") == 0)
    keys = bv.variant_keys({g0["id"]: {k: g0[k] for k in ("kernel", "variant", "impl", "device", "shape")}})
    assert len(keys) == 2
    pt = {}
    for sid, k in keys.items():
        pt[sid] = dict(k, unit="template", ns=1.0 if k["variant"] == "row" else 2.0)
    ch = bv.choose(plan, pt)
    assert ch[0]["variant"] == "row" and ch[0]["was"] == "blk64"
    p2 = bv.apply(plan, ch)
    assert p2["stages"][0]["combine"]["variant"] == "row" and plan["stages"][0]["combine"]["variant"] == "blk64"
    import copy
    old_incoh = copy.deepcopy(bv.IMPLS.get(("INCOH_DIRECT", "row")))
    bv.register_impl("INCOH_DIRECT", "row", "row_v2", owner="test")
    bv.register_impl("INCOH_DIRECT", "row", "cuda_row", owner="test", device="cuda")
    try:
        assert ("row", "row_v2", "cpu") in bv.candidates(g0)
        assert ("row", "cuda_row", "cuda") not in bv.candidates(g0)            # cpu only by default
        assert ("row", "cuda_row", "cuda") in bv.candidates(g0, devices=("cpu", "cuda"))
        kc = bv.variant_keys({g0["id"]: {k: g0[k] for k in ("kernel", "variant", "impl", "device", "shape")}},
                             devices=("cpu", "cuda"))
        gpu = [k for k in kc.values() if k["device"] == "cuda"]
        assert gpu and bc.shape_id("INCOH_DIRECT", "row", g0["shape"], "cuda_row", "cuda") in kc
        pt2 = dict(pt)
        pt2[bc.shape_id("INCOH_DIRECT", "row", g0["shape"], "cuda_row", "cuda")] = {"ns": 0.1, "unit": "template"}
        ch2 = bv.choose(plan, pt2, devices=("cpu", "cuda"))
        assert ch2[0]["device"] == "cuda" and bv.apply(plan, ch2)["meta"]["device"]["0"] == "cuda"
    finally:
        if old_incoh is None:
            bv.IMPLS.pop(("INCOH_DIRECT", "row"), None)
        else:
            bv.IMPLS[("INCOH_DIRECT", "row")] = old_incoh


def test_cuda_keys_are_refused_without_gpu_backend(ll):
    from vernier import bench_probes as bp
    # only meaningful without a usable GPU backend (GPU=1 build + device: CUDA keys are valid)
    if hasattr(ll.lib, "vn_gpu_available") and ll.lib.vn_gpu_available() == 1:
        pytest.skip("GPU backend available: CUDA keys are accepted")
    key = dict(SMALL[0], device="cuda")
    with pytest.raises(bp.ProbeError, match="no GPU backend"):
        bp.measure(ll, key, reps=1)
    assert bc.shape_id("x", "y", {"a": 1}) == bc.shape_id("x", "y", {"a": 1}, device="cpu") != \
        bc.shape_id("x", "y", {"a": 1}, device="cuda")


def test_run_report_machine_block(tmp_path, monkeypatch):
    """I9: the run report carries the machine fingerprint (+ ref score from a session record) and core-seconds."""
    from vernier import report, run as runmod
    from test_exec_run import mock_plan
    sess = tmp_path / "session.json"
    from vernier import prices
    fp = prices.machine_fingerprint()
    sess.write_text(json.dumps({"fingerprint": fp, "reference_score": 0.8}))
    res = runmod.run(mock_plan(), mock=True, uncertified=True, out_dir=tmp_path / "o", nthreads=1,
                     session_state=str(sess))
    rep = report.validate(json.loads((tmp_path / "o/run.report.json").read_text()))
    m = rep["machine"]
    assert m["fingerprint_id"] == fp["fingerprint_id"] and m["ref_score"] == 0.8 and m["cpu_changed"] is False
    c = rep["cost"]
    assert c["core_s"] >= 0 and c["threads"] == 1 and c["core_s_norm"] == pytest.approx(c["core_s"] * 0.8)
    assert list(c)[0] == "core_s"            # core-seconds first, b second
    from vernier import accept
    s = accept.t1_cost_summary([tmp_path / "o/run.report.json"])
    assert list(s)[:3] == ["n_boxes", "core_s_per_box", "core_s_per_box_1t"] and s["core_s_norm_per_box"] is not None
    del res


def test_key_importance_orders_by_share():
    panel = _synthetic_panel()
    pr = {"threads": {"1": _prices(panel["points"])}, "machine": {"fingerprint_id": "f"}, "reference": {"score": 1.0}}
    import tempfile
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(pr, f)
    imp = bench.key_importance(panel, f.name)
    assert set(imp) <= set(panel["shapes"]) and max(imp.values()) <= 1.0 + 1e-12
    pass_ids = [i for i, k in panel["shapes"].items() if k["kernel"] == "pass"]
    assert max(imp.get(i, 0) for i in pass_ids) > 0.5     # 1 ns per pass sample dominates the synthetic prices


def test_reference_score_gate_panel5():
    """PANEL-5: on the reference CPU a price table measured with a reference score < 2.5 is invalid (host
    contention passes the clock gate); a score not measured on the device (None) leaves the clock rule alone."""
    ds = bench.DeviceSession(bench.REF_DEVICE, log=lambda *a, **k: None)
    ds.readings = [{"khz": 4.0e6, "src": "worker"}, {"khz": 3.95e6, "src": "worker"}]
    assert ds.validity()["valid"] is True
    assert ds.validity(ref_score=None)["valid"] is True
    good, bad = ds.validity(ref_score=2.9), ds.validity(ref_score=1.2)
    assert good["valid"] is True and good["ref_score"] == 2.9 and "reference score" in good["rule"]
    assert bad["valid"] is False and bad["min_khz"] == 3.95e6
    ds.readings = [{"khz": 3.5e6, "src": "worker"}]
    assert ds.validity(ref_score=3.0)["valid"] is False   # the clock gate still applies
    other = bench.DeviceSession("cpu", log=lambda *a, **k: None)
    assert other.validity(ref_score=0.5)["valid"] is True  # no reference device: no gate
