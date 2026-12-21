# SPDX-License-Identifier: GPL-3.0-or-later
"""Production price rows: keys / regimes, de-dup, the stage price c(T, N, phi, bank) with the shared option, and
plan_wall_cost with rows attached (opt-in)."""
import json
from pathlib import Path

import pytest

from vernier import price_rows as PR, prices as P

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]
PLANS = sorted((ROOT / "tests/data/plans").glob("*.plan.json"))
ROWS = {"schema": PR.SCHEMA, "fingerprint": "test", "rows": [
    {"key": {"kernel": "INCOH_DIRECT", "variant": "child_batch", "scope": "list", "regime": "col1"}, "unit": "template",
     "model": {"a_ns": 10.0, "b_ns": 0.1, "x": "N"}},
    {"key": {"kernel": "INCOH_DIRECT", "variant": "child_batch", "scope": "list", "regime": "strips"},
     "unit": "template", "model": {"a_ns": 20.0, "b_ns": 0.6, "x": "N"}},
    {"key": {"kernel": "children", "variant": "fftgrid", "scope": "list", "regime": "inner"}, "unit": "child",
     "model": {"a_ns": 5.0, "b_ns": 0.0, "x": "1"}},
    {"key": {"kernel": "select", "variant": "*", "scope": "list", "regime": "*"}, "unit": "template+survivor",
     "model": {"a_ns": 0.05, "b_ns": 30.0, "x": "surv"}},
    {"key": {"kernel": "dedup", "variant": "incoherent", "scope": "list", "regime": "*"}, "unit": "ratio",
     "model": {"a_ns": 0.7, "b_ns": 0.8, "x": "children_per_parent"}},
    {"key": {"kernel": "shared", "variant": "*", "scope": "list", "regime": "*"}, "unit": "cell",
     "model": {"a_ns": 1.7, "b_ns": 0.015, "x": "N"}, "status": "placeholder"},
]}


def test_match_prefers_exact_key():
    r = PR._match(ROWS["rows"], "INCOH_DIRECT", "child_batch", "list", "strips")
    assert r["model"]["a_ns"] == 20.0
    assert PR._match(ROWS["rows"], "COH_SEGCOMB", "rec", "list", "fftgrid") is None


def test_dedup_bounds():
    assert abs(PR.dedup(ROWS["rows"], "incoherent", 0.0) - 0.7) < 1e-12
    assert PR.dedup(ROWS["rows"], "incoherent", 3.0) < PR.dedup(ROWS["rows"], "incoherent", 1.0) < 0.7
    assert PR.dedup(ROWS["rows"], "coherent", 3.0) == 1.0   # no row -> no de-dup


def test_stage_price_shared_wins_at_high_fill_only():
    kw = dict(N=128, cells=1e8, n_child=3e8, n_surv=1e5, lattice="fftgrid")
    hi = PR.stage_price(ROWS["rows"], "INCOH_DIRECT", "child_batch", "col1", n_tpl=0.8e8, phi=0.8, **kw)
    lo = PR.stage_price(ROWS["rows"], "INCOH_DIRECT", "child_batch", "col1", n_tpl=1e6, phi=0.01,
                        **dict(kw, n_child=3e6))
    assert hi["choice"] == "shared" and lo["choice"] == "list"
    # coherent stages never get the shared option
    assert PR.stage_price(ROWS["rows"], "COH_SEGCOMB", "rec", "fftgrid", N=8, cells=1e8, n_tpl=1e6)["shared"] is None


@pytest.mark.parametrize("path", PLANS[:6], ids=[p.name.split(".")[0] for p in PLANS[:6]])
def test_plan_cost_runs_and_rows_are_opt_in(path):
    plan = json.loads(path.read_text())
    tab = P.resolve_table(str(ROOT / "tests/data/prices/bench_baseline_ref.json"))
    assert P.table_has_kernels(tab)
    base = P.plan_wall_cost(plan, tab)
    assert base["pricing_mode"] == "kernels" and base.get("price_rows") is None
    t2 = P.attach_price_rows(tab, ROWS)
    wr = P.plan_wall_cost(plan, t2)
    assert wr["pricing_mode"] == "kernels+rows" and wr["core_s_raw"] > 0
    pc = PR.plan_cost(plan, tab, ROWS)
    assert abs(pc["core_s_raw"] - wr["core_s_raw"]) < 1e-9 * max(1.0, pc["core_s_raw"])
    keys = [PR.stage_key(plan, k) for k in range(len(plan["stages"]))]
    assert all(len(k) == 4 for k in keys) and keys[0][2] == "full"


def test_shipped_rows_load_and_fingerprint():
    import hashlib
    for name in ("rows-ref-r20.json", "rows-ref-mcfg.json"):
        doc = PR.load(ROOT / "python/vernier/data/prices" / name)
        body = json.dumps(doc["rows"], sort_keys=True, default=float)
        assert hashlib.sha256(body.encode()).hexdigest()[:12] == doc["fingerprint"]
        kinds = {r["key"]["kernel"] for r in doc["rows"]}
        assert {"INCOH_DIRECT", "children", "select", "dedup", "shared"} <= kinds
        assert doc["fftw_wisdom"]["keys"] == 83 and len(doc["fftw_wisdom"]["sha256"]) == 64


def test_wisdom_rows_scale_only_fft_rows():
    """Verify rows-ref-mcfg.json scales only pass / spectra / COH_SEGCOMB xfft rows with W/M factors."""
    import hashlib
    new = PR.load(ROOT / "python/vernier/data/prices/rows-ref-mcfg.json")
    body = json.dumps(new["rows"], sort_keys=True, default=float)
    assert hashlib.sha256(body.encode()).hexdigest()[:12] == new["fingerprint"]
    assert new["fftw_wisdom"]["keys"] == 83 and len(new["fftw_wisdom"]["sha256"]) == 64
    scaled = 0
    for r in new["rows"]:
        fft = r["key"]["kernel"] in ("pass", "spectra") or (r["key"]["kernel"] == "COH_SEGCOMB" and r["key"]["variant"] == "xfft")
        if r.get("scaled") and r["scaled"][-1]["how"].startswith("W/M"):
            assert fft and 0.5 < r["scaled"][-1]["factor"] < 1.05
            scaled += 1
    assert scaled >= 6


def test_tile_fixed_law_only_for_fd_fdd_tiled_plans():
    """fd / fdd-tiled plans price the fixed per-tile part (pass + spectra) as n_tiles x A + B x rows' value
    (calibrated on 23 reference tiles); plans without fd / fdd tiling are priced exactly as before."""
    import copy
    from vernier import planner_shapes as S
    tab = P.resolve_table(str(ROOT / "tests/data/prices/bench_baseline_ref.json"))
    rows = PR.default_rows()
    plan = json.loads((ROOT / "tests/data/plans/b1e12.plan.json").read_text())
    tc = S._tile_band_components(plan)
    assert tc["n_fd"] == 1 and tc["n_fdd"] == 1
    assert PR.plan_cost(plan, tab, rows)["tile_fixed"] is None
    q = copy.deepcopy(plan)
    q["prep"]["dechirp"] = "tile_centre"
    q["prep"]["tile"]["dfd"] = S._tile_band_components(q)["fd_s"] / 4.0
    S.conform_columns(q, exact=True)
    assert S._tile_band_components(q)["n_fd"] > 1
    c = PR.plan_cost(q, tab, rows)
    tf = c["tile_fixed"]
    assert tf is not None and tf["rows_s"] > 0.0
    assert tf["fixed_s"] == pytest.approx(tf["n_tiles"] * PR.TILE_FIXED_A_S + PR.TILE_FIXED_B * tf["rows_s"], rel=1e-12)
    assert c["pass_s"] + c["spectra_s"] == pytest.approx(tf["fixed_s"], rel=1e-9)


def test_tile_working_set_term_and_untiled_invariance():
    """Stage-0 INCOH_DIRECT full-bank working-set multiplier applies only to fd/fdd-tiled plans, increases
    monotonically across L2/L3 active sweep bytes W_act and fdd column spread c_fdd, and leaves untiled plans untouched."""
    import copy
    from vernier import planner_adapters as pa, planner_shapes as S
    tab = P.resolve_table(str(ROOT / "tests/data/prices/bench_baseline_ref.json"))
    rows = PR.default_rows()
    # Untiled plan: tile_ws must be None and cost unaffected
    untiled = json.loads((ROOT / "tests/data/plans/b1e10.plan.json").read_text())
    tc_u = S._tile_band_components(untiled)
    assert tc_u["n_fd"] == 1 and tc_u["n_fdd"] == 1
    assert PR.tile_working_set(untiled, tc=tc_u) is None
    assert PR.plan_cost(untiled, tab, rows)["tile_ws"] is None

    # Tiled N4 plan: multiplier rises across L3 (df=0.002 -> 0.015 -> 0.080) and with c_fdd (n_fdd=64 -> 8)
    from vernier import planner_atlas as _pa
    atlas = _pa.default_atlas_path()
    row = next(json.loads(l) for l in atlas.open() if '"smb-b2300_It_3Ct_dopt"' in l)
    row = dict(row, certified=True)
    p0 = pa.AtlasShapeAdapter(row["shape"]).evaluate(
        {"atlas_row": row}, 1e40, S.REF_BOX, S.REF_DATA_LAYOUT, P.resolve_table("paper-V2"),
        objective="b_incl", alpha=0.01, p_det=0.9, max_ram_bytes=None,
    )["plan"]
    tc0 = S._tile_band_components(p0)

    def tiled(n_fd, n_fdd, df):
        q = copy.deepcopy(p0)
        q["prep"]["dechirp"] = "tile_centre"
        q["prep"]["tile"]["dfd"] = tc0["fd_s"] / float(n_fd)
        q["prep"]["tile"]["dfdd"] = tc0["fdd_s"] / float(n_fdd) * (1.0 + 1e-9)
        q["prep"]["tile"]["df_hz"] = float(df)
        S.conform_columns(q, exact=True)
        return q

    w_sm = PR.tile_working_set(tiled(2048, 64, 0.002))
    w_md = PR.tile_working_set(tiled(2048, 64, 0.015))
    w_lg = PR.tile_working_set(tiled(2048, 64, 0.080))
    w_f8 = PR.tile_working_set(tiled(2048, 8, 0.015))
    assert 1.0 < w_sm["mult"] < w_md["mult"] < w_lg["mult"]
    assert w_f8["c_fdd"] > w_md["c_fdd"] and w_f8["mult"] > w_md["mult"]
    c_lg = PR.plan_cost(tiled(2048, 64, 0.080), tab, rows)
    assert c_lg["tile_ws"] is not None
    assert c_lg["tile_ws"]["scaled_s"] == pytest.approx(c_lg["tile_ws"]["base_s"] * c_lg["tile_ws"]["mult"], rel=1e-12)
    assert c_lg["per_stage"][0]["parts"]["combine"] == pytest.approx(c_lg["tile_ws"]["scaled_s"], rel=1e-12)
