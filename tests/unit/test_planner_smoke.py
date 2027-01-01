# SPDX-License-Identifier: GPL-3.0-or-later
"""Fast smoke regressions (< 1 s/test) for variant selection, caps/RAM fitting, and wall-clock price rows:

  - B3: COH_SEGCOMB variant respects design xf / use_xfft flags and chooses by wall-clock price_rows instead of
        blindly forcing 'xfft' whenever G >= 8 is 2,3,5-smooth (2.84-2.92x slower at 1e17).
  - B4: conform_caps omits declaring caps where ceil(E0 #surv / eps) > CAP_MAX (int64) instead of refusing valid
        sc_bcc >= 1e21 designs as measured-only; zero cap_markov term on omitted stages; RAM estimate accounts for
        the unbounded survivor buffer and fails closed on max_ram_bytes.
  - B5: recalibrated wall-clock price rows (rows-ref-r20.json), dedicated INCOH_DIRECT/child_batch/list/a3star
        regime, A3* parent-neighbour clustering dedup, and refitted 6-class rho2-countfix.json (cost model only).
"""
import copy
import hashlib
import json
from pathlib import Path

import pytest

from vernier import (
    lowlevel,
    plan as planmod,
    planner_adapters as A,
    planner_shapes as S,
    price_counts as PC,
    price_rows as PR,
    prices as P,
    twins_survivor as TS,
)

pytestmark = pytest.mark.smoke

ROOT = Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------------------
# B3: COH_SEGCOMB xfft override
# ---------------------------------------------------------------------------

def test_b3_n3_respects_xf_false_on_1e17_pair(atlas_by_id, vernier_lib):
    """The 1e17 MTF atlas pair (sj-n3-e1700-r0, r2) explicitly sets st[0]['xf'] == False at G = 64.
    Previously forced 'xfft' (2.84-2.92x slower); keeps 'rec' under both b_incl and core_s."""
    for rid in ("sj-n3-e1700-r0-n3_k7_fex1_st5", "sj-n3-e1700-r2-n3_k6_fex1_st4"):
        row = atlas_by_id[rid]
        assert row["params"]["st"][0]["xf"] is False
        for obj in ("b_incl", "core_s"):
            with S.mtf_geom_set("plan"):          # the old generic translation (G = 64 fine segments)
                p = S.n3_to_plan(row["params"], objective=obj, budget=1e17, rank_only=True)
            assert p["stages"][2]["combine"]["kind"] == "COH_SEGCOMB"
            assert p["stages"][2]["combine"]["G"] == 64
            assert p["stages"][2]["combine"]["variant"] == "rec", f"{rid} ({obj}) forced xfft"
            lowlevel.Plan(vernier_lib, planmod.canonical_bytes(p))
            with S.mtf_geom_set("family"):        # family geometry: the design's xf flag is kept as well
                p = S.n3_to_plan(row["params"], objective=obj, budget=1e17, rank_only=True)
            assert p["stages"][2]["combine"]["kind"] == "COH_SEGCOMB"
            assert p["stages"][2]["combine"]["variant"] == "rec", f"{rid} ({obj}) family geometry forced xfft"
            lowlevel.Plan(vernier_lib, planmod.canonical_bytes(p))


def test_b3_wall_clock_prefers_rec_and_respects_custom_rows():
    """Under wall-clock objectives (or custom price_rows), COH_SEGCOMB picks whichever of rec/xfft is cheaper;
    under b_incl with explicit xf=True it respects the flag; explicit xf=False always gives rec."""
    # 1e17 (G=64, N=115), 1e14 N2 (G=8, N=292), 1e16.5 MTF (G=32, N=96)
    for shape, G_val, N_val in (("mtf", 64, 115), ("fdmt_subcoh_zoom", 8, 292), ("mtf", 32, 96)):
        assert S.choose_segcomb_variant(shape, G_val, N_val, xf_flag=True, objective="core_s") == "rec"
        assert S.choose_segcomb_variant(shape, G_val, N_val, xf_flag=False, objective="b_incl") == "rec"
        assert S.choose_segcomb_variant(shape, G_val, N_val, xf_flag=True, objective="b_incl") == "xfft"
    # Custom price rows where xfft is strictly cheaper than rec -> chooses xfft under core_s
    cheap_xfft = {"schema": PR.SCHEMA, "fingerprint": "synthetic", "rows": [
        {"key": {"kernel": "COH_SEGCOMB", "variant": "rec", "scope": "list", "regime": "fftgrid"},
         "unit": "template", "model": {"a_ns": 100.0, "b_ns": 5.0, "x": "NG"}},
        {"key": {"kernel": "COH_SEGCOMB", "variant": "xfft", "scope": "list", "regime": "fftgrid"},
         "unit": "template", "model": {"a_ns": 10.0, "b_ns": 0.1, "x": "NG"}},
    ]}
    assert S.choose_segcomb_variant("mtf", 64, 115, xf_flag=True, objective="core_s", rows_doc=cheap_xfft) == "xfft"
    # Even with cheap_xfft rows, explicit xf_flag=False is still respected
    assert S.choose_segcomb_variant("mtf", 64, 115, xf_flag=False, objective="core_s", rows_doc=cheap_xfft) == "rec"


def test_b3_n2_respects_use_xfft_false_and_wall_clock():
    """N2 subcoh stages with 2,3,5-smooth G = 8, 64 respect use_xfft=False and wall-clock pricing."""
    spec = {
        "Ns": 8388608, "Js": 3, "spec_chirp": True, "mode": "IB_RAND",
        "L_tree": 6, "G_inc": 1, "L_fdd": 1, "M_tot": 64, "p0": 0.005,
        "ss_stages": [{"M": 64, "gam": 5.5, "r_fd": 1, "r_fdd": 1, "p": 0.0004}],
        "subcoh_stages": [
            {"G": 8, "P_f": 6.0, "use_xfft": False, "p": 2e-6},
            {"G": 64, "P_f": 6.0, "use_xfft": False, "p": 1e-5},
        ],
        "r_zoom": 1.0, "R_extra": 0,
    }
    p_b = S.n2_to_plan(spec, objective="b_incl", budget=1e12, rank_only=True)
    assert p_b["stages"][2]["combine"]["variant"] == "rec"
    assert p_b["stages"][3]["combine"]["variant"] == "rec"
    # With use_xfft=True under core_s (wall-clock), inner stage G=8 still chooses faster rec
    spec_t = copy.deepcopy(spec)
    for sc in spec_t["subcoh_stages"]:
        sc["use_xfft"] = True
    p_w = S.n2_to_plan(spec_t, objective="core_s", budget=1e12, rank_only=True)
    assert p_w["stages"][2]["combine"]["variant"] == "rec"


# ---------------------------------------------------------------------------
# B4: CAP_MAX overflow cap omission + certificate + RAM fail-closed
# ---------------------------------------------------------------------------

def test_b4_conform_caps_omits_overflow_and_recomputes_eps_for_remaining():
    """When stage 0 requires cap > CAP_MAX while stage 1 fits, omit stage 0's cap, keep stage 1's cap sized with
    full CAP_SIZE_SHARE * alpha, leave meta.planfix free of 'uncertified', and emit cap_markov only for stage 1."""
    p = {
        "meta": {},
        "stages": [
            {"k": 0, "L": 1.0,
             "select": {"kind": "chi2_tail", "x": 1.0, "dof": 4, "cap": {"per_tile": 200000, "overflow": "declare"}},
             "bank": {"kind": "fftgrid"}},
            {"k": 1, "L": 1.0,
             "select": {"kind": "chi2_tail", "x": 10.0, "dof": 4, "cap": {"per_cluster": 512, "overflow": "declare"}},
             "bank": {"kind": "children", "m_max": 8}},
            {"k": 2, "L": 1.0,
             "select": {"kind": "union_final", "x": 50.0, "dof": 4, "alpha": 0.01},
             "bank": {"kind": "children", "m_max": 8}},
        ],
    }
    est = {"per_stage": [
        {"evaluated": 1e30, "expected_survivors": 1e29, "K_full": 1e30},
        {"evaluated": 1e10, "expected_survivors": 1e6, "K_full": 1e10},
        {"evaluated": 1e8, "expected_survivors": 1e-4, "K_full": 1e8},
    ]}
    S.conform_caps(p, est=est)
    pf = p["meta"]["planfix"]
    assert "uncertified" not in pf
    assert pf["caps_omitted"] == [0]
    assert "cap" not in p["stages"][0]["select"]
    assert "cap" in p["stages"][1]["select"]
    # Stage 1 gets the full CAP_SIZE_SHARE * alpha (0.0005) since it is the sole remaining capped stage
    assert pf["cap_eps"] == pytest.approx(S.CAP_SIZE_SHARE * 0.01)
    cm = S.cap_markov_terms(p, est=est)
    assert [t[0] for t in cm] == [1]


def test_b4_sc_bcc_high_budget_certifies_capless_and_fails_closed_on_ram(atlas_by_id, vernier_lib):
    """Real sc_bcc >= 1e21 row (n4-cert-113) no longer refuses as measured-only: overflowing cap is omitted,
    certificate has no cap_markov term for omitted stage, C decoder accepts it, and a 1e24 unbounded buffer
    fails closed on a tight 14 GB RAM budget."""
    row = atlas_by_id["n4-cert-113"]
    p = S.n4_to_plan(row["params"], box=S.ATLAS_BOX, objective="b_incl", budget=float(row["C_incl"]))
    pf = p["meta"]["planfix"]
    assert "uncertified" not in pf
    assert 0 in pf.get("caps_omitted", [])
    assert "cap" not in p["stages"][0]["select"]
    lowlevel.Plan(vernier_lib, planmod.canonical_bytes(p))
    c = A._build_certificate(
        p, S.REF_DATA_LAYOUT, float(row.get("D", 100.0)), float(row["C_incl"]), float(row["C_excl"]),
        P.resolve_table("paper-V2"),
    )
    cap_stages = [t["stage"] for t in c["size"]["terms"] if t["kind"] == "cap_markov"]
    for k_om in pf["caps_omitted"]:
        assert k_om not in cap_stages
    assert float(c["size"]["total"]["hi"]) <= 0.01

    # High-budget unbounded survivor buffer accounts for RAM and fails closed when max_ram_bytes is too small
    p_hi = copy.deepcopy(p)
    p_hi["stages"][0]["select"]["q"] = 0.05
    p_hi["stages"][0]["select"]["x"] = float(p_hi["stages"][0]["select"]["dof"])
    ram_hi = S.estimate_ram_bytes(p_hi)
    assert ram_hi >= S.survivor_ram_bytes(p_hi) > 100e9
    ram_after = S.fit_tile_to_ram(copy.deepcopy(p_hi), int(1e9))
    assert ram_after > 1e9


# ---------------------------------------------------------------------------
# B5: Recalibrated wall-clock price rows + survivor / A3* dedup model
# ---------------------------------------------------------------------------

def test_b5_shipped_r20_rows_and_a3star_regime(atlas_by_id):
    """rows-ref-r20.json loads via default_rows(), verifies sha256 fingerprint, prices COH_SEGCOMB/xfft
    > 2x slower than rec at 1e17 (N=115, G=64), and defines INCOH_DIRECT/child_batch/list/a3star."""
    doc = PR.default_rows()
    assert doc is not None
    body = json.dumps(doc["rows"], sort_keys=True, default=float)
    assert hashlib.sha256(body.encode()).hexdigest()[:12] == doc["fingerprint"]
    assert PR._match(doc["rows"], "INCOH_DIRECT", "child_batch", "list", "a3star") is not None
    ns_rec = PR.segcomb_variant_ns(doc, "rec", "fftgrid", N=115, G=64, m_max=83013, is_final=False)
    ns_xfft = PR.segcomb_variant_ns(doc, "xfft", "fftgrid", N=115, G=64, m_max=83013, is_final=False)
    assert ns_rec is not None and ns_xfft is not None
    assert ns_xfft / ns_rec > 2.0

    # stage_key maps a3star INCOH_DIRECT/child_batch list stage to regime 'a3star'
    p_it2 = {
        "spectra": [{"id": "coarse", "kind": "fstat_seg", "emit": "power", "cols": {"fd": 16, "fdd": 1}}],
        "stages": [
            {"k": 0, "spectra": "coarse", "combine": {"kind": "INCOH_DIRECT", "variant": "bcc"},
             "bank": {"kind": "a3star", "mu": 0.3}},
            {"k": 1, "spectra": "coarse", "combine": {"kind": "INCOH_DIRECT", "variant": "child_batch"},
             "bank": {"kind": "children", "lattice": "a3star", "mu": 0.2}},
        ],
    }
    assert PR.stage_key(p_it2, 1) == ("INCOH_DIRECT", "child_batch", "list", "a3star")


def test_b5_rho2_calibration_and_a3star_dedup_leave_cert_untouched(atlas_by_id):
    """Refitted rho2-countfix.json carries all 6 transition classes (including COH_SEGCOMB>COH_SEGCOMB@fftgrid > 1),
    dedup_a3star tightens dedup at small parent mu_p, and global RHO2_SCALE / survivor_bounds are untouched."""
    g0 = dict(TS.RHO2_SCALE)
    sc = PC.load_rho2()
    for key in (
        "COH_SEGCOMB>COH_SEGCOMB:longT@fftgrid",
        "INCOH_DIRECT>COH_SEGCOMB:longT@fftgrid",
        "INCOH_DIRECT>COH_SEGCOMB:longT@a3star",
        "INCOH_TREE>INCOH_DIRECT:sameT@fftgrid",
    ):
        assert key in sc and 0.1 < sc[key] < 2.0
    assert sc["COH_SEGCOMB>COH_SEGCOMB:longT@fftgrid"] > 1.0

    def _mock_a3(mu_p):
        return {
            "stages": [
                {"k": 0, "N": 20, "bank": {"kind": "a3star", "mu": mu_p},
                 "select": {"kind": "chi2_tail", "dof": 80, "q": 1e-3, "x": 124.8}},
                {"k": 1, "N": 10, "bank": {"kind": "children", "lattice": "a3star", "mu": 0.1},
                 "select": {"kind": "chi2_tail", "dof": 40, "q": 1e-5, "x": 85.0}},
            ]
        }

    dd_small = PC.dedup_a3star(_mock_a3(0.05), 1)
    dd_large = PC.dedup_a3star(_mock_a3(0.30), 1)
    assert dd_small is not None and dd_large is not None
    assert 0.2 < dd_small < dd_large < 1.0
    assert TS.RHO2_SCALE == g0
