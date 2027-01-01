# SPDX-License-Identifier: GPL-3.0-or-later
"""combine.blocktab (shared block table of a COH_SEGCOMB rec children stage, APPROXIMATE, opt-in):
decoder rules (C = plan.py), and a real-primitives run on synthetic noise: the option-off plan is untouched, the
table stage evaluates the same children, its statistics follow the exact ones (null law chi2_4N: same mean), and with
a fine table (P = 64) the final candidates are nearly the exact ones."""
import copy
import math
import sys
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel, plan as planmod
from vernier.run import run
from vernier.schema import SchemaError

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_exec_run import mock_plan  # noqa: E402


@pytest.fixture(scope="module", autouse=True)
def _offbin_audit_mode():
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery.
    Module scope: the module-scoped certificate fixtures run in audit mode too."""
    mp = pytest.MonkeyPatch()
    mp.setenv("VERNIER_OFFBIN", "off")
    yield
    mp.undo()



@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def bt_plan(P=8, shift="per_block", k=1, variant="rec"):
    p = mock_plan()
    p["stages"][1]["combine"]["variant"] = "rec"
    p["stages"][2]["combine"]["variant"] = "rec"
    p["stages"][k]["combine"]["variant"] = variant
    p["stages"][k]["combine"]["blocktab"] = {"P": P, "shift": shift}
    return p


def accepts(ll, p):
    try:
        lowlevel.Plan(ll, planmod.canonical_bytes(p))
        c = True
    except lowlevel.VernierError:
        c = False
    try:
        planmod.validate(p)
        py = True
    except SchemaError:
        py = False
    return c, py


def test_decoder_rules(ll):
    assert accepts(ll, bt_plan()) == (True, True)
    assert accepts(ll, bt_plan(shift="none")) == (True, True)
    assert accepts(ll, bt_plan(variant="sincos")) == (False, False)
    p = bt_plan()
    p["stages"][1]["combine"]["blocktab"]["Q"] = 1
    assert accepts(ll, p) == (False, False)
    p = bt_plan()
    p["stages"][1]["combine"]["blocktab"]["shift"] = "random"
    assert accepts(ll, p) == (False, False)


def noise_data(plan, tile, seed):
    """White Gaussian noise SFTs covering the tile's read band (unit PSD, toy timing tables)."""
    from vernier import bench_probes as bp
    T_sft = float(plan["data"]["T_sft"])
    w0, w1 = (float(x) for x in plan["data"]["window_gps"])
    n_sft = int(math.ceil(min(w1 - w0, float(plan["data"]["T_read"])) / T_sft))
    t0 = math.floor(max(w0, min(w1 - n_sft * T_sft, float(plan["box"]["ref_time_gps"]) - 0.5 * n_sft * T_sft)))
    lo, hi = float(tile["read_lo_hz"]) - 0.5, float(tile["read_hi_hz"]) + 0.5
    k0, nb = int(math.floor(lo * T_sft)) - 20, int(math.ceil((hi - lo) * T_sft)) + 40
    rng = np.random.default_rng(seed)
    sc = math.sqrt(T_sft / 4.0)
    arrays, timing = [], []
    for X, det in enumerate(plan["data"]["detectors"]):
        z = (rng.standard_normal((n_sft, nb)) + 1j * rng.standard_normal((n_sft, nb))) * sc
        arrays.append({"detector": det, "T_sft": T_sft, "k0": k0, "bins": z.astype(np.complex64),
                       "t_start": t0 + T_sft * np.arange(n_sft, dtype=np.float64), "sqrt_sn": None})
        timing.append(bp._timing(t0 - 1200.0, t0 + n_sft * T_sft + 1200.0, 3 + X))
    return {"source": "arrays", "arrays": arrays, "timing": timing, "noise": "known",
            "sqrt_sn_known": [1.0] * len(arrays), "detectors": list(plan["data"]["detectors"])}


@pytest.mark.timeout(300)
def test_real_run_on_off(tmp_path):
    base = mock_plan()
    base["prep"]["tile"]["df_hz"] = 0.01
    base["stages"][0]["select"]["cap"]["per_tile"] = 10 ** 9
    base["stages"][0]["bank"]["K_max"] = 10 ** 8
    base["stages"][0]["select"]["q"] = 0.02
    base["stages"][0]["select"]["x"] = 31.0
    base["stages"][1]["combine"]["variant"] = "rec"
    base["stages"][2]["combine"]["variant"] = "rec"
    base["stages"][1]["select"] = {"kind": "fixed", "x": 0.0}  # every stage-1 child survives: compare all stats
    ll = lowlevel.load()
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(base))
    data = noise_data(base, cp.tile(0), seed=7)
    off = run(base, data, uncertified=True, nthreads=2, out_dir=tmp_path / "off", tiles=[0])
    ps_off = off.report["conformance"]["per_stage"]
    for P, tol, extra in ((8, 0.02, {}), (64, 0.02, {}), (8, 0.0, {"hr_fd": 1e-30})):
        p = copy.deepcopy(base)
        p["stages"][1]["combine"]["blocktab"] = dict({"P": P, "shift": "per_block"}, **extra)
        on = run(p, data, uncertified=True, nthreads=2, out_dir=tmp_path / f"on{P}{len(extra)}", tiles=[0])
        ps_on = on.report["conformance"]["per_stage"]
        assert ps_on[1]["evaluated"] == ps_off[1]["evaluated"] > 1000
        c_off, c_on = off.candidates, on.candidates
        if extra:
            # drift bound below every run's half-range: every run falls back to the exact kernel
            # (exact kernel on a sub-list: same templates, fp32 rounding of the batch composition only)
            assert c_off["chain"].shape == c_on["chain"].shape
            # runs whose children all share one fd (half-range 0, at the box edge) still use the table
            close = np.isclose(c_off["chain"], c_on["chain"], rtol=1e-5, atol=0).all(1)
            assert close.mean() > 0.85 > 0.5 > close_tab, (close.mean(), close_tab)
            continue
        if P == 8:
            close_tab = np.isclose(c_off["chain"], c_on["chain"], rtol=1e-5, atol=0).all(1).mean()
        a = np.sort(c_off["chain"][:, 1])
        b = np.sort(c_on["chain"][:, 1])
        assert a.size == b.size > 0
        # genuine block 2F reads: same null level (the mock plan's wide child windows add a drift mismatch, so the
        # tolerance is loose; the design-level checks were made offline)
        assert abs(b.mean() / a.mean() - 1.0) < tol


def test_apply_helper():
    from vernier import blocktab
    p = mock_plan()
    with pytest.raises(ValueError):
        blocktab.apply(p)  # G = 12 < 16 and 2-D windows: not eligible
    p["stages"][1]["combine"].update(variant="rec", G=24)
    p["stages"][1]["T"] = 24 * 7200.0
    p["stages"][1]["bank"].update(win=[2, 1, 1], step=[1e-6, 1e-12, 1e-19])
    k = blocktab.eligible_stage(p)
    assert k == 1
    q = blocktab.apply(p, P=8)
    bt = q["stages"][1]["combine"]["blocktab"]
    assert bt == {"P": 8, "shift": "per_block", "hr_fd": 2e-12, "hr_fdd": 2e-19}
    assert "blocktab" not in p["stages"][1]["combine"]


def test_default_P_is_16(ll):
    """Without "P" the decoder uses 16 cells per 1/T_k (same wall time as 8, half the certificate cost)."""
    p = bt_plan()
    del p["stages"][1]["combine"]["blocktab"]["P"]
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert cp.stage(1).combine.bt_P == 16
    import inspect
    from vernier import blocktab
    assert inspect.signature(blocktab.apply).parameters["P"].default == 16


def test_blocktab_needs_drift_bounds_to_certify():
    """Without drift bounds the reference-drift error is unbounded: such plans stay uncertifiable (fail closed)."""
    from vernier import cert
    reasons = planmod.uncertifiable_reasons(bt_plan())
    assert any("blocktab" in r for r in reasons)
    with pytest.raises(ValueError, match="blocktab"):
        cert.certify(bt_plan())


@pytest.mark.gpu
@pytest.mark.timeout(300)
def test_blocktab_gpu_backend(tmp_path):
    """A block-table plan is GPU-eligible: the whole-tile GPU executor runs the block-table stage in its host loop
    and must keep host spectra for it (it once read a 64-byte device-only placeholder: heap corruption). Same
    templates evaluated per stage as the CPU run, candidates equal within GPU rounding."""
    ll = lowlevel.load()
    if not ll.lib.vn_gpu_available():
        pytest.skip("libvernier built without GPU=1 or no CUDA device available")
    base = mock_plan()
    base["prep"]["tile"]["df_hz"] = 0.01
    base["stages"][0]["select"]["cap"]["per_tile"] = 10 ** 9
    base["stages"][0]["bank"]["K_max"] = 10 ** 8
    base["stages"][0]["select"]["q"] = 0.02
    base["stages"][0]["select"]["x"] = 31.0
    base["stages"][1]["combine"]["variant"] = "rec"
    base["stages"][2]["combine"]["variant"] = "rec"
    p = copy.deepcopy(base)
    p["stages"][1]["combine"]["blocktab"] = {"P": 16, "shift": "per_block"}
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    assert ll.lib.vn_gpu_plan_eligible(cp.ptr) == 1
    data = noise_data(p, cp.tile(0), seed=7)
    rg = run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "g", tiles=[0], backend="gpu")
    rc = run(p, data, uncertified=True, nthreads=1, out_dir=tmp_path / "c", tiles=[0], backend="avx2")
    eg = [c["evaluated"] for c in rg.report["conformance"]["per_stage"]]
    ec = [c["evaluated"] for c in rc.report["conformance"]["per_stage"]]
    assert eg == ec
    kg = {(round(float(a), 9), float(b), float(d)): float(s) for a, b, d, s in
          zip(rg.candidates["f"], rg.candidates["fd"], rg.candidates["fdd"], rg.candidates["stat"])}
    kc = {(round(float(a), 9), float(b), float(d)): float(s) for a, b, d, s in
          zip(rc.candidates["f"], rc.candidates["fd"], rc.candidates["fdd"], rc.candidates["stat"])}
    common = set(kg) & set(kc)
    assert len(common) >= 0.99 * max(len(kg), len(kc)) > 100
    assert max(abs(kg[k] - kc[k]) / abs(kc[k]) for k in common) < 1e-3


def _coh_cert_plan():
    """test_cert_core's compact certifiable plan with stage 1 as a COH_SEGCOMB rec stage (N 4 x G 4) on complex
    fstat_seg spectra, the stage kind blocktab applies to."""
    from test_cert_core import _compact_cert_plan
    from vernier import cert as C
    p, tab = _compact_cert_plan()
    T_seg = 3600.0
    p["spectra"].append({"id": "s1", "kind": "fstat_seg", "emit": "complex", "T_seg": T_seg,
                         "segments": {"select": "all", "count": 16}, "P": 4, "cols": {"fd": 1}, "pad_bins": 4})
    st = p["stages"][1]
    st.update(T=4 * T_seg, N=4, spectra="s1")
    st["combine"] = {"kind": "COH_SEGCOMB", "variant": "rec", "G": 4}
    st["select"] = dict(st["select"], dof=16, x=C.final_threshold(1e8, 16, 0.01))
    return p, tab


@pytest.mark.timeout(300)
def test_certify_applies_capture_term():
    """The public certifier scales the blocktab stage's non-centrality by kappa = sinc^2(pi / (2P)) x drift term:
    D_with < D_without, D_with >= sqrt(kappa) D_without (only one stage is scaled), meta records kappa."""
    import math
    from vernier import blocktab, cert
    base, tab = _coh_cert_plan()
    ref = cert.certify(base, price_table=tab)
    D0 = float(ref["power"]["D_P"])
    assert "blocktab" not in ref["meta"]
    for P in (1, 16):
        p = copy.deepcopy(base)
        p["stages"][1]["combine"]["blocktab"] = {"P": P, "shift": "per_block", "hr_fd": 1e-12, "hr_fdd": 1e-20}
        assert planmod.uncertifiable_reasons(p) == []
        kap, rec = blocktab.stage_capture(p, 1)
        w = 0.5 / P
        assert rec["freq"] == pytest.approx((math.sin(math.pi * w) / (math.pi * w)) ** 2)
        assert 0.0 < kap <= rec["freq"] and rec["drift"] <= 1.0
        c = cert.certify(p, price_table=tab)
        D1 = float(c["power"]["D_P"])
        assert c["meta"]["blocktab"][0]["retained"] == pytest.approx(kap)
        assert D1 <= D0                                    # P 16: below the 0.01 floor on this non-binding stage
        assert D1 >= math.sqrt(kap) * D0 - 0.011          # one 0.01 floor step
        if P == 1:
            assert D1 <= D0 - 0.02                         # sinc^2(pi/2) = 0.405 on that stage: a visible loss


def test_adapter_certificate_scales_depth():
    """Atlas-adapter certificates (row depth from the family certifier) are scaled by sqrt(prod kappa)."""
    import math
    from vernier import blocktab, planner_adapters as pa, planner_shapes as ps
    p, tab = _coh_cert_plan()
    c0 = pa._build_certificate(p, ps.REF_DATA_LAYOUT, 40.0, 1e12, 1e12, tab)
    q = copy.deepcopy(p)
    q["stages"][1]["combine"]["blocktab"] = {"P": 1, "shift": "per_block", "hr_fd": 1e-12, "hr_fdd": 1e-20}
    c1 = pa._build_certificate(q, ps.REF_DATA_LAYOUT, 40.0, 1e12, 1e12, tab)
    kap = blocktab.stage_capture(q, 1)[0]
    assert float(c0["power"]["D_P"]) == pytest.approx(40.0)
    assert float(c1["power"]["D_P"]) == pytest.approx(math.floor(40.0 * math.sqrt(kap) * 100) / 100, abs=1e-9)
    mb = c1["meta"]["blocktab"]
    assert mb["D_without"] == pytest.approx(40.0) and mb["factor_lambda"] == pytest.approx(kap)


@pytest.fixture(autouse=True)
def _certaudit_constant_rate_law(monkeypatch):
    # The fixtures compared here (tests/unit/test_cert_data/stored_designs.json, constant-depth adapter fixtures) are
    # historic certificates of the constant-rate stage law, not atlas rows: they reproduce under VERNIER_WINDOW_ANTENNA=off.
    # (The atlas itself was regenerated under C-4 + C-5; regenerating these fixtures is a follow-up.)
    monkeypatch.setenv("VERNIER_WINDOW_ANTENNA", "off")
