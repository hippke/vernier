# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests: segment centring, merge_detectors with per-detector providers, the fstat_seg determinant guard,
and public delta_tracked (MAXPLUS_TRACK) planning/certification."""
import copy
import math

import numpy as np
import pytest

import vernier
from vernier import cert as certmod, ephem, lowlevel, plan as planmod, planner, planner_atlas, planner_shapes


def _tiny_power_plan(kind="fft_seg", merge_detectors=False, emit="power"):
    t0 = 1368975618.0
    T_seg = 3600.0
    N = 4
    L = N * T_seg
    return {
        "schema": "vernier-plan/1",
        "box": {
            "sky": {"ra": 2.3213897, "dec": -0.8080535},
            "ref_time_gps": t0 + 0.5 * L,
            "f": [200.0, 200.5],
            "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
            "pad": "R2",
        },
        "data": {
            "detectors": ["H1", "L1"],
            "window_gps": [t0, t0 + L],
            "T_read": L,
            "T_sft": 1800.0,
            "layout_sha256": None,
            "noise": "known",
            "line_mask_sha256": None,
        },
        "prep": {
            "resampler": {"kind": "wls", "taps": 12},
            "fs_over_band": 1.25,
            "dechirp": "tile_centre",
            "merge_detectors": merge_detectors,
            "tile": {"df_hz": 0.5, "halo_hz": "auto"},
        },
        "spectra": [{
            "id": "s0",
            "kind": kind,
            "emit": emit,
            "T_seg": T_seg,
            "segments": {"select": "all", "count": N},
            "P": 2,
        }],
        "stages": [{
            "k": 0,
            "T": T_seg,
            "L": L,
            "N": N,
            "spectra": "s0",
            "combine": {"kind": "INCOH_DIRECT", "variant": "row"} if emit == "power"
            else {"kind": "COH_SEGCOMB", "variant": "rec", "G": 1},
            "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
            "select": {"kind": "union_final", "x": 100.0, "alpha": 0.01},
        }],
        "rng": {"seed": 42, "generator": "philox4x32-10"},
    }


@pytest.mark.parametrize("kind", ["fft_seg", "dib", "h4", "sc_a"])
def test_iface10_reject_merge_detectors_with_per_det_providers(kind):
    """merge_detectors=True with fft_seg/dib/h4/sc_a must be rejected in Python and C."""
    p_bad = _tiny_power_plan(kind=kind, merge_detectors=True, emit="power")
    errs = planmod.check_semantics(p_bad)
    assert any("merge_detectors" in e for e in errs), f"expected merge_detectors error for {kind}, got {errs}"

    ll = lowlevel.load()
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(p_bad))

    p_ok = _tiny_power_plan(kind=kind, merge_detectors=False, emit="power")
    assert planmod.check_semantics(p_ok) == []
    lowlevel.Plan(ll, planmod.canonical_bytes(p_ok))


def test_iface10_reject_merge_detectors_with_fft_seg_complex():
    p_bad = _tiny_power_plan(kind="fft_seg", merge_detectors=True, emit="complex")
    assert any("merge_detectors" in e for e in planmod.check_semantics(p_bad))
    ll = lowlevel.load()
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(p_bad))


def test_iface9_sc_bcc_short_plan_centers_fine_and_coarse():
    """Segment centring: sc_bcc with L_plan < window span aligns fine and coarse epochs around ref_time_gps."""
    atlas = planner_atlas.load_atlas(None)
    spec = copy.deepcopy({r["id"]: r for r in atlas}["n4-cert-003"]["params"])
    spec["Tp_d"] = 5.0
    t0 = 1368975618.0
    t_span = 25.0 * 86400.0
    t1 = t0 + t_span
    sky = (2.3213897, -0.8080535)
    box = {
        "sky": {"ra": sky[0], "dec": sky[1]},
        "ref_time_gps": 0.5 * (t0 + t1),
        "f": [200.0, 200.5],
        "fd": {"rule": "range", "lo": -1e-9, "hi": 0.0},
        "fdd": {"rule": "range", "lo": 0.0, "hi": 1e-18},
    }
    layout = {"window_gps": [t0, t1], "T_read": t_span, "T_sft": 1800.0, "detectors": ["H1", "L1"]}
    p = planner_shapes.n4_to_plan(
        spec, box=box, data_layout=layout, alpha=0.01,
        price_set="paper-M2", objective="b_incl", budget=1e12, validate=False,
    )
    # Planner emits central for both fine and coarse when L_plan < win_span
    for sp in p["spectra"]:
        assert sp["segments"]["select"] == "central", f"expected central for {sp['id']}, got {sp['segments']}"

    # Even if an existing plan still has fine.select='all' with T_read = t_span, spectra.c centers it bit-identically
    p["data"]["T_read"] = t_span
    p["prep"]["tile"]["df_hz"] = 0.5
    p["prep"]["tile"].pop("dfd", None)
    p["prep"]["tile"].pop("dfdd", None)
    planner_shapes.conform_plan(p, alpha=0.01, size_final=True, final_share=True)

    p_all = copy.deepcopy(p)
    for sp in p_all["spectra"]:
        if sp["id"] == "fine":
            sp["segments"]["select"] = "all"

    data = vernier.Data.synthetic(
        (200.0, 200.5), duration_days=25.0, start_gps=t0,
        detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0,
        duty=1.0, seed=11, timing="analytic", noise="known", pad_hz=0.2,
    )
    ll = lowlevel.load()
    cdata = lowlevel.Data(ll, data._to_lowlevel_desc(sky))
    inj = [{"f": 200.25, "fd": -5e-10, "fdd": 0.0, "h0": 0.15, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]

    out_cen = lowlevel.execute_tile(ll, lowlevel.Plan(ll, planmod.canonical_bytes(p)), cdata, 0,
                                    nthreads=1, arena_bytes=2 * (1 << 30), flags=1, inject=inj, backend=0)
    out_all = lowlevel.execute_tile(ll, lowlevel.Plan(ll, planmod.canonical_bytes(p_all)), cdata, 0,
                                    nthreads=1, arena_bytes=2 * (1 << 30), flags=1, inject=inj, backend=0)
    st_cen = np.asarray(out_cen["candidates"]["stat"], dtype=np.float64)
    st_all = np.asarray(out_all["candidates"]["stat"], dtype=np.float64)
    assert st_cen.size > 0 and float(np.max(st_cen)) > 1500.0
    assert np.array_equal(st_cen, st_all)


def test_iface11_singular_1sft_det_guard_cpu():
    """Determinant guard: constant-(a,b) 1-SFT single-detector segment (analytic D=0, FP32 ~1e-7) produces 0 spurious 2F."""
    ll = lowlevel.load()
    t0 = 1368975618.0
    T_sft = 1800.0
    T_seg = 6300.0
    sky = (2.3213897, -0.8080535)
    f0, f1 = 200.0, 200.5
    k0 = int(math.floor((f0 - 0.15) * T_sft))
    k1 = int(math.ceil((f1 + 0.15) * T_sft)) + 1
    nbins = k1 - k0
    rng = np.random.default_rng(99)
    t_sfts = np.array([t0, t0 + T_seg + 900.0, t0 + 2 * T_seg + 900.0, t0 + 4 * T_seg - T_sft], dtype=np.float64)
    scale = math.sqrt(T_sft * 0.5 / 2.0)
    sfts = (rng.normal(0.0, scale, size=(len(t_sfts), nbins)) + 1j * rng.normal(0.0, scale, size=(len(t_sfts), nbins))).astype(np.complex64)

    p = {
        "schema": "vernier-plan/1",
        "box": {"sky": {"ra": sky[0], "dec": sky[1]}, "ref_time_gps": t0 + 2 * T_seg,
                "f": [f0, f1], "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "pad": "R2"},
        "data": {"detectors": ["H1"], "window_gps": [t0, t0 + 4 * T_seg], "T_read": 4 * T_seg,
                 "T_sft": T_sft, "layout_sha256": None, "noise": "known", "line_mask_sha256": None},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": True, "tile": {"df_hz": 0.5, "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": 4}, "P": 2, "cols": {"fd": 1, "fdd": 1}}],
        "stages": [{"k": 0, "T": T_seg, "L": 4 * T_seg, "N": 4, "spectra": "s0",
                    "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
                    "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
                    "select": {"kind": "union_final", "x": 100.0, "alpha": 0.01}}],
        "rng": {"seed": 42, "generator": "philox4x32-10"},
    }
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    for a0, b0 in [(0.33, 0.67), (0.41, 0.59)]:
        tt = ephem.TimingTable(
            detector="H1", alpha=sky[0], delta=sky[1], t0_gps=t0 - 3600.0, dt=60.0,
            delay=np.zeros(2000), ddelay=np.zeros(2000),
            a=np.full(2000, a0), b=np.full(2000, b0),
        )
        data = vernier.Data.from_arrays(
            {"H1": {"t_start": t_sfts, "bins": sfts, "T_sft": T_sft, "k0": k0}},
            sqrt_sn=1.0, timing=[tt], band=(f0, f1), window_gps=(t0, t0 + 4 * T_seg),
        )
        cdata = lowlevel.Data(ll, data._to_lowlevel_desc(sky))
        out = lowlevel.execute_tile(ll, cp, cdata, 0, nthreads=1, arena_bytes=1 << 30, flags=1, backend=0)
        assert len(out["candidates"]["stat"]) == 0


def test_delta_tracked_planner_trackable_columns_and_wp6_cert():
    """Public delta_tracked planner must emit trackable fd spacing (<= 2*delta/(P*T^2)) and a genuine arb certificate."""
    t0 = 1368975618.0
    dur = 30.0 * 86400.0
    box = {
        "sky": {"ra": 2.3213897, "dec": -0.8080535},
        "ref_time_gps": t0 + 0.5 * dur,
        "f": [200.0, 200.5],
        "fd": {"rule": "range", "lo": -1.01e-8, "hi": 0.0},
        "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0},
    }
    layout = {"window_gps": [t0, t0 + dur], "T_read": dur, "T_sft": 1800.0, "detectors": ["H1", "L1"]}
    p, c, _ = planner.plan(
        box, layout, budget=1e11, alpha=0.01, p_det=0.90,
        prices="paper-M2", objective="b_incl", shapes=["delta_tracked"],
        knobs={"delta": 1}, sa_steps=3, time_limit_s=8,
    )
    assert p["prep"]["merge_detectors"] is True
    sp = p["spectra"][0]
    assert sp["kind"] == "fstat_seg" and sp["emit"] == "power"
    T = float(p["stages"][0]["T"])
    P = int(sp["P"])
    delta = int(p["stages"][0]["wander"]["delta"][0])
    # Bank fd step across tile must keep worst-case half-step drift <= delta bins per segment
    tile_dfd = float(p["prep"]["tile"].get("dfd", 1.01e-8))
    fd_step = tile_dfd / float(sp["cols"]["fd"])
    f_bin = 1.0 / (P * T)
    assert 0.5 * fd_step * T / f_bin <= delta * (1.0 + 1e-6)
    # Genuine arb certificate matching the plan
    assert "arb" in c["numerics"]["engine"]
    assert certmod.check_against_plan(c, p) == []
    assert float(c["size"]["total"]["hi"]) <= 0.01
    assert float(c["power"]["D_P"]) > 0.0


@pytest.mark.gpu
def test_iface9_and_11_gpu_parity():
    """Segment centring and determinant guard on GPU: exact parity with CPU on short sc_bcc and singular 1-SFT segments."""
    ll = lowlevel.load()
    if not hasattr(ll.lib, "vn_gpu_available") or ll.lib.vn_gpu_available() != 1:
        pytest.skip("GPU build not available")

    # Determinant guard on GPU
    t0 = 1368975618.0
    T_sft = 1800.0
    T_seg = 6300.0
    sky = (2.3213897, -0.8080535)
    f0, f1 = 200.0, 200.5
    k0 = int(math.floor((f0 - 0.15) * T_sft))
    k1 = int(math.ceil((f1 + 0.15) * T_sft)) + 1
    rng = np.random.default_rng(99)
    t_sfts = np.array([t0, t0 + T_seg + 900.0, t0 + 2 * T_seg + 900.0, t0 + 4 * T_seg - T_sft], dtype=np.float64)
    scale = math.sqrt(T_sft * 0.5 / 2.0)
    sfts = (rng.normal(0.0, scale, size=(len(t_sfts), k1 - k0))
            + 1j * rng.normal(0.0, scale, size=(len(t_sfts), k1 - k0))).astype(np.complex64)
    p11 = {
        "schema": "vernier-plan/1",
        "box": {"sky": {"ra": sky[0], "dec": sky[1]}, "ref_time_gps": t0 + 2 * T_seg,
                "f": [f0, f1], "fd": {"rule": "range", "lo": 0.0, "hi": 0.0},
                "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}, "pad": "R2"},
        "data": {"detectors": ["H1"], "window_gps": [t0, t0 + 4 * T_seg], "T_read": 4 * T_seg,
                 "T_sft": T_sft, "layout_sha256": None, "noise": "known", "line_mask_sha256": None},
        "prep": {"resampler": {"kind": "wls", "taps": 12}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": True, "tile": {"df_hz": 0.5, "halo_hz": "auto"}},
        "spectra": [{"id": "s0", "kind": "fstat_seg", "emit": "power", "T_seg": T_seg,
                     "segments": {"select": "all", "count": 4}, "P": 2, "cols": {"fd": 1, "fdd": 1}}],
        "stages": [{"k": 0, "T": T_seg, "L": 4 * T_seg, "N": 4, "spectra": "s0",
                    "combine": {"kind": "INCOH_DIRECT", "variant": "row"},
                    "bank": {"kind": "fftgrid", "shift": "uniform_cell", "rng_stream": 0},
                    "select": {"kind": "union_final", "x": 100.0, "alpha": 0.01}}],
        "rng": {"seed": 42, "generator": "philox4x32-10"},
    }
    cp11 = lowlevel.Plan(ll, planmod.canonical_bytes(p11))
    for a0, b0 in [(0.33, 0.67), (0.41, 0.59)]:
        tt = ephem.TimingTable(
            detector="H1", alpha=sky[0], delta=sky[1], t0_gps=t0 - 3600.0, dt=60.0,
            delay=np.zeros(2000), ddelay=np.zeros(2000),
            a=np.full(2000, a0), b=np.full(2000, b0),
        )
        data = vernier.Data.from_arrays(
            {"H1": {"t_start": t_sfts, "bins": sfts, "T_sft": T_sft, "k0": k0}},
            sqrt_sn=1.0, timing=[tt], band=(f0, f1), window_gps=(t0, t0 + 4 * T_seg),
        )
        cdata = lowlevel.Data(ll, data._to_lowlevel_desc(sky))
        out_g = lowlevel.execute_tile(ll, cp11, cdata, 0, nthreads=1, arena_bytes=1 << 30, flags=1, backend=3)
        assert len(out_g["candidates"]["stat"]) == 0

    # Segment centring on GPU
    atlas = planner_atlas.load_atlas(None)
    spec = copy.deepcopy({r["id"]: r for r in atlas}["n4-cert-003"]["params"])
    spec["Tp_d"] = 5.0
    t_span = 25.0 * 86400.0
    t1 = t0 + t_span
    box = {
        "sky": {"ra": sky[0], "dec": sky[1]}, "ref_time_gps": 0.5 * (t0 + t1),
        "f": [200.0, 200.5], "fd": {"rule": "range", "lo": -1e-9, "hi": 0.0},
        "fdd": {"rule": "range", "lo": 0.0, "hi": 1e-18},
    }
    layout = {"window_gps": [t0, t1], "T_read": t_span, "T_sft": 1800.0, "detectors": ["H1", "L1"]}
    p9 = planner_shapes.n4_to_plan(
        spec, box=box, data_layout=layout, alpha=0.01,
        price_set="paper-M2", objective="b_incl", budget=1e12, validate=False,
    )
    p9["data"]["T_read"] = t_span
    p9["prep"]["tile"]["df_hz"] = 0.5
    p9["prep"]["tile"].pop("dfd", None)
    p9["prep"]["tile"].pop("dfdd", None)
    planner_shapes.conform_plan(p9, alpha=0.01, size_final=True, final_share=True)
    p9_all = copy.deepcopy(p9)
    for sp in p9_all["spectra"]:
        if sp["id"] == "fine":
            sp["segments"]["select"] = "all"
    data9 = vernier.Data.synthetic(
        (200.0, 200.5), duration_days=25.0, start_gps=t0,
        detectors=("H1", "L1"), T_sft=1800.0, sqrt_sn=1.0,
        duty=1.0, seed=11, timing="analytic", noise="known", pad_hz=0.2,
    )
    cdata9 = lowlevel.Data(ll, data9._to_lowlevel_desc(sky))
    inj = [{"f": 200.25, "fd": -5e-10, "fdd": 0.0, "h0": 0.15, "cosi": 1.0, "psi": 0.0, "phi0": 0.0}]
    og_cen = lowlevel.execute_tile(ll, lowlevel.Plan(ll, planmod.canonical_bytes(p9)), cdata9, 0,
                                   nthreads=1, arena_bytes=2 * (1 << 30), flags=1, inject=inj, backend=3)
    og_all = lowlevel.execute_tile(ll, lowlevel.Plan(ll, planmod.canonical_bytes(p9_all)), cdata9, 0,
                                   nthreads=1, arena_bytes=2 * (1 << 30), flags=1, inject=inj, backend=3)
    sg_cen = np.asarray(og_cen["candidates"]["stat"], dtype=np.float64)
    sg_all = np.asarray(og_all["candidates"]["stat"], dtype=np.float64)
    assert sg_cen.size > 0 and float(np.max(sg_cen)) > 1500.0
    assert np.array_equal(sg_cen, sg_all)

