# SPDX-License-Identifier: GPL-3.0-or-later
"""Integration (ABI 3): the C plan decoder fills the R1 bank geometry (f_bin_hz, step, t_centre, nest_cell), B3
tau_fdd_s and B2 phase64; the Python twin plan_bank_geom gives the same numbers; vn_bank_realise on a decoded stage
equals the bank twin built from plan_bank_geom."""
import copy
from pathlib import Path

import pytest

from vernier import lowlevel, plan as planmod, twins_bank as tb

from test_exec_run import mock_plan

ROOT = Path(__file__).resolve().parents[2]
S24A = ROOT / "examples/plans/i100_s24a.plan.json"


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def variants():
    s24 = planmod.load(S24A)
    yield "s24a", s24
    p = copy.deepcopy(s24)
    p["box"]["ref_time_gps"] = p["data"]["window_gps"][0] + 1.0e6  # off-centre refTime: t_centre != 0
    yield "s24a_offcentre", p
    p = copy.deepcopy(s24)
    p["box"]["fdd"]["tau_s"] = 3.0e9  # separate fdd age (B3)
    yield "s24a_tau_fdd", p
    m = mock_plan()
    yield "mock", m
    m = mock_plan()
    m["box"]["fdd"] = {"rule": "range", "lo": 0.0, "hi": 1e-17}
    m["spectra"][0]["cols"] = {"fd": 4, "fdd": 3}
    m["stages"][1]["bank"]["shift"] = "nested"
    m["stages"][1]["segments"] = {"select": "list", "list": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]}
    yield "mock_fdd_nested_list", m


@pytest.mark.parametrize("name,p", list(variants()), ids=[v[0] for v in variants()])
def test_decoder_fills_r1_like_twin(ll, name, p):
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    box = cp.box()
    tf = p["box"]["fdd"].get("tau_s", 0.0) if p["box"]["fdd"]["rule"] == "age" else 0.0
    assert box.tau_fdd_s == tf
    assert box.tau_s == tb.box_tau(p["box"])
    for k in range(len(p["stages"])):
        b = cp.stage(k).bank
        g = tb.plan_bank_geom(p, k)
        assert b.f_bin_hz == g["f_bin_hz"], (name, k)
        assert tuple(b.step) == g["step"], (name, k)
        assert b.t_centre == g["t_centre"], (name, k)
        assert tuple(b.nest_cell) == g["nest_cell"], (name, k)
    if name == "s24a":
        assert all(cp.stage(k).bank.t_centre == 0.0 for k in range(3))
    if name == "s24a_offcentre":
        assert cp.stage(0).bank.t_centre != 0.0
    if name == "mock_fdd_nested_list":
        b1 = cp.stage(1).bank
        assert b1.nest_cell[0] == 1.0 / (2 * 86400.0) and b1.nest_cell[2] > 0


def test_phase64_rule(ll):
    p = planmod.load(S24A)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    t0 = cp.tile(0)
    fs = p["prep"]["fs_over_band"] * t0["band_hz"]
    for i, s in enumerate(p["spectra"]):
        assert cp.spectra(i).phase64 == int(0.25 * fs * s["T_seg"] > 4.0e4)


def test_realise_decoded_stage_equals_twin(ll):
    """vn_bank_realise reads the R1 fields of the decoded stage: S24A stage 0 gets the integer 1-bin f stride."""
    p = planmod.load(S24A)
    p["box"]["f"] = [200.0, 200.002]
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    ffi, lib = ll.ffi, ll.lib
    t = cp.tile(0)
    ct = ffi.new("vn_tile_geom *")
    for key in ("f", "fd", "fdd"):
        setattr(ct, key, t[key])
    for key in ("id", "f_c", "fd_c", "fdd_c", "band_hz", "read_lo_hz", "read_hi_hz"):
        setattr(ct, key, t[key])
    st = ffi.new("vn_stage_spec *", cp.stage(0))
    box = ffi.new("vn_box *", cp.box())
    rng = ffi.new("vn_rng_stream *", lib.vn_rng_stream_make(p["rng"]["seed"], 0, 0xFFFFFFFF, 1, 0))
    out = ffi.new("vn_bank_tile *")
    assert lib.vn_bank_realise(st, box, ct, rng, out) == 0
    tw = tb.BankTile(p["stages"][0], p["box"], t, seed=p["rng"]["seed"], **tb.plan_bank_geom(p, 0))
    assert [[out.gen[i][j] for j in range(3)] for i in range(3)] == tw.gen
    assert list(out.shift) == tw.shift and list(out.origin) == tw.origin
    assert 2.0 * out.gen[0][0] == st.bank.f_bin_hz  # q = 1 bin (I100 Lemma F3)
    n = ffi.new("int64_t *")
    assert lib.vn_bank_count(out, box, ct, n) == 0 and n[0] == tw.count() > 0


@pytest.mark.external_data
def test_data_binds_detector_names(ll):
    """lowlevel.Data binds detector X to description['detectors'][X] for SFT files (the layout hash
    follows the given order, not the order of first appearance in the files)."""
    import numpy as np
    import _prep_lib as L
    from vernier import ephem
    if not L.t0_available():
        pytest.skip("benchmark/T0 data not available")
    files = sorted(str(q) for q in (L.T0DIR / "data" / "sft" / "s0_loudC").glob("*.sft"))
    D = np.load(L.T0DIR / "data" / "s0_loudC.npz")
    for dets in (["H1", "L1"], ["L1", "H1"]):
        d = lowlevel.Data(ll, {"source": "sft_files", "sft_paths": files, "detectors": dets,
                               "noise": "known", "sqrt_sn_known": [1.0, 1.0]})
        py = ephem.data_layout_sha256([dict(name=x, T_sft=1800.0, t_start=D["ts_" + x], sqrt_sn_known=1.0)
                                       for x in dets])
        assert d.layout_sha256() == py, dets


# ---- Combiner integration: MAXPLUS_TRACK on complex spectra, segment-subset views ---------------------------------
def _decodes(ll, p):
    try:
        lowlevel.Plan(ll, planmod.canonical_bytes(p))
        c = True
    except lowlevel.VernierError:
        c = False
    try:
        planmod.validate(p)
        py = True
    except Exception:
        py = False
    return c, py


def test_maxplus_complex_g(ll):
    p = mock_plan()
    st = p["stages"][1]
    st["combine"] = {"kind": "MAXPLUS_TRACK", "G": 12}
    st["wander"] = {"delta": [1, 1]}
    assert _decodes(ll, p) == (True, True)
    del st["combine"]["G"]
    assert _decodes(ll, p) == (False, False)
    st["combine"]["G"] = 6                       # T != G T_seg
    assert _decodes(ll, p) == (False, False)
    p["spectra"][1]["emit"] = "power"            # power spectra still need T = T_seg
    st["combine"]["G"] = 12
    assert _decodes(ll, p) == (False, False)


def _list_plan(blocks):
    p = mock_plan()
    s1 = p["stages"][1]
    s1["N"], s1["L"] = len(blocks), len(blocks) * 86400.0
    s1["segments"] = {"select": "list", "list": blocks}
    return p


@pytest.mark.parametrize("blocks", [[1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 6, 7, 8, 9]], ids=["view", "copy"])
def test_segment_list_stage_runs(tmp_path, blocks):
    from vernier.run import run
    res = run(_list_plan(blocks), mock=True, uncertified=True, out_dir=tmp_path / "o", nthreads=1)
    assert res.report["tiles"]["done"] == 8


def test_segment_list_outside_window_fails(tmp_path):
    from vernier.run import run
    with pytest.raises(lowlevel.VernierError) as e:
        run(_list_plan([1, 2, 3, 4, 5, 6, 7, 12]), mock=True, uncertified=True, out_dir=tmp_path / "o")
    assert "selects 84 provider segments" in str(e.value)


# ---- Certifier integration ----------------------------------------------------------------------------------------
def test_plan_model_block_and_shorter_span(ll):
    """Official `model` block (schema-checked, hashed, ignored by the C decoder) and a later
    stage with a shorter span are accepted by both decoders; unknown model keys are rejected by the schema."""
    p = mock_plan()
    p["model"] = {"stages": [{"K": 1000.0, "m": 4.0}, {"K": 4000.0}, {"K": 64.0}], "surv_rule": "min"}
    assert _decodes(ll, p) == (True, True)
    assert lowlevel.Plan(ll, planmod.canonical_bytes(p)).sha256 == planmod.sha256(p) != planmod.sha256(mock_plan())
    p["model"]["stages"][0]["bogus"] = 1
    assert _decodes(ll, p)[1] is False
    q = mock_plan()
    q["stages"][1]["N"], q["stages"][1]["L"] = 7, 7 * 86400.0   # L_1 = 604800 < L_0 = 691200
    assert _decodes(ll, q) == (True, True)


def test_plan_tiles_twin_equals_c(ll):
    for p in (planmod.load(S24A), mock_plan()):
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        tw = tb.plan_tiles(p)
        assert len(tw) == cp.n_tiles()
        for t in tw:
            c = cp.tile(t["id"])
            for key in ("f", "fd", "fdd"):
                assert list(c[key]) == t[key] and c[key + "_c"] == t[key + "_c"]


def test_pure_twin_rect_bank_without_mu_is_named():
    """Pure-twin composition on an fftgrid bank without mu raises NotImplementedError naming the
    missing law (was KeyError 'mu')."""
    from vernier import twins as T
    with pytest.raises(NotImplementedError, match="no retained-power law"):
        T.ladder_model(mock_plan())


def test_oversampling_up_to_64(ll):
    """Spectra P = r 2^k <= 64 with r in {1, 3, 5, 9} (5-smooth P) in plan.py and the C decoder; 128 and 7 rejected."""
    for P, ok in ((32, True), (64, True), (3, True), (128, False), (7, False)):
        p = mock_plan()
        p["spectra"][1]["P"] = P
        assert _decodes(ll, p) == (ok, ok), P


@pytest.mark.external_data
def test_checkpoint_refuses_other_content(tmp_path):
    """Decision I8: two T0 data sets with one layout in the same run directory: the second run refuses to resume the
    first one's checkpoints (VN_EHASH); the default run directory names differ by the content id."""
    import json as _json
    import _prep_lib as L
    from vernier import accept, run as runmod
    if not L.t0_available():
        pytest.skip("benchmark/T0 data not available")
    p = _json.loads((ROOT / "tests/t0/plans/t0_fstat_seg_C.plan.json").read_text())
    runmod.run(p, data=accept.t0_data_desc(0, "noise"), uncertified=True, out_dir=tmp_path / "o")
    again = runmod.run(p, data=accept.t0_data_desc(0, "noise"), uncertified=True, out_dir=tmp_path / "o")
    assert again.report["tiles"]["resumed"] == 1
    with pytest.raises(lowlevel.VernierError) as e:
        runmod.run(p, data=accept.t0_data_desc(0, "loudC"), uncertified=True, out_dir=tmp_path / "o")
    assert e.value.status == 7 and "refusing to resume" in str(e.value)
