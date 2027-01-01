# SPDX-License-Identifier: GPL-3.0-or-later
"""C plan decoder = plan.py on good and bad plans; vernier.run end to end on the mock primitives (report,
threads, process pool, killed tile + resume, hash and memory errors, CLI)."""
import copy
import hashlib
import json
from concurrent.futures.process import BrokenProcessPool
from pathlib import Path

import numpy as np
import pytest

from vernier import cli, lowlevel, plan as planmod, report
from vernier.run import run
from vernier.schema import SchemaError

from test_schemas import BAD, _cert_fixture

ROOT = Path(__file__).resolve().parents[2]
S24A = ROOT / "examples/plans/i100_s24a.plan.json"
VN_ENOMEM, VN_ESCHEMA, VN_EHASH = 3, 6, 7
MOCK_TAG = 0x80000000
MOCK_DATA_SHA = hashlib.sha256(b"vernier-mock-data/1").hexdigest()


@pytest.fixture(scope="module")
def ll():
    return lowlevel.load()


def mock_plan(name="mock", m1=65536, cap=100000, overflow="declare"):
    """The synthetic three-stage plan of tests/unit/test_exec.c (8 tiles)."""
    return {
        "schema": "vernier-plan/1", "meta": {"name": name},
        "box": {"sky": {"ra": 1.0, "dec": 0.5}, "ref_time_gps": 1000432000.0, "f": [100.0, 100.02],
                "fd": {"rule": "range", "lo": -1e-09, "hi": 0.0}, "fdd": {"rule": "range", "lo": 0.0, "hi": 0.0}},
        "data": {"detectors": ["H1", "L1"], "window_gps": [1000000000.0, 1000864000.0], "T_read": 864000.0,
                 "T_sft": 1800.0, "noise": "known"},
        "prep": {"resampler": {"kind": "wls"}, "fs_over_band": 1.25, "dechirp": "tile_centre",
                 "merge_detectors": True, "tile": {"df_hz": 0.005, "dfd": 5e-10}},
        "spectra": [
            {"id": "coarse", "kind": "fstat_seg", "emit": "power", "T_seg": 86400.0,
             "segments": {"select": "central", "count": 8}, "P": 2, "cols": {"fd": 4}, "pad_bins": 2},
            {"id": "fine", "kind": "fstat_seg", "emit": "complex", "T_seg": 7200.0,
             "segments": {"select": "all", "count": 120}, "P": 4, "cols": {"fd": 2}, "pad_bins": 4}],
        "stages": [
            {"k": 0, "T": 86400.0, "L": 691200.0, "N": 8, "spectra": "coarse",
             "combine": {"kind": "INCOH_DIRECT", "variant": "row"}, "bank": {"kind": "fftgrid", "K_max": 1000},
             "select": {"kind": "chi2_tail", "q": 0.2, "dof": 16, "x": 20.47,
                        "cap": {"per_tile": cap, "overflow": overflow}}},
            {"k": 1, "T": 86400.0, "L": 864000.0, "N": 10, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "G": 12},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window", "win": [1, 1],
                      "m_max": m1},
             "select": {"kind": "fixed", "x": 28.41}},
            {"k": 2, "T": 864000.0, "L": 864000.0, "N": 1, "spectra": "fine",
             "combine": {"kind": "COH_SEGCOMB", "G": 120},
             "bank": {"kind": "children", "lattice": "fftgrid", "enclosure": "rect_window", "win": [1, 1],
                      "m_max": 16},
             "select": {"kind": "union_final", "alpha": 0.01, "x": 9.21}}],
        "rng": {"seed": 4711, "generator": "philox4x32-10"}}


def mock_cert(p):
    c = _cert_fixture(p)
    c["data_layout_sha256"] = MOCK_DATA_SHA
    c["q14"]["bank"] = ["4000", "1.0e6", "1.0e6"]
    c["q14"]["child"] = [str(p["stages"][1]["bank"]["m_max"]), "16"]
    c["q14"]["thresholds"] = [st["select"]["x"] for st in p["stages"]]
    return c


def c_accepts(ll, p):
    try:
        lowlevel.Plan(ll, planmod.canonical_bytes(p))
        return True, None
    except lowlevel.VernierError as e:
        return False, e


def py_accepts(p):
    try:
        planmod.validate(p)
        return True
    except SchemaError:
        return False


# ---- decoder ---------------------------------------------------------------------------------------------------
def test_good_plans_decode_with_same_hash(ll):
    for p in (planmod.load(S24A), mock_plan()):
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        assert cp.sha256 == planmod.sha256(p)
        assert cp.n_stages == len(p["stages"]) and cp.seed == p["rng"]["seed"]
    assert lowlevel.Plan(ll, planmod.canonical_bytes(mock_plan())).n_tiles() == 8


@pytest.mark.parametrize("what,mutate", BAD, ids=[b[0] for b in BAD])
def test_c_decoder_rejects_bad_plans(ll, what, mutate):
    p = planmod.load(S24A)
    mutate(p)
    assert not py_accepts(p)
    ok, err = c_accepts(ll, p)
    assert not ok and err.status == VN_ESCHEMA, what


def _leaves(x, path=()):
    if isinstance(x, dict):
        for k, v in x.items():
            yield path + (k,), v
            yield from _leaves(v, path + (k,))
    elif isinstance(x, list):
        for i, v in enumerate(x):
            yield path + (i,), v
            yield from _leaves(v, path + (i,))


def _set(p, path, value, delete=False):
    q = p
    for k in path[:-1]:
        q = q[k]
    if delete:
        del q[path[-1]]
    else:
        q[path[-1]] = value


# C rejects these although the JSON Schema and plan.py accept them
C_STRICTER = ()


def test_c_decoder_agrees_with_plan_py_on_mutations(ll):
    """Every key deleted, and every value replaced by a string, null, -1 or 0: C and Python agree."""
    base = planmod.load(S24A)
    n, disagree = 0, []
    for path, v in list(_leaves(base)):
        if path and path[0] == "meta":
            continue
        muts = [("del", None, True)] if isinstance(path[-1], str) else []
        muts += [("str", "x", False), ("null", None, False), ("neg", -1, False), ("zero", 0, False)]
        for tag, val, delete in muts:
            p = copy.deepcopy(base)
            _set(p, path, val, delete)
            py = py_accepts(p)
            c, err = c_accepts(ll, p)
            n += 1
            if py != c:
                disagree.append(("/".join(map(str, path)), tag, py, c, str(err).splitlines()[-1] if err else ""))
            elif not c:
                assert err.status == VN_ESCHEMA
    assert not disagree, f"{len(disagree)} of {n} mutations disagree: {disagree[:10]}"
    assert n > 300


# ---- runs on the mock primitives ---------------------------------------------------------------------------------
def test_run_end_to_end_certified(tmp_path):
    p = mock_plan()
    res = run(p, certificate=mock_cert(p), nthreads=2, out_dir=tmp_path / "a", mock=True)
    r = res.report
    report.validate(json.loads((tmp_path / "a/run.report.json").read_text()))
    assert r["status"] == "certified" and r["plan_sha256"] == planmod.sha256(p)
    conf = r["conformance"]
    assert all(conf[k] for k in ("plan_hash_ok", "data_hash_ok", "counts_ok", "thresholds_ok"))
    ps = conf["per_stage"]
    assert ps[0]["evaluated"] == 8 * 384 and ps[1]["evaluated"] == 4 * ps[0]["survivors"]
    assert ps[1]["max_children"] == 4 and ps[1]["m_bound"] == 65536 and ps[0]["K_bound"] == 4000
    c = res.candidates
    assert len(c["f"]) == r["candidates"]["n"] == ps[2]["survivors"]
    tagged = (c["shift_id"] & MOCK_TAG) != 0
    assert sorted(c["tile"][tagged].tolist()) == list(range(8))  # the synthetic signal in every tile
    assert np.all(c["chain"][tagged, 0] > 8 * 12.0) and np.all(c["chain"][:, 2] == c["stat"])
    assert r["tiles"] == {"n": 8, "done": 8, "resumed": 0}
    assert r["cost"]["per_stage"][0]["k"] == -1 and r["cost"]["per_stage"][0]["units"]["pass_sample"] == 8 * 1024
    saved = np.load(tmp_path / "a/candidates.npz")
    assert np.array_equal(saved["stat"], c["stat"])


def test_threads_and_processes_bit_identical(tmp_path):
    p = mock_plan()
    ref = run(p, uncertified=True, nthreads=1, out_dir=tmp_path / "t1", mock=True).candidates
    for name, kw in (("t8", dict(nthreads=8)), ("p2", dict(nthreads=2, processes=2))):
        got = run(p, uncertified=True, out_dir=tmp_path / name, mock=True, **kw).candidates
        for k in ref:
            assert np.array_equal(ref[k], got[k]), (name, k)


def test_resume_after_killed_tile(tmp_path):
    p = mock_plan()
    ref = run(p, uncertified=True, out_dir=tmp_path / "ref", mock=True).candidates
    out = tmp_path / "crash"
    with pytest.raises(BrokenProcessPool):
        run(p, uncertified=True, processes=2, out_dir=out, mock=True, _crash_tile=5)
    done = sorted((out / "tiles").glob("tile_*.vnt"))
    assert "tile_0000000005.vnt" not in [d.name for d in done] and len(done) < 8
    res = run(p, uncertified=True, processes=2, out_dir=out, mock=True)
    assert res.report["tiles"]["resumed"] == len(done) and res.report["tiles"]["done"] == 8
    for k in ref:
        assert np.array_equal(ref[k], res.candidates[k]), k


def test_modified_plan_gives_ehash(tmp_path):
    p = mock_plan()
    cert = mock_cert(p)
    q = mock_plan(name="modified after certification")
    with pytest.raises(lowlevel.VernierError) as e:
        run(q, certificate=cert, out_dir=tmp_path / "h", mock=True)
    assert e.value.status == VN_EHASH
    res = run(q, certificate=cert, uncertified=True, out_dir=tmp_path / "h2", mock=True)
    assert res.report["status"] == "measured only" and not res.report["conformance"]["plan_hash_ok"]


def test_arena_bound(tmp_path):
    with pytest.raises(lowlevel.VernierError) as e:
        run(mock_plan(), uncertified=True, arena_bytes=64 * 1024, out_dir=tmp_path / "m", mock=True)
    assert e.value.status == VN_ENOMEM
    res = run(mock_plan(), uncertified=True, arena_bytes=8 << 20, out_dir=tmp_path / "m2", mock=True)
    assert 0 < res.report["cost"]["peak_tile_bytes"] <= 8 << 20


def test_uncertifiable_plan_is_measured_only(tmp_path):
    p = mock_plan(cap=10, overflow="drop_lowest")
    res = run(p, uncertified=True, out_dir=tmp_path / "u", mock=True)
    assert res.report["status"] == "measured only" and not res.report["conformance"]["thresholds_ok"]
    assert res.report["conformance"]["uncertifiable"]
    assert all(s == 10 for s in [t["conformance"]["survivors"][0] for t in res.tiles])
    with pytest.raises(ValueError):
        run(p, out_dir=tmp_path / "u2", mock=True)  # no certificate, not marked uncertified


def test_cost_with_price_table(tmp_path):
    table = {"schema": "vernier-prices/1", "name": "paper-test", "kind": "paper", "source": "test",
             "units": {"pass_sample": {"b": 202.0}, "sum_term": {"b": 1.1}, "child_term": {"b": 2.0},
                       "demod_sample": {"b": 3.0}, "child": {"b": 10.0}},
             "fft": [{"radix": 1, "m_lo": 0, "m_hi": 39, "b_per_nlog2n": 5.0}]}
    res = run(mock_plan(), uncertified=True, price_table=table, out_dir=tmp_path / "c", mock=True)
    c = res.report["cost"]
    assert c["price_set"] == "paper-test" and c["unpriced_units"] == []
    assert c["pass_b"] == pytest.approx(202.0 * 8 * 1024)
    assert c["b_incl"] == pytest.approx(c["b_excl"] + c["pass_b"])
    assert c["b_excl"] == pytest.approx(sum(r["b"] for r in c["per_stage"] if r["k"] >= 0))
    assert c["tiling_overhead"] == pytest.approx(8 * 1024 / (2 * 0.02 * 864000.0))
    st0 = c["per_stage"][1]
    assert st0["units"]["sum_term"] == 8 * 384 * 8 and st0["units"]["template"] == 8 * 384


def test_cli_run(tmp_path, capsys):
    pp = tmp_path / "plan.json"
    planmod.dump(mock_plan(), pp)
    assert cli.main(["run", str(pp), "--mock", "--uncertified", "--out", str(tmp_path / "o"), "--threads", "2",
                     "--tiles", "0,3"]) == 0
    rep = json.loads((tmp_path / "o/run.report.json").read_text())
    assert rep["tiles"] == {"n": 8, "done": 2, "resumed": 0} and rep["status"] == "measured only"
    assert "measured only" in capsys.readouterr().out


def test_real_primitives_are_stubs_until_integration(ll):
    """Opening a nonexistent SFT file fails with EIO / EINVAL."""
    with pytest.raises(lowlevel.VernierError) as e:
        lowlevel.Data(ll, {"source": "sft_files", "sft_paths": ["/nonexistent.sft"], "n_det": 1})
    assert e.value.status in (1, 4, 2)  # EIO / EINVAL / ENOTIMPL


def test_persist_false_matches_persisted(tmp_path):
    p = mock_plan()
    r_disk = run(p, uncertified=True, out_dir=tmp_path / "disk", mock=True, persist=True)
    r_mem = run(p, uncertified=True, out_dir=None, mock=True, persist=False)
    assert not (tmp_path / "mem").exists()
    for k in r_disk.candidates:
        assert np.array_equal(r_disk.candidates[k], r_mem.candidates[k])
    assert r_disk.report["conformance"] == r_mem.report["conformance"]
    assert r_disk.report["status"] == r_mem.report["status"]


def test_zero_parent_skips_eager_spectra(tmp_path, monkeypatch):
    p = mock_plan()
    # Set stage-0 threshold so high that stage 0 produces 0 survivors on mock data
    p["stages"][0]["select"]["x"] = 1e9
    monkeypatch.setenv("VERNIER_ZERO_PARENT_SKIP", "0")
    r_noskip = run(p, uncertified=True, out_dir=tmp_path / "ns", mock=True)
    monkeypatch.setenv("VERNIER_ZERO_PARENT_SKIP", "1")
    r_skip = run(p, uncertified=True, out_dir=tmp_path / "sk", mock=True)
    assert r_noskip.report["conformance"] == r_skip.report["conformance"]
    assert r_skip.report["conformance"]["per_stage"][0]["survivors"] == 0
    for k in r_noskip.candidates:
        assert np.array_equal(r_noskip.candidates[k], r_skip.candidates[k])
    # Stage-1 eager spectra ('fine') must be skipped when stage 0 has 0 survivors
    assert r_noskip.tiles[0]["counters"]["stages"][1]["fft_calls"]
    assert r_skip.tiles[0]["counters"]["stages"][1]["fft_calls"] == {}


def test_machine_fingerprint_cache_and_schema_mutation():
    from vernier import prices, schema
    fp1 = prices.machine_fingerprint()
    fp1["flags"].append("__mutated__")
    fp2 = prices.machine_fingerprint()
    assert "__mutated__" not in fp2["flags"]
    tab = prices.load_builtin("paper-M2")
    assert schema.schema_errors(tab, "vernier-prices/1") == []
    bad = json.loads(json.dumps(tab))
    bad["schema"] = "bad-schema/99"
    assert schema.schema_errors(bad, "vernier-prices/1") != []


def test_data_open_avx2_nonfinite_detection(ll):
    """AVX2 finiteness scan in vn_data_open must reject NaN/Inf at any bin index."""
    t0 = 1_238_166_018.0
    n_bins = 70
    for bad_idx in (0, 7, 15, 16, 31, 32, 69):
        for val in (np.nan, np.inf, -np.inf):
            bins = np.zeros((1, n_bins), dtype=np.complex64)
            bins[0, bad_idx] = np.complex64(val)
            desc = {
                "source": "arrays",
                "noise": "known",
                "sqrt_sn_known": [1.0],
                "arrays": [{
                    "detector": "H1",
                    "T_sft": 1800.0,
                    "df": 1.0 / 1800.0,
                    "k0": 180000,
                    "t_start": np.array([t0], dtype=np.float64),
                    "bins": bins,
                }],
                "timing": [{
                    "t0_gps": t0 - 100.0,
                    "dt": 100.0,
                    "delay": np.zeros(30, dtype=np.float64),
                    "ddelay": np.zeros(30, dtype=np.float64),
                    "a": np.ones(30, dtype=np.float64),
                    "b": np.zeros(30, dtype=np.float64),
                }],
            }
            with pytest.raises(lowlevel.VernierError):
                lowlevel.Data(ll, desc)
