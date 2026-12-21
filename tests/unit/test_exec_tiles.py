# SPDX-License-Identifier: GPL-3.0-or-later
"""In-process parallel tile loop (vn_x_execute_tiles) determinism, nesting, error, and sha256 tests."""
import hashlib
import json
from pathlib import Path

import numpy as np
import pytest

from vernier import accept, lowlevel, plan as planmod, run as runmod

ROOT = Path(__file__).resolve().parents[2]
MOCK_PLAN = ROOT / "tests" / "unit" / "fixtures" / "mock_3stage.plan.json"
T0_PLAN = ROOT / "tests" / "t0" / "plans" / "t0_fstat_seg_C.plan.json"


def _mock_plan():
    if MOCK_PLAN.exists():
        return json.loads(MOCK_PLAN.read_text())
    p = json.loads(T0_PLAN.read_text())
    p["box"]["f"] = [200.0, 200.4]
    p["prep"]["tile"]["df_hz"] = 0.05
    return p


def test_execute_tiles_mock_bit_identical_across_thread_splits(tmp_path):
    plan = _mock_plan()
    ll = lowlevel.load()
    cplan = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    nt = cplan.n_tiles()
    assert nt >= 4
    tiles = list(range(min(nt, 8)))

    prev = ll.mock(True, -1)
    try:
        c11 = tmp_path / "c11"; c11.mkdir()
        ref = lowlevel.execute_tiles(ll, cplan, None, tiles, nthreads=1, flags=1,
                                     checkpoint_dir=str(c11), tile_workers=1, inner_threads=1)
        ref_c = runmod.merge_candidates(ref)
        for W, I in [(2, 1), (4, 1), (2, 2), (4, 2)]:
            cd = tmp_path / f"c{W}{I}"; cd.mkdir()
            res = lowlevel.execute_tiles(ll, cplan, None, tiles, nthreads=W * I, flags=1,
                                         checkpoint_dir=str(cd),
                                         tile_workers=W, inner_threads=I)
            cand = runmod.merge_candidates(res)
            assert [r["tile"] for r in res] == tiles
            for k in ref_c:
                assert np.array_equal(ref_c[k], cand[k])
    finally:
        ll.mock(prev, -1)


def test_run_inprocess_tile_pool_matches_1t_and_processes(tmp_path):
    plan = _mock_plan()
    r1 = runmod.run(plan, None, out_dir=tmp_path / "r1", uncertified=True, mock=True, nthreads=1, processes=1)
    r4 = runmod.run(plan, None, out_dir=tmp_path / "r4", uncertified=True, mock=True, nthreads=4, processes=1)
    rp = runmod.run(plan, None, out_dir=tmp_path / "rp", uncertified=True, mock=True, nthreads=1, processes=2)
    for k in r1.candidates:
        assert np.array_equal(r1.candidates[k], r4.candidates[k])
        assert np.array_equal(r1.candidates[k], rp.candidates[k])
    assert r4.report["cost"]["core_s"] >= 0.0
    # 1-tile run with processes=4 must run in-process without failing
    r_one = runmod.run(plan, None, out_dir=tmp_path / "rone", uncertified=True, mock=True,
                       tiles=[0], nthreads=1, processes=4)
    assert r_one.report["tiles"]["done"] == 1


def test_execute_tiles_error_propagation(tmp_path):
    plan = _mock_plan()
    ll = lowlevel.load()
    cplan = lowlevel.Plan(ll, planmod.canonical_bytes(plan))
    nt = cplan.n_tiles()
    prev = ll.mock(True, -1)
    try:
        ed = tmp_path / "err"; ed.mkdir()
        with pytest.raises(lowlevel.VernierError):
            lowlevel.execute_tiles(ll, cplan, None, [0, nt + 99], nthreads=2, flags=1,
                                   checkpoint_dir=str(ed), tile_workers=2, inner_threads=1)
    finally:
        ll.mock(prev, -1)


def test_data_content_sha256_zero_copy_matches_tobytes():
    rng = np.random.default_rng(7)
    arr = (rng.standard_normal((8, 64)) + 1j * rng.standard_normal((8, 64))).astype(np.complex64)
    ts = np.arange(8, dtype=np.float64) * 1800.0
    desc = {"source": "arrays", "arrays": [{"detector": "H1", "t_start": ts, "bins": arr}]}
    h_ref = hashlib.sha256(b"vernier-data-content/1\n")
    h_ref.update(b"H1\n")
    h_ref.update(ts.tobytes())
    h_ref.update(arr.tobytes())
    assert runmod.data_content_sha256(desc) == h_ref.hexdigest()


@pytest.mark.external_data
@pytest.mark.skipif(not (accept.T0_DIR / "inj.json").exists(), reason="benchmark/T0 not found")
def test_real_multitile_parallel_bit_identical(tmp_path):
    """Split T0 band into 4 tiles and verify real prep+spectra+combine+select is bit-identical at 1t vs 4t."""
    plan = json.loads(T0_PLAN.read_text())
    plan["prep"]["tile"]["df_hz"] = 0.0125  # 4 tiles across the 0.05 Hz T0 box
    d0 = accept.t0_data_desc(0, "loudC")
    r1 = runmod.run(plan, d0, out_dir=tmp_path / "t1", uncertified=True, nthreads=1, processes=1)
    r4 = runmod.run(plan, d0, out_dir=tmp_path / "t4", uncertified=True, nthreads=4, processes=1)
    assert len(r1.tiles) >= 4
    assert len(r1.candidates["f"]) > 100
    for k in r1.candidates:
        assert np.array_equal(r1.candidates[k], r4.candidates[k])
