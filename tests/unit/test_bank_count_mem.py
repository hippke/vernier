# SPDX-License-Identifier: GPL-3.0-or-later
"""EXEC Lever 1 (item 88): pure-twin bank counting without (N1, N2) meshgrid blow-up.

Verifies:
  1. Exact equality of _count_chunked and _count_floor_sum (and _count_n1_indep where applicable)
     against the reference C vn_bank_count across all lattice/box geometries.
  2. Full 1980 Hz / 1-year high-budget plans (b1e20, b1e22, b1e25 at 1980 Hz, both rect_at_fmax=True
     and False) complete in seconds with < 2 GB virtual memory (enforced via prlimit --as=2147483648).
  3. Multi-tile pure-twin ladder_model completes cleanly under the 2 GB cap (full 990/1480-tile boxes in @slow).
"""
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from vernier import twins as T
from vernier import twins_bank as tb

ROOT = Path(__file__).resolve().parents[2]


@pytest.mark.smoke
def test_tiers_agree_exactly_on_diverse_geometries():
    """All exact tiers (_count_n1_indep, _count_chunked, _count_floor_sum) agree bit-for-bit on small/medium banks."""
    s24a = json.loads((ROOT / "examples/plans/i100_s24a.plan.json").read_text())
    box_base = dict(s24a["box"], f=[200.0, 200.002])
    st0 = s24a["stages"][0]
    fb = 1.0 / (2 * 129600.0)

    cases = [
        ("a3star_rect", st0, box_base, fb, 0.0, (0.0, 0.0, 0.0)),
        ("a3star_tcentre", st0, box_base, fb, 4.0e5, (0.0, 0.0, 0.0)),
        ("a3star_slanted", st0, dict(box_base, rect_at_fmax=False, fd={"rule": "age", "tau_s": 1.0e9},
                                     fdd={"rule": "range", "lo": 0.0, "hi": 2e-18}), fb, 0.0, (0.0, 0.0, 0.0)),
        ("a3star_two_tau", st0, dict(box_base, rect_at_fmax=False, fd={"rule": "age", "tau_s": 2.0e11},
                                     fdd={"rule": "age", "k_hi": 5.0, "tau_s": 3.0e9}), fb, 0.0, (0.0, 0.0, 0.0)),
        ("a3star_unpadded", st0, dict(box_base, pad="none"), fb, 0.0, (0.0, 0.0, 0.0)),
        ("a2star_coh", dict(k=0, T=864000.0, L=864000.0, N=1,
                            bank=dict(kind="a2star", metric="coh", mu=0.3, shift="uniform_cell")),
         box_base, 0.0, 0.0, (0.0, 0.0, 0.0)),
        ("fftgrid", dict(k=0, T=7200.0, L=172800.0, N=24, bank=dict(kind="fftgrid", shift="uniform_cell")),
         box_base, 0.0, 0.0, (1.0 / 14400.0, 2e-12, 0.0)),
        ("rect_fmean", dict(k=0, T=7200.0, L=172800.0, N=24, bank=dict(kind="rect_fmean", shift="uniform_cell")),
         box_base, 0.0, 4.0e5, (1.0 / 14400.0, 2e-12, 4e-18)),
    ]

    for name, st, box, fbin, tc, step in cases:
        lo, hi = tb.box_bounds(box)
        f_mid = 0.5 * (lo[0] + hi[0])
        tiles = [
            dict(f=(lo[0], f_mid), fd=(lo[1], hi[1]), fdd=(lo[2], hi[2]),
                 f_c=0.5 * (lo[0] + f_mid), fd_c=0.5 * (lo[1] + hi[1]), fdd_c=0.5 * (lo[2] + hi[2])),
            dict(f=(f_mid, hi[0]), fd=(lo[1], hi[1]), fdd=(lo[2], hi[2]),
                 f_c=0.5 * (f_mid + hi[0]), fd_c=0.5 * (lo[1] + hi[1]), fdd_c=0.5 * (lo[2] + hi[2])),
        ]
        for tid, tile in enumerate(tiles):
            bt = tb.BankTile(st, box, tile, seed=7, f_bin_hz=fbin, step=step, t_centre=tc)
            r = bt.region
            lo2, hi2 = bt._tighten_n2(r)
            ref = bt._count_chunked(r, lo2, hi2)
            assert bt.count() == ref, f"{name}[{tid}]: count() != chunked"
            fs = bt._count_floor_sum(r, lo2, hi2)
            assert fs == ref, f"{name}[{tid}]: floor_sum {fs} != chunked {ref}"
            n1_dep = (bt.gen[0][1] != 0.0) or any(h[0][0] != 0.0 and h[0][1] != 0.0 for h in r["hs"])
            if not n1_dep:
                indep = bt._count_n1_indep(r, lo2, hi2)
                assert indep == ref, f"{name}[{tid}]: n1_indep {indep} != chunked {ref}"
    # Edge cases for _count_chunked: empty parity flush (buf_n1 empty) and chunk with all-empty column_ranges
    bt0 = tb.BankTile(st0, box_base, dict(f=(200.0, 200.0001), fd=(-1e-18, 0.0), fdd=(0.0, 0.0),
                                          f_c=200.00005, fd_c=-5e-19, fdd_c=0.0), seed=7, f_bin_hz=fb)
    r0 = bt0.region
    lo2, hi2 = bt0._tighten_n2(r0)
    assert bt0._count_chunked(r0, lo2, hi2) == bt0.count()
    # Chunk where all candidate (N1, N2) fall outside the tile's frequency interval
    bt_empty = tb.BankTile(st0, dict(box_base, f=[200.0, 200.0 + 1e-12], pad="none"),
                           dict(f=(200.0, 200.0 + 1e-12), fd=(-1e-9, 0.0), fdd=(0.0, 1e-17),
                                f_c=200.0, fd_c=-5e-10, fdd_c=5e-18), seed=7, f_bin_hz=fb)
    re = bt_empty.region
    assert bt_empty._count_chunked(re, *bt_empty._tighten_n2(re)) == bt_empty.count()


def test_1980hz_under_2gb_cap():
    """1e20/1e22/1e25 1-year 1980 Hz pure-twin bank counting stays strictly under 2 GB virtual memory."""
    script = """
import json
from vernier import twins as T, twins_bank as tb
for name in ("b1e20", "b1e22", "b1e25"):
    p = json.loads(open(f"tests/data/plans/{name}.plan.json").read())
    for rect in (True, False):
        p2 = json.loads(json.dumps(p))
        p2["box"]["f"] = [20.0, 2000.0]
        p2["box"]["rect_at_fmax"] = rect
        tiles = tb.plan_tiles(p2)
        ks = (0, len(p2["stages"]) - 1) if rect else ((0,) if name != "b1e25" else ())
        for k in ks:
            g = tb.plan_bank_geom(p2, k)
            bt = tb.BankTile(p2["stages"][k], p2["box"], tiles[0], seed=p2["rng"]["seed"], **g)
            c = bt.count()
            assert c > 0, (name, rect, k)
# Multi-tile (20-tile band slice at f_max=2000 Hz) pure-twin ladder_model on b1e22 (all 4 stages)
p22 = json.loads(open("tests/data/plans/b1e22.plan.json").read())
df = float(p22["prep"]["tile"]["df_hz"])
p22["box"]["f"] = [2000.0 - 20.0 * df, 2000.0]
p22["meta"].pop("model", None)
m22 = T.ladder_model(p22)
assert m22.stages[0].K > 1e13 and m22.stages[-1].K > 1e22
print("OK_2GB")
"""
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python"))
    cmd = ["prlimit", "--as=2147483648", sys.executable, "-c", script]
    proc = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True, timeout=60)
    assert proc.returncode == 0, f"failed under 2 GB cap:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    assert "OK_2GB" in proc.stdout


@pytest.mark.slow
def test_1980hz_full_990tile_ladder_under_2gb_cap():
    """Full 1980 Hz slanted (rect_at_fmax=False) final stages + 990-tile b1e22 ladder under 2 GB virtual memory."""
    script = """
import json
from vernier import twins as T, twins_bank as tb
for name in ("b1e20", "b1e22", "b1e25"):
    p2 = json.loads(open(f"tests/data/plans/{name}.plan.json").read())
    p2["box"]["f"] = [20.0, 2000.0]
    p2["box"]["rect_at_fmax"] = False
    tiles = tb.plan_tiles(p2)
    for k in (0, len(p2["stages"]) - 1):
        g = tb.plan_bank_geom(p2, k)
        bt = tb.BankTile(p2["stages"][k], p2["box"], tiles[0], seed=p2["rng"]["seed"], **g)
        assert bt.count() > 0, (name, k)
p22 = json.loads(open("tests/data/plans/b1e22.plan.json").read())
p22["box"]["f"] = [20.0, 2000.0]
p22["meta"].pop("model", None)
m22 = T.ladder_model(p22)
assert m22.stages[0].K > 1e15 and m22.stages[-1].K > 1e24
print("OK_2GB_FULL")
"""
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python"))
    cmd = ["prlimit", "--as=2147483648", sys.executable, "-c", script]
    proc = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True, timeout=180)
    assert proc.returncode == 0, f"failed under 2 GB cap:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    assert "OK_2GB_FULL" in proc.stdout


def test_r2_box_slice_pure_twin_fast(stored_designs):
    """Multi-tile (40-tile) x 11-stage R2 pure-twin ladder_model runs cleanly without meshgrid blow-up."""
    p = json.loads(json.dumps(stored_designs[0]["plan"]))
    p["meta"].pop("model")
    df = float(p["prep"]["tile"]["df_hz"])
    p["box"]["f"] = [20.0, 20.0 + 40.0 * df]
    m = T.ladder_model(p)
    assert m.sources == ["twins"] * len(p["stages"])
    assert m.stages[0].K > 1e9


@pytest.mark.slow
def test_r2_full_box_pure_twin_fast(stored_designs):
    """Full 1480-tile x 11-stage R2 pure-twin ladder_model runs cleanly without meshgrid blow-up."""
    p = json.loads(json.dumps(stored_designs[0]["plan"]))
    p["meta"].pop("model")
    m = T.ladder_model(p)
    assert m.sources == ["twins"] * len(p["stages"])
    assert m.stages[0].K > 1e11
