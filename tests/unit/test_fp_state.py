# SPDX-License-Identifier: GPL-3.0-or-later
"""Regression tests for the MXCSR state (FTZ/DAZ leak across C entry points + robust descendant bound)
and lean_emit.project_status() Planner.olean check."""
import json
import math
import os
import subprocess
import sys
from pathlib import Path

import pytest

from vernier import bench_probes as bp, lean_emit as LE, lean_record as LR, lowlevel, planner_shapes as ps

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "python" / "vernier" / "data" / "frontier.jsonl"

SMALL_KERNELS = [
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


def _subnormals_intact():
    """Return True iff IEEE-754 subnormals are neither flushed to zero (FTZ) nor treated as zero (DAZ)."""
    tiny = math.nextafter(0.0, math.inf)
    return (tiny > 0.0) and ((tiny * 1.0) > 0.0)


def test_c_kernels_preserve_fp_state_and_unify0249_certificate():
    """Running every C kernel probe in-process must preserve MXCSR (no FTZ/DAZ leak) and leave the
    planner certificate of unify-0249 bit-identical to a fresh interpreter."""
    assert _subnormals_intact(), "test started with FTZ/DAZ already enabled"

    # Fresh interpreter reference for unify-0249
    code = (
        "import json, sys; from vernier import lean_record as LR; "
        f"row = [r for r in map(json.loads, open({str(ATLAS)!r})) if r['id'] == 'unify-0249'][0]; "
        "json.dump(LR.atlas_row_certificate(row), sys.stdout)"
    )
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python") + os.pathsep + os.environ.get("PYTHONPATH", ""))
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, env=env, timeout=180)
    assert r.returncode == 0, r.stderr[-2000:]
    fresh = json.loads(r.stdout)
    fresh.pop("created_utc", None)

    row = next(r for r in map(json.loads, open(ATLAS)) if r["id"] == "unify-0249")
    ll = lowlevel.load()
    for key in SMALL_KERNELS:
        bp.measure(ll, key, reps=2)
        assert _subnormals_intact(), f"C kernel {key['kernel']} leaked MXCSR FTZ/DAZ!"
        got = LR.atlas_row_certificate(row)
        got.pop("created_utc", None)
        assert got == fresh, f"certificate drifted after {key['kernel']}"
        assert got["meta"]["lean_inputs"]["surv"][1]["desc"] == "8"


def test_arb_floor_hi_invariant_to_subnormals():
    """_arb_floor_hi uses exact arb/Decimal integer arithmetic and handles 0 and integer boundaries cleanly."""
    from vernier import cert as _cert
    fl = _cert._flint()
    arb = fl.arb
    assert ps._arb_floor_hi(arb(0)) == 0
    assert ps._arb_floor_hi(arb(1)) == 1
    assert ps._arb_floor_hi(arb(7)) == 7
    assert ps._arb_floor_hi(arb("1e-320")) == 0
    assert ps._arb_floor_hi(arb("2.999999999999999")) == 2


def test_descendant_bound_invariant_under_forced_ftz_daz(tmp_path):
    """Even if an external library enables MXCSR FTZ/DAZ, stage_rect_descendant_bound and
    stage_rect_ancestor_bound still produce the exact same conservative value for unify-0249."""
    import shutil
    cc = shutil.which("cc")
    if cc is None or os.uname().machine not in ("x86_64", "amd64"):
        pytest.skip("requires x86_64 C compiler")
    src = tmp_path / "ftz.c"
    so = tmp_path / "ftz.so"
    src.write_text("#include <xmmintrin.h>\nvoid set_ftz(void){ _mm_setcsr(_mm_getcsr() | 0x8040u); }\n")
    subprocess.check_call([cc, "-shared", "-fPIC", str(src), "-o", str(so)])
    code = (
        "import ctypes, json, math; "
        "from vernier import planner_adapters as pa, planner_shapes as ps, prices; "
        f"row = next(r for r in map(json.loads, open({str(ATLAS)!r})) if r['id'] == 'unify-0249'); "
        "tab = prices.resolve_table('paper-V2'); "
        "ad = pa.AtlasShapeAdapter(row['shape']); "
        "ev = ad.evaluate({'atlas_row': row}, 1e40, ps.REF_BOX, ps.REF_DATA_LAYOUT, tab, objective='b_incl', "
        "alpha=0.01, p_det=0.9, max_ram_bytes=int(59 * 2**30)); "
        "pl = ev['plan']; "
        "d0 = ps.stage_rect_descendant_bound(pl, 0, 1); "
        "a0 = ps.stage_rect_ancestor_bound(pl, 0, 1); "
        f"ctypes.CDLL({str(so)!r}).set_ftz(); "
        "d1 = ps.stage_rect_descendant_bound(pl, 0, 1); "
        "a1 = ps.stage_rect_ancestor_bound(pl, 0, 1); "
        "assert int(math.floor(d0)) == 8 and d0 == d1, (d0, d1); "
        "assert a0 == a1, (a0, a1); "
        "print('OK', d0, d1)"
    )
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python") + os.pathsep + os.environ.get("PYTHONPATH", ""))
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, env=env, timeout=120)
    assert r.returncode == 0, r.stderr[-2000:]
    assert "OK" in r.stdout


def test_planner_budgets_identical_after_c_kernels():
    """Planner certificates for representative budgets (1e8, 1e10 — both sensitive to leaked FTZ/DAZ)
    are identical in a fresh process and after running every C kernel probe in-process."""
    from vernier import plan as P, planner
    budgets = [1e8, 1e10]
    code = (
        "import json, sys\n"
        "from vernier import plan as P, planner, planner_shapes as ps\n"
        "out = []\n"
        f"for b in {budgets!r}:\n"
        "    pdoc, cdoc, _ = planner.plan(ps.REF_BOX, ps.REF_DATA_LAYOUT, b, prices='paper-M2', objective='b_incl')\n"
        "    cdoc.pop('created_utc', None)\n"
        "    (cdoc.get('meta') or {}).pop('seconds', None)\n"
        "    out.append({'sha': P.sha256(pdoc), 'cert': cdoc})\n"
        "json.dump(out, sys.stdout)\n"
    )
    env = dict(os.environ, PYTHONPATH=str(ROOT / "python") + os.pathsep + os.environ.get("PYTHONPATH", ""))
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, env=env, timeout=180)
    assert r.returncode == 0, r.stderr[-2000:]
    fresh = json.loads(r.stdout)

    ll = lowlevel.load()
    for key in SMALL_KERNELS:
        bp.measure(ll, key, reps=2)
    assert _subnormals_intact()

    for b, ref in zip(budgets, fresh):
        pdoc, cdoc, _ = planner.plan(ps.REF_BOX, ps.REF_DATA_LAYOUT, b, prices="paper-M2", objective="b_incl")
        cdoc.pop("created_utc", None)
        (cdoc.get("meta") or {}).pop("seconds", None)
        assert P.sha256(pdoc) == ref["sha"], f"plan SHA drifted at budget {b}"
        assert cdoc == ref["cert"], f"certificate drifted at budget {b}"


def test_lean_project_status_requires_planner_olean(tmp_path, monkeypatch):
    """project_status() must require both GwReach/Design.olean and GwReach/Planner.olean."""
    monkeypatch.setattr(LE, "lake_path", lambda: "/usr/bin/true")
    (tmp_path / "lakefile.toml").write_text('name = "gw"\n')
    assert LE.project_status(str(tmp_path)) == "no-mathlib"

    ml = tmp_path / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    ml.parent.mkdir(parents=True)
    ml.write_bytes(b"")
    assert LE.project_status(str(tmp_path)) == "unbuilt"

    # Design.olean alone (a lean/ build from before Planner.lean) must NOT report 'ready'
    gw = tmp_path / ".lake" / "build" / "lib" / "lean" / "GwReach"
    gw.mkdir(parents=True)
    (gw / "Design.olean").write_bytes(b"")
    assert LE.project_status(str(tmp_path)) == "unbuilt"

    # Once Planner.olean is also present, status becomes 'ready'
    (gw / "Planner.olean").write_bytes(b"")
    assert LE.project_status(str(tmp_path)) == "ready"
