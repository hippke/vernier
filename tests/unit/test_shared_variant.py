# SPDX-License-Identifier: GPL-3.0-or-later
"""Combine variant INCOH_DIRECT "shared" (VN_VAR_SHARED = 5, appended enum value).
The plan selects the shared stage evaluation; output identical to child_batch; only k >= 1 children banks."""
import copy
import json
import sys
from pathlib import Path

import pytest

from vernier import lowlevel
from vernier import plan as planmod

ROOT = Path(__file__).resolve().parents[2]
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_omp_nested_list import _synthetic  # noqa: E402  (same synthetic tile data)
import _subbox as subbox  # noqa: E402


def _plan():
    return json.loads((ROOT / "tests/data/plans/b1e12.plan.json").read_text())


@pytest.fixture(scope="module")
def shared_slice(vernier_lib):
    ll = vernier_lib
    full = _plan()
    t = lowlevel.Plan(ll, planmod.canonical_bytes(full)).tile(0)
    p = subbox.derive_tile_slice(full, t, t["f"][0] + 1.0, 0.25)
    k = next(i for i, st in enumerate(p["stages"]) if i > 0 and st["combine"]["kind"] == "INCOH_DIRECT")
    cp0 = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp0.tile(0)))
    return p, k, data


def test_decoder_accepts_shared_only_on_children_banks(vernier_lib):
    ll = vernier_lib
    p = _plan()
    k = next(i for i, st in enumerate(p["stages"]) if i > 0 and st["combine"]["kind"] == "INCOH_DIRECT")
    q = copy.deepcopy(p)
    q["stages"][k]["combine"]["variant"] = "shared"
    lowlevel.Plan(ll, planmod.canonical_bytes(q))                       # valid
    bad = copy.deepcopy(p)
    bad["stages"][0]["combine"] = {"kind": "INCOH_DIRECT", "variant": "shared"}
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(ll, planmod.canonical_bytes(bad))


def test_shared_variant_counts_equal_child_batch(vernier_lib, shared_slice, monkeypatch, capfd):
    ll = vernier_lib
    p, k, data = shared_slice
    monkeypatch.delenv("VERNIER_SHARED_STAGES", raising=False)
    res = {}
    for var in ("child_batch", "shared"):
        q = copy.deepcopy(p)
        q["stages"][k]["combine"]["variant"] = var
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(q))
        if var == "shared":
            monkeypatch.setenv("VERNIER_SHARED_CHECK", "1")              # the executor compares with the list path
        c = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)["conformance"]
        res[var] = ([int(x) for x in c["evaluated"]], [int(x) for x in c["survivors"]])
    assert res["shared"][1][k] > 0
    assert res["shared"][1] == res["child_batch"][1]                    # survivors per stage identical
    # evaluated: the shared pass counts each child once (union), the list path counts duplicates
    assert all(a <= b for a, b in zip(res["shared"][0], res["child_batch"][0]))
    err = capfd.readouterr().err
    line = [l for l in err.splitlines() if l.startswith(f"SHARED_CHECK tile 0 stage {k}:")]
    assert line, "the shared stage did not run (plan variant not honoured)"
    for key in ("stat_diff 0 ", "field_diff 0 ", "only_list 0 ", "only_shared 0 ", "order_same 1"):
        assert key in line[0], line[0]


def test_shared_tile_multistrip_exact(vernier_lib, shared_slice, monkeypatch, capfd):
    """Shared-stage tiling: forced small strip cap (multi-strip tiling along c0) is bit-identical to list (v2 and plain)."""
    ll = vernier_lib
    p, k, data = shared_slice
    q = copy.deepcopy(p)
    q["stages"][k]["combine"]["variant"] = "shared"
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(q))
    monkeypatch.delenv("VERNIER_SHARED_STAGES", raising=False)
    monkeypatch.setenv("VERNIER_SHARED_TILE_CELLS", "25000")
    monkeypatch.setenv("VERNIER_SHARED_CHECK", "1")
    monkeypatch.setenv("VERNIER_SHARED_PROF", "1")
    for pp in ("0", "1"):
        monkeypatch.setenv("VERNIER_SHARED_PP", pp)
        lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)
        err = capfd.readouterr().err
        prof = [l for l in err.splitlines() if l.startswith(f"SHARED_PROF stage {k}:")]
        chk = [l for l in err.splitlines() if l.startswith(f"SHARED_CHECK tile 0 stage {k}:")]
        assert prof and "strips " in prof[0] and "strips 1 " not in prof[0], prof
        assert chk, err
        for key in ("stat_diff 0 ", "field_diff 0 ", "only_list 0 ", "only_shared 0 ", "order_same 1"):
            assert key in chk[0], chk[0]
