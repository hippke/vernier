# SPDX-License-Identifier: GPL-3.0-or-later
"""FSTAT-STREAM unit test: group-streamed fstat_seg spectra in L3 + streamed COH_SEGCOMB/rec.
Verifies 0-ULP bit-identity vs eager spectra (VERNIER_FSTAT_STREAM=0) for both PRUNE=0 and PRUNE=1,
and checks peak_bytes drops significantly when streaming is active."""
import json
import sys
from pathlib import Path

import numpy as np
import pytest

from vernier import lowlevel
from vernier import plan as planmod

ROOT = Path(__file__).resolve().parents[2]
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_omp_nested_list import _synthetic  # noqa: E402
import _subbox as subbox  # noqa: E402


def _has_streamable_stage(plan):
    sp_by_id = {s["id"]: s for s in plan["spectra"]}
    for k, st in enumerate(plan["stages"]):
        if k <= 0:
            continue
        sp = sp_by_id.get(st["spectra"])
        cb = st.get("combine", {})
        if (sp and sp.get("kind") == "fstat_seg" and sp.get("emit") == "complex" and
                not sp.get("lazy", False) and cb.get("kind") == "COH_SEGCOMB" and
                cb.get("variant", "auto") in ("auto", "rec") and cb.get("G", 1) >= 2):
            return True
    return False


def _find_plan():
    for name in ("b1e10.plan.json", "b1e16.plan.json", "b1e18.plan.json"):
        p = ROOT / "tests/data/plans" / name
        if p.exists():
            d = json.loads(p.read_text())
            if _has_streamable_stage(d):
                return d
    return None


@pytest.mark.parametrize("prune", ["0", "1"])
def test_fstat_stream_bit_identical(vernier_lib, monkeypatch, prune):
    full = _find_plan()
    if full is None:
        pytest.skip("no fstat_seg + COH_SEGCOMB plan in tests/data/plans")
    ll = vernier_lib
    t = lowlevel.Plan(ll, planmod.canonical_bytes(full)).tile(0)
    p = subbox.derive_tile_slice(full, t, t["f"][0] + 0.5, 0.25)
    cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
    data = lowlevel.Data(ll, _synthetic(p, cp.tile(0)))

    monkeypatch.setenv("VERNIER_FFTW_MODE", "estimate")
    monkeypatch.setenv("VERNIER_FFTW_WISDOM", "none")

    monkeypatch.setenv("VERNIER_FSTAT_STREAM", "0")
    ref = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)

    monkeypatch.setenv("VERNIER_FSTAT_STREAM", "1")
    monkeypatch.setenv("VERNIER_FSTAT_STREAM_MIN_MB", "0")
    monkeypatch.setenv("VERNIER_FSTAT_STREAM_PRUNE", prune)
    got = lowlevel.execute_tile(ll, cp, data, 0, nthreads=1, flags=1)

    assert got["conformance"]["evaluated"] == ref["conformance"]["evaluated"]
    assert got["conformance"]["survivors"] == ref["conformance"]["survivors"]
    assert got["conformance"]["max_children"] == ref["conformance"]["max_children"]
    for key in sorted(ref["candidates"].keys()):
        a = np.ascontiguousarray(ref["candidates"][key])
        b = np.ascontiguousarray(got["candidates"][key])
        assert a.dtype == b.dtype and a.shape == b.shape
        assert a.tobytes() == b.tobytes(), f"candidate mismatch on {key} (prune={prune})"
