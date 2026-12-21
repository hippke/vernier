# SPDX-License-Identifier: GPL-3.0-or-later
"""Atlas integrity checks: every certified atlas row passes the planner's structural checks and carries a
certification basis; cert_basis="main" rows agree with their recorded re-derivation. The full re-certification
(planner checks incl. de-chirp guard, caps, final-threshold sizing, reference-RAM tile fitting, exact family certifiers)
is run by the maintainer tool; this test runs the cheap parts on all rows."""
import importlib.util
import os
from pathlib import Path

import pytest

from vernier import plan as planmod, planner_atlas as AT

ROOT = Path(__file__).resolve().parents[2]
_AR_PATH = ROOT / "tools" / "atlas_recert.py"
if _AR_PATH.is_file():   # maintainer tool; a source tree without tools/ skips the checks that use it
    _spec = importlib.util.spec_from_file_location("atlas_recert", _AR_PATH)
    AR = importlib.util.module_from_spec(_spec)
    _spec.loader.exec_module(AR)
else:
    AR = None
needs_ar = pytest.mark.skipif(AR is None, reason="tools/atlas_recert.py not in this tree")


@pytest.fixture(scope="module")
def rows():
    import json
    with open(AT.DEFAULT_ATLAS_PATH) as f:
        return [json.loads(ln) for ln in f if ln.strip()]


@needs_ar
def test_certified_rows_pass_structural_checks(rows):
    cert = [r for r in rows if r.get("certified")]
    assert len(cert) >= 300
    bad = {r["id"]: AR.structural_problems(r) for r in cert}
    bad = {k: v for k, v in bad.items() if v}
    assert not bad, f"{len(bad)} certified rows fail structural checks, e.g. {list(bad.items())[:3]}"
    for r in cert:
        assert r.get("cert_basis") in ("main", AR.LABEL_BASIS), r["id"]
        planmod.validate(r["plan"])


def test_uncertified_rows_carry_a_reason(rows):
    for r in rows:
        if not r.get("certified"):
            assert r.get("uncertified_reason") or (r.get("cert_audit") or {}).get("uncertified_reason"), r["id"]


@needs_ar
def test_main_rows_agree_with_their_rederivation(rows):
    main = [r for r in rows if r.get("certified") and r.get("cert_basis") == "main"]
    assert len(main) >= 100
    for r in main:
        h = r.get("recert") or {}   # latest re-certification record
        assert h.get("D_main") is not None, r["id"]
        assert abs(float(r["D"]) / float(h["D_main"]) - 1.0) <= AR.REL_TOL + 1e-6, (r["id"], r["D"], h["D_main"])


@needs_ar
@pytest.mark.external_data
@pytest.mark.timeout(300)   # > 30 s under make test-full load
def test_two_main_rows_rederive_on_main(rows):
    """Fast re-derivation through the maintainer tool's path when external certifiers are present."""
    ext_root = os.environ.get("VERNIER_EXTERNAL_CERT_ROOT", "")
    tools = os.path.join(ext_root, "cert_tools") if ext_root else ""
    reach = os.path.join(ext_root, "reach") if ext_root else ""
    extra = os.path.join(ext_root, "extra") if ext_root else ""
    if not (tools and os.path.isdir(tools) and os.path.isdir(reach)):
        pytest.skip("external certifiers not available")
    AR._init(tools, extra, reach)
    main = {r["id"]: r for r in rows if r.get("certified") and r.get("cert_basis") == "main"}
    def rec(r):
        return r.get("recert") or {}
    picks = [next((r for r in main.values() if rec(r).get("method") == m), None)
             for m in ("exact_n4_cert+c1c2", "c1_closed_form_law", "exact_R9_AZF_exact")]
    picks = [p for p in picks if p is not None and rec(p).get("ram_GiB") is not None]
    assert picks
    for r in picks:
        before = dict(r, D=rec(r).get("D_before", r["D"]))
        res = AR.recert_row(before, 59 * (1 << 30))
        assert not res.get("fail"), (r["id"], res.get("fail"))
        assert abs(res["D_main"] / float(rec(r)["D_main"]) - 1.0) < 1e-6, (r["id"], res["D_main"], rec(r)["D_main"])
