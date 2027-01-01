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


# Rows whose stored D (from the original family certifier) lies above the package's own re-derivation by at most 0.5 %.
# An earlier atlas check kept such values inside its symmetric REL_TOL; the offline re-certification tool is now one-sided (a lower
# re-derivation always replaces the stored D). Frozen: this list may only shrink (now empty).
LEGACY_D_ABOVE_REDERIVATION = frozenset()


def test_stored_depth_not_above_own_rederivation(rows):
    """No certified row stores a depth above its own re-derivation on main (recert.D_main), legacy rows excepted."""
    over = {}
    for r in rows:
        if not r.get("certified"):
            continue
        h = r.get("recert") or {}
        assert h.get("D_main") is not None, f"certified row without a re-derivation record: {r['id']}"
        if float(r["D"]) > float(h["D_main"]) * (1.0 + 1e-12):
            over[r["id"]] = float(r["D"]) / float(h["D_main"]) - 1.0
    new = sorted(set(over) - LEGACY_D_ABOVE_REDERIVATION)
    assert not new, f"stored D above main's re-derivation (new rows): {new[:5]}"
    fixed = sorted(LEGACY_D_ABOVE_REDERIVATION - set(over))
    assert not fixed, f"legacy rows are no longer above their re-derivation; drop them from the list: {fixed[:5]}"
    assert max(over.values(), default=0.0) <= 0.005 + 1e-9


def test_lowered_rows_keep_their_010_values_for_the_legacy_mode(rows):
    """Rows lowered to their own re-derivation store D = floor4(recert.D_main) and keep the 0.1.0 depth in
    recert.D_v010; only the linear/1 legacy reproduction mode reads it back."""
    import math
    from vernier import planner_atlas as AT2, retained
    # rows withdrawn by the joint off-bin law (certified False, certificate removed) are not checked here
    lowered = [r for r in rows if "D_v010" in (r.get("recert") or {}) and r.get("certified")]
    assert lowered
    for r in lowered:
        assert float(r["D"]) == math.floor(float(r["recert"]["D_main"]) * 1e4) / 1e4, r["id"]
        # raised rows: strip-shift rows (residue-averaged certificate) lie above their 0.1.0 depth
        assert float(r["recert"]["D_v010"]) > float(r["D"]) or (r.get("params") or {}).get("strip_shift"), r["id"]
        legacy = AT2._row_for_law(r, retained.LINEAR)
        assert float(legacy["D"]) == float(r["recert"]["D_v010"]) and legacy["cert"] == r.get("cert_v010", r["cert"])
        assert AT2._row_for_law(r, "cos2/1")["D"] == r["D"]


def test_certified_row_certificates_meet_the_false_alarm_target(rows):
    """Every certified row's certificate: final-stage size term <= (1 - CAP_SIZE_SHARE) alpha and total <= alpha.
    (The row's embedded `plan` is a template; the certificate belongs to the planner-conformed plan.)"""
    from vernier import planner_shapes as ps
    final_kinds = ("final_union", "theoremF_pairs", "delta_tracks")
    for r in rows:
        if not r.get("certified"):
            continue
        c = r["cert"]
        a = float(c["alpha"])
        fin = [t for t in c["size"]["terms"] if t.get("kind") in final_kinds]
        assert fin, r["id"]
        assert all(float(t["value"]["hi"]) <= (1.0 - ps.CAP_SIZE_SHARE) * a * (1.0 + 1e-9) for t in fin), r["id"]
        assert float(c["size"]["total"]["hi"]) <= a, r["id"]


def _check_to_design(rid):
    import vernier
    from vernier import plan as P, planner_shapes as ps
    e = vernier.atlas()[rid]
    d = e.to_design()
    assert d.certificate is not None and d.certified, rid
    assert P.sha256(d.raw_plan) == e.raw["cert"]["plan_sha256"], rid
    assert float(ps.final_size_bound(d.raw_plan)[0]) <= (1.0 - ps.CAP_SIZE_SHARE) * 0.01 * (1.0 + 1e-9), rid
    assert float(d.depth) <= float(e.depth) + 1e-12, rid


@pytest.mark.parametrize("rid", ["n4-cert-022", "ss-scbcc-e2250", "unify-0239"])   # unify-0000 (R3ps) withdrawn by the joint off-bin law (fails closed)
def test_to_design_returns_the_certified_conformant_plan(rid):
    """AtlasEntry.to_design() returns the conformed plan its certificate belongs to (meets the false-alarm target),
    also for rows whose template plan does not (n4-cert-022: template final_size_bound ~4e3)."""
    _check_to_design(rid)


@pytest.mark.slow
def test_to_design_is_certified_and_conformant_for_every_certified_row(rows):
    """Every certified, executable row; rows flagged certified-but-not-executable raise a clear error instead."""
    import vernier
    a = vernier.atlas(certified_only=False)
    for r in rows:
        if not r.get("certified"):
            continue
        if r.get("executable", True) is False:
            with pytest.raises(ValueError, match="not executable"):
                a[r["id"]].to_design()
            continue
        _check_to_design(r["id"])
