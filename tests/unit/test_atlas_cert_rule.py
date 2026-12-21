# SPDX-License-Identifier: GPL-3.0-or-later
"""Atlas rows certified under an older certifier rule are flagged:
their `certified` flag refers to refinement-stage caps sized with the independence survivor product (or
Q14), not the current rigorous bound of cert.py. They must be re-certified before use as certified designs, and the
planner's certified-row lookup does not reuse them."""
from vernier import planner_adapters as A, planner_atlas as PA
import pytest

pytestmark = pytest.mark.smoke


def test_rows_without_the_current_rule_are_flagged():
    rows = PA.load_atlas()
    stale = PA.stale_certified_rows(rows)
    n_cert = sum(1 for r in rows if r.get("certified"))
    assert n_cert > 0
    assert len(stale) == sum(1 for r in rows if r.get("certified") and r.get("cert_rule") != PA.CERT_RULE)
    assert all(not PA.row_cert_current(r) for r in stale)
    assert any(r.get("source", "").startswith("atlas:joint") for r in stale)


def test_row_cert_current():
    assert PA.row_cert_current({"certified": True, "cert_rule": PA.CERT_RULE})
    assert not PA.row_cert_current({"certified": True})
    assert not PA.row_cert_current({"certified": True, "cert_rule": "legacy-v0"})
    assert not PA.row_cert_current({"certified": False, "cert_rule": PA.CERT_RULE})


def test_lookup_skips_stale_rows():
    A._CERT_PARAM_CACHE.clear()
    try:
        stale = [r for r in PA.stale_certified_rows() if isinstance(r.get("params"), dict)]
        assert stale
        r = stale[0]
        assert A._lookup_certified_atlas_params(r["shape"], r["params"], "paper-V2") is None
    finally:
        A._CERT_PARAM_CACHE.clear()
