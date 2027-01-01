# SPDX-License-Identifier: GPL-3.0-or-later
"""AtlasEntry.depth is the certified depth of certified rows, and to_design() never attaches a certificate to an
uncertified (withdrawn) row: the public atlas API must not report depths the current certificate does not give."""
import pytest

import vernier


@pytest.fixture(scope="module")
def full_atlas():
    return vernier.atlas(certified_only=False)


def test_certified_depth_is_the_certificate_depth(full_atlas):
    n = 0
    for e in full_atlas:
        if not e.certified:
            continue
        c = e.raw.get("cert")
        assert isinstance(c, dict), e.id
        assert e.depth == float(c["power"]["D_P"]), e.id
        # caps only lower the family value D; certificates that stand alone may exceed it (metric lattices under the
        # antenna-weighted laws, complete N2 entries)
        m = c["meta"]
        alone = (m.get("c1c2") or {}).get("cross_law") or (m.get("n2_stage0_fidelity") or {}).get("family_cap")
        # mtf rows: D is the family depth carried to the raised final threshold by a ratio, the certificate re-derives it
        tol = 3e-3 if e.shape == "mtf" else 0.0
        assert alone or e.depth <= float(e.raw.get("D", 0.0)) * (1.0 + tol) + 1e-9, e.id
        n += 1
    assert n > 0


def test_uncertified_rows_report_their_estimate(full_atlas):
    for e in full_atlas:
        if not e.certified:
            assert e.depth == float(e.raw.get("D", 0.0)), e.id


def test_best_and_filter_rank_by_certified_depth(full_atlas):
    certified = vernier.atlas()
    for b in (1e13, 1e15, 1e17, 1e19):
        e = certified.best(max_cost=b)
        if e is None:
            continue
        assert all(x.depth <= e.depth for x in certified.filter(max_cost=b)), b


@pytest.mark.parametrize("rid", ["ss-scbcc-e2475", "sma-n4_e1800_u0544_k5"])
def test_withdrawn_row_gets_no_stored_certificate(full_atlas, rid):
    e = full_atlas[rid]
    assert not e.certified
    try:
        d = e.to_design()
    except ValueError:
        return   # the planner cannot conform it: also no certificate
    assert d.certificate is None and not d.certified, rid
