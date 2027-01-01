# SPDX-License-Identifier: GPL-3.0-or-later
"""A cluster declared by a cap overflow is reported as a flagged candidate (a cap never
drops a parent, overflow DECLARES a flagged cluster). Before the fix the executor counted declared clusters
(conformance clusters_declared) but emitted nothing, so a loud signal whose cluster overflowed a cap was lost."""
import json

import numpy as np
import pytest

from vernier import plan as planmod
from vernier.lowlevel import Plan, execute_tile
from vernier.run import duplicate_candidates

from test_zoom_fix import _make_b1e12_data, _slice_b1e12

DECL = 1 | 8  # VN_SF_CAP_DECLARED | VN_SF_FOLLOWUP
HEAD = 2      # VN_SF_CLUSTER_HEAD


@pytest.fixture(scope="module")
def ll(vernier_lib):
    return vernier_lib


@pytest.fixture(scope="module")
def slice_base(ll):
    plan, d = _slice_b1e12(ll, df_hz=0.5)
    data = _make_b1e12_data(ll, plan, d, mult=1.0, noise_scale=0.0, tile_id=0)
    g = plan.tile(0, data)
    inj = [{"f": g["f_c"] + 0.00123, "fd": g["fd_c"], "fdd": g["fdd_c"], "h0": 0.13, "cosi": 0.5, "psi": 0.3,
            "phi0": 0.7}]
    return d, data, inj


def _plan(ll, base_d, stage, cap):
    d = json.loads(json.dumps(base_d))
    d["stages"][stage]["select"]["cap"] = dict(cap, overflow="declare")
    return Plan(ll, planmod.canonical_bytes(d)), d


@pytest.mark.parametrize("follow", ["0", None])
@pytest.mark.parametrize("stage,cap", [(0, {"per_tile": 2}), (1, {"per_cluster": 1})])
def test_loud_injection_beyond_cap_is_a_flagged_candidate(ll, slice_base, stage, cap, follow, monkeypatch):
    """follow "0": the old executor (declared members are never parents). Default (declare-follow): the
    cluster is still reported as a declared candidate AND its loudest members keep searching, so the loud signal
    also reaches the final stage as an ordinary (non-declared) candidate above the final threshold."""
    if follow is None:
        monkeypatch.delenv("VERNIER_DECLARE_FOLLOW", raising=False)
    else:
        monkeypatch.setenv("VERNIER_DECLARE_FOLLOW", follow)
    base_d, data, inj = slice_base
    plan, d = _plan(ll, base_d, stage, cap)
    r = execute_tile(ll, plan, data, 0, flags=ll.lib.VN_EXEC_UNCERTIFIED, nthreads=1, inject=inj)
    conf, c = r["conformance"], r["candidates"]
    K = len(d["stages"])
    assert conf["clusters_declared"][stage] > 0, "the cap did not overflow: test set-up"
    if follow == "0":
        assert conf["survivors"][K - 1] == 0, "the declared cluster must not have been followed"
    else:
        assert conf["survivors"][K - 1] > 0, "declare-follow: the loudest members must reach the final stage"
        fin_rows = (c["flags"] & DECL) == 0
        assert fin_rows.any()
        j = int(np.flatnonzero(fin_rows)[np.argmax(c["stat"][fin_rows])])
        assert c["stat"][j] >= d["stages"][K - 1]["select"]["x"]
        assert abs(c["f"][j] - inj[0]["f"]) < 4.0 / d["stages"][K - 1]["T"]
        assert np.isfinite(c["chain"][j]).all()
    decl = (c["flags"] & DECL) == DECL
    assert decl.any(), "declared cluster dropped silently (E-1)"
    i = int(np.flatnonzero(decl)[np.argmax(c["stat"][decl])])
    assert c["flags"][i] & HEAD
    # the declaring stage is the last finite chain entry; the row's stat is that stage's statistic
    fin = np.flatnonzero(np.isfinite(c["chain"][i]))
    assert fin.max() == stage and c["chain"][i][stage] == c["stat"][i]
    assert c["cluster_size"][i] > cap.get("per_cluster", cap.get("per_tile"))
    T_k = d["stages"][stage]["T"]
    assert abs(c["f"][i] - inj[0]["f"]) < 4.0 / T_k
    assert c["stat"][i] > d["stages"][stage]["select"]["x"]


@pytest.mark.smoke
def test_declared_rows_are_not_duplicates():
    """Declared heads of two tiles at one template do not trip the I5 duplicate check (padded boxes overlap)."""
    K = 3
    chain = np.full((2, K), np.nan, np.float32)
    chain[:, 0] = 50.0
    cand = {"tile": np.array([3, 4]), "f": np.array([100.0, 100.0]), "fd": np.zeros(2), "fdd": np.zeros(2),
            "flags": np.array([DECL | HEAD, DECL | HEAD], np.uint32), "chain": chain}
    assert duplicate_candidates(cand) == []
    cand["chain"] = np.full((2, K), 50.0, np.float32)
    assert duplicate_candidates(cand) == [(0, 1)]
