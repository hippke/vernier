# SPDX-License-Identifier: GPL-3.0-or-later
"""[111]-oriented A3* stage-0 bank (bank "orient": "111").
- M = R S: S maps the parity lattice onto itself with S (2,0,0) = (1,1,1), R is a rotation, M upper triangular, det 1;
- the oriented lattice covers at sqrt(mu) (brute force, contracted to an integer stride) and its offset law is
  dominated by the A3* law (the certificate is unchanged);
- the uncontracted f step is sqrt(3)/2 of the [100] step at the same cell volume (fewer templates after contraction);
- the plan decoder accepts orient only on the stage-0 a3star bank, with minkowski_ellipsoid children."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import twins_bank as tb, twins, planner_shapes as ps

pytestmark = pytest.mark.smoke
ROOT = Path(__file__).resolve().parents[2]
PLAN = json.loads((ROOT / "examples/plans/i100_s24a.plan.json").read_text())


def test_m111_is_rotated_parity_lattice():
    M = np.array(tb.A3_M111)
    assert np.allclose(np.tril(M, -1), 0.0) and abs(np.linalg.det(M) - 1.0) < 1e-14
    S = np.array([[0.5, 0.0, -1.5], [0.5, 1.0, 1.5], [0.5, 0.0, 0.5]])   # S e0 = (1,1,1)/2, S e1 = e1, S e2 = (-3,3,1)/2
    R = M @ np.linalg.inv(S)
    assert np.allclose(R @ R.T, np.eye(3), atol=1e-14) and abs(np.linalg.det(R) - 1.0) < 1e-14
    # S maps the parity lattice {n0 = n1 = n2 mod 2} onto itself (basis (2,0,0), (1,1,1), (0,2,0) and its inverse)
    for Sx in (S, np.linalg.inv(S)):
        for v in ((2, 0, 0), (1, 1, 1), (0, 2, 0)):
            w = Sx @ np.array(v, float)
            assert np.allclose(w, np.round(w)) and len({int(round(x)) % 2 for x in w}) == 1
    assert np.allclose(S @ np.array([2.0, 0.0, 0.0]), [1.0, 1.0, 1.0])
    assert M[0, 0] * 2.0 == pytest.approx(math.sqrt(3.0))


def _stage(orient, q0):
    st = json.loads(json.dumps(PLAN["stages"][0]))
    st["bank"]["orient"] = orient
    st["bank"]["f_stride_q0"] = q0
    st["bank"].pop("contraction", None)
    return st


@pytest.mark.parametrize("orient", ["100", "111"])
def test_oriented_covering_and_offset_dominance(orient):
    st = _stage(orient, 1)
    G = np.array(tb.stage_metric(st, st["bank"]["metric"], 0.0))
    U = np.linalg.cholesky(G).T
    mu = float(st["bank"]["mu"])
    step_unc = 2.0 * tb.lattice_gen(_stage(orient, 0), "a3star", 0.0, 0.0)[0][0][0]
    fbin = step_unc / 1.37                         # stride 1 at kappa 1/1.37 (contracted)
    gen, fs = tb.lattice_gen(st, "a3star", fbin, 0.0)
    assert fs == 1 and 2.0 * gen[0][0] == pytest.approx(fbin, rel=1e-14)
    W = U @ np.array(gen)
    rng = np.random.default_rng(3)
    x = (rng.random((6000, 3)) - 0.5) * 6.0
    xw = x @ W.T
    c0 = np.round(x)
    best = np.full(len(x), np.inf)
    for d in np.ndindex(7, 7, 7):
        c = c0 + np.array(d) - 3
        ok = (np.mod(c[:, 0], 2) == np.mod(c[:, 1], 2)) & (np.mod(c[:, 1], 2) == np.mod(c[:, 2], 2))
        dist = np.sum((xw - c @ W.T) ** 2, axis=1)
        best = np.where(ok & (dist < best), dist, best)
    t = best / mu
    assert t.max() <= 1.0 + 1e-9
    tt, ww = (np.asarray(v) for v in twins.offset_law("a3star", 400))
    for u in np.linspace(0.05, 0.95, 19):
        assert np.mean(t <= u) >= ww[tt <= u].sum() - 0.02   # MC tolerance (6000 points)


def test_orient_fstep_and_cell_volume():
    g100 = np.array(tb.lattice_gen(_stage("100", 0), "a3star", 0.0, 0.0)[0])
    g111 = np.array(tb.lattice_gen(_stage("111", 0), "a3star", 0.0, 0.0)[0])
    assert abs(np.linalg.det(g111)) == pytest.approx(abs(np.linalg.det(g100)), rel=1e-12)
    assert g111[0, 0] / g100[0, 0] == pytest.approx(math.sqrt(3.0) / 2.0, rel=1e-12)
    assert g111[1, 0] == 0.0 and g111[2, 0] == 0.0 and g111[2, 1] == 0.0


def test_planner_auto_orient_rule():
    # [100] stride X in (1.155, 2): [111] keeps q = 1 with kappa' = kappa / 0.866
    q, k = ps.a3star_stride(1.4 * 0.86602540378443864676, 1.0)
    assert q == 1 and k == pytest.approx(1.0 / (1.4 * 0.86602540378443864676))
    assert ps.a3star_stride(0.9, 1.0) == (0, 1.0)


def _plan_doc(orient_stage, enclosure=None):
    p = json.loads(json.dumps(PLAN))
    p["stages"][orient_stage]["bank"]["orient"] = "111"
    if enclosure:
        p["stages"][1]["bank"]["enclosure"] = enclosure
    return p


def test_decoder_orient_rules(vernier_lib):
    from vernier import lowlevel, plan as planmod
    ll = vernier_lib
    ok = _plan_doc(0)
    assert ok["stages"][1]["bank"]["enclosure"] == "minkowski_ellipsoid"
    lowlevel.Plan(ll, planmod.canonical_bytes(ok))
    with pytest.raises(Exception):
        lowlevel.Plan(ll, planmod.canonical_bytes(_plan_doc(1)))          # children bank
