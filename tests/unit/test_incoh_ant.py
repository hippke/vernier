# SPDX-License-Identifier: GPL-3.0-or-later
"""incoh_ant/1 (vernier.cross_law): antenna-weighted shift-averaged law of INCOH_DIRECT lattice stages, checked against the exact
F-statistic response with real H1/L1 patterns; and the fail-closed check of rectangular cells the lattice does not resolve."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import cross_law as CL
from vernier import plan_law as PL

PLANS = Path(__file__).resolve().parents[2] / "reproduction" / "plans"


def _figure_plan(design_id):
    if not (PLANS / "index.json").is_file():
        pytest.skip("reproduction/plans not in this tree")
    e = next(x for x in json.loads((PLANS / "index.json").read_text())["plans"] if x["design_id"] == design_id)
    return json.loads((PLANS / e["plan"]).read_text())


@pytest.fixture(scope="module")
def plan():
    return _figure_plan("fr_pt_hp40")


@pytest.fixture(autouse=True)
def _law(monkeypatch):
    for v in ("VERNIER_CROSS_LAW", "VERNIER_JOINT_LAW", "VERNIER_SUBBIN_LAW"):
        monkeypatch.delenv(v, raising=False)


def _offsets(rng, n):
    x = rng.random((n, 3))
    a, b = x - np.round(x), x - 0.5 - np.round(x - 0.5)
    return np.where(((a * a).sum(1) < (b * b).sum(1))[:, None], a, b)


def test_true_response_above_law(plan):
    """Random lattice offsets, i.i.d. bin and column shifts, exact 4-dof response: for every polarisation the averaged miss is
    below the miss of the atoms at every signal strength."""
    k = 0
    st = plan["stages"][k]
    assert CL.incoh_applies(plan, k) and not CL.applies(plan, k)
    S = CL._samples(plan, k)
    g = PL.exec_provider_geom(plan, S["sp"])
    q, x, t, s, M = S["p"], S["x"], S["t"], S["s"], S["M"]
    aa, bb, ab = q[0] + q[1], q[0] - q[1], q[2]
    Ms = np.array([[aa.sum(-1), ab.sum(-1)], [ab.sum(-1), bb.sum(-1)]]).transpose(2, 0, 1)
    Mi, Mt = np.linalg.inv(Ms), Ms.sum(0)
    rng = np.random.default_rng(4)
    n = 400
    xi = 4 * math.sqrt(st["bank"]["mu"] / 5) * _offsets(rng, n) @ CL._cell_map(plan, k).T @ CL._whitener(plan, k, s).T
    B = np.stack([2 * math.pi * t / s, math.pi * t ** 2 / s ** 2, math.pi / 3 * t ** 3 / s ** 3])
    e = [2 * math.pi / g["P"] * x, math.pi * g["y"] * (x ** 2 - 1 / 12), math.pi / 3 * g["z"] * x ** 3]
    V = np.array([[1, 0], [0, 1], [1, 1], [1, -1], [1, 1j]], complex)
    keep = np.empty((n, len(V)))
    for i in range(n):
        ph = np.exp(1j * (np.tensordot(xi[i], B, 1) + (rng.random(M) - 0.5)[:, None] * e[0]
                          + (rng.random(M) - 0.5)[:, None] * e[1] + 0.5 * e[2]))
        X = np.array([[(ph * aa).sum(-1), (ph * ab).sum(-1)], [(ph * ab).sum(-1), (ph * bb).sum(-1)]]).transpose(2, 0, 1)
        for j, v in enumerate(V):
            y = X @ v
            keep[i, j] = np.einsum("si,sij,sj->", y.conj(), Mi, y).real / (v.conj() @ Mt @ v).real
    m, w, rec = CL.incoh_atoms(plan, k)
    assert w.sum() == pytest.approx(1.0, abs=1e-12) and np.all(w >= 0) and rec["law"] == CL.INCOH_TAG
    law = CL.keep_lower(m)
    dof, xt = int(st["select"]["dof"]), float(st["select"]["x"])
    from scipy import stats
    for lam in (200.0, 260.0, 330.0):
        true = stats.ncx2.cdf(xt, dof, lam * keep).mean(0)
        assert np.all(true <= stats.ncx2.cdf(xt, dof, lam * law) @ w)


def test_tilted_increment():
    """F(k, u) - F(k, 0) against direct sums; grows with k and u, concave in u."""
    e = (np.arange(40000) + 0.5) / 80000
    k, u = np.meshgrid(np.array([0.0, 1.0, 20.0]), np.array([0.0, 1.0, 50.0, 400.0]), indexing="ij")
    d, f0 = CL._tilted(k, u)
    for i in np.ndindex(k.shape):
        z0 = np.exp(k[i] * e ** 2).mean()
        assert f0[i] == pytest.approx(math.log(z0), abs=1e-7)
        assert d[i] == pytest.approx(math.log((np.exp(k[i] * e ** 2) * np.cosh(math.sqrt(u[i]) * e)).mean() / z0), abs=1e-7)
    assert np.all(np.diff(d, axis=0) >= 0) and np.all(np.diff(d, axis=1) >= 0)
    sl = np.diff(d, axis=1) / np.diff(u, axis=1)
    assert np.all(np.diff(sl, axis=1) <= 1e-12)


def test_ladder_uses_the_laws(plan, atlas_by_id):
    """Every INCOH_DIRECT / COH_SEGCOMB stage carries atoms; an unshifted INCOH_DIRECT provider takes the worst case."""
    for s, st in zip(PL.plan_ladder_stages(plan, cross=True), plan["stages"]):
        assert s["cross_rec"]["law"] == (CL.INCOH_TAG if st["combine"]["kind"] == "INCOH_DIRECT" else CL.LAW_TAG)
        assert "shift_geo" not in s
    p = atlas_by_id["n4-cert-076"]["plan"]
    assert CL.applies(p, 0) and not CL.incoh_applies(p, 0)
    r = PL.plan_ladder_stages(p, cross=True)[0]["cross_rec"]
    sig2 = PL.exec_provider_sigma(p, next(s for s in p["spectra"] if s["id"] == p["stages"][0]["spectra"]))[0] ** 2
    assert r["law"] == CL.LAW_TAG and r["Z"] > 1.1 * sig2      # unequal weights couple the bin and the column residual


def test_no_stage_keeps_the_uniform_weight_law():
    """Every metric-lattice stage of the published closed-form plans carries antenna-weighted atoms, including pattern children
    (certified pattern offsets, missing mass = miss); only coherent N = 1 COH_DIRECT banks (no residual modes) have none."""
    if not (PLANS / "index.json").is_file():
        pytest.skip("reproduction/plans not in this tree")
    seen = set()
    for e in json.loads((PLANS / "index.json").read_text())["plans"]:
        p = json.loads((PLANS / e["plan"]).read_text())
        if not PL.plan_has_closed_form_law(p):
            continue
        for k, st in enumerate(p["stages"]):
            if st["combine"]["kind"] != "COH_DIRECT":
                assert CL.applies(p, k) != CL.incoh_applies(p, k), (e["design_id"], k)
                seen.add(st["bank"].get("enclosure"))
    assert "pattern" in seen
    p = _figure_plan("cl_hp65")
    k = next(k for k, st in enumerate(p["stages"]) if st["bank"].get("enclosure") == "pattern")
    m, w, _ = CL.incoh_atoms(p, k)
    assert w.sum() == pytest.approx(1.0, abs=1e-12) and CL.keep_lower(m)[-1] == 0.0


def test_cell_map(plan):
    """The offset map is the generator's own: the identity for the plain lattice; a rotation times the contraction of the
    whitened f axis for a [111] bank with an integer bin stride."""
    assert np.allclose(CL._cell_map(plan, 2), np.eye(3), atol=1e-9)
    b = plan["stages"][0]["bank"]
    assert b.get("f_stride_q0")
    assert str(b.get("orient")) == "111"
    RRt = CL._cell_map(plan, 0) @ CL._cell_map(plan, 0).T
    assert 0.5 < RRt[0, 0] < 1 and np.allclose(RRt, np.diag([RRt[0, 0], 1, 1]), atol=1e-9)


def test_unresolved_cells_fail_closed(atlas_rows):
    """Plans whose executed lattice leaves a dimension unresolved are refused ('h' rows: one fdd node per tile
    against 10^3 - 10^4 fdd cells of the certified family); the published plans pass."""
    by = {r["id"]: r for r in atlas_rows}
    bad = PL.uncovered_cell_reasons(by["unify-0216"]["plan"])
    assert bad and all("fdd cell" in x for x in bad) and not by["unify-0216"]["certified"]
    assert not any(r["shape"] == "h" for r in atlas_rows if r.get("certified"))
    for e in json.loads((PLANS / "index.json").read_text())["plans"] if (PLANS / "index.json").is_file() else []:
        assert PL.uncovered_cell_reasons(json.loads((PLANS / e["plan"]).read_text())) == [], e["design_id"]
