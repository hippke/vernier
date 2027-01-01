# SPDX-License-Identifier: GPL-3.0-or-later
"""cross_ant/1 (vernier.cross_law): antenna-weighted cross term of COH_SEGCOMB lattice stages, executed-centre factor, and
the family cap of complete N2 certificates."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import antenna_ab as AB
from vernier import condy_law as CY
from vernier import cross_law as CL
from vernier import gap_law as GL
from vernier import n2_fidelity as N2
from vernier import plan_law as PL
from vernier import twins_bank as TB


PLANS = Path(__file__).resolve().parents[2] / "reproduction" / "plans"


def _figure_plan(design_id):
    if not (PLANS / "index.json").is_file():
        pytest.skip("reproduction/plans not in this tree")
    e = next(x for x in json.loads((PLANS / "index.json").read_text())["plans"] if x["design_id"] == design_id)
    return json.loads((PLANS / e["plan"]).read_text())


@pytest.fixture(scope="module")
def plan():
    return _figure_plan("cl_hp45")


@pytest.fixture(autouse=True)
def _law(monkeypatch):
    for v in ("VERNIER_CROSS_LAW", "VERNIER_N2_FAMILY_CAP", "VERNIER_JOINT_LAW"):
        monkeypatch.delenv(v, raising=False)


def _stage(plan):
    return next(k for k in range(len(plan["stages"])) if CL.applies(plan, k))


def test_residual_moves_with_the_shift():
    """Why the law takes the worst residual for every offset: one segment, offset u ~ U[-0.6, 0.6] bins, source on a bin centre.
    The reader takes the bin nearest to the template, so the phase error is round(u); a fixed residual |w| <= 1/2 with u averaged
    underestimates the miss."""
    u = (np.arange(200000) + 0.5) / 200000 * 1.2 - 0.6
    eps = -u - np.floor(-u + 0.5)
    for m0 in (0.9, 0.99):
        true = float(((u + eps) ** 2 > m0).mean())
        fixed = max(float(((u + w) ** 2 > m0).mean()) for w in np.linspace(-0.5, 0.5, 101))
        mink = float(((np.abs(u) + 0.5) ** 2 > m0).mean())
        assert fixed < true <= mink


def test_true_fstat_response_above_law(plan):
    """Exact antenna-weighted response (2 x 2 generalised eigenvalue: worst over all complex amplitude pairs, e^{i Phi} summed
    on an independent time grid) >= cos^2(sqrt m) for random and adversarial residual corners."""
    rng = np.random.default_rng(2)
    k = _stage(plan)
    st = plan["stages"][k]
    sp = {s["id"]: s for s in plan["spectra"]}[st["spectra"]]
    g = PL.exec_provider_geom(plan, sp)
    segs = GL.stage_segments(plan, k)
    G = len(segs[0][2])
    prov = np.array([q for s in segs for q in s[2]])
    M, N, T = len(prov), len(segs), float(sp["T_seg"])
    x, w = np.polynomial.legendre.leggauss(80)
    x = 0.5 * x
    t = prov.mean(1)[:, None] - plan["box"]["ref_time_gps"] + T * x
    sky = plan["box"]["sky"]
    pats = AB._patterns(["H1", "L1"], sky["ra"], sky["dec"], prov[0, 0], prov[-1, 1])
    Wm = np.zeros((2, 2) + t.shape)
    for X in ("H1", "L1"):
        a, b = (v.reshape(t.shape) for v in AB._eval_ab(pats[X], (t + plan["box"]["ref_time_gps"]).ravel()))
        Wm += np.array([[a * a, a * b], [a * b, b * b]]) * w
    Mg = Wm.sum(-1).reshape(2, 2, N, G).sum(-1)
    Mgi = np.linalg.inv(np.moveaxis(Mg, -1, 0))
    Li = np.linalg.inv(np.linalg.cholesky(Mg.sum(-1)))

    def response(Phi):
        X = np.moveaxis((Wm * np.exp(1j * Phi)).sum(-1).reshape(2, 2, N, G).sum(-1), -1, 0)
        Q = np.einsum("gji,gjk,gkl->il", X.conj(), Mgi, X)
        return float(np.linalg.eigvalsh(Li @ Q @ Li.T)[0])

    e = np.stack([2 * math.pi / g["P"] * x, math.pi * g["y"] * (x ** 2 - 1 / 12), math.pi / 3 * g["z"] * x ** 3])
    s = 0.5 * st["L"]
    sc = np.array([s, s ** 2, s ** 3])
    Gm = np.array(TB.stage_metric(st, st["bank"]["metric"], TB.plan_bank_geom(plan, k)["t_centre"])) / np.outer(sc, sc)
    U = np.linalg.cholesky(Gm).T
    B = np.stack([2 * math.pi * t / s, math.pi * (t / s) ** 2, math.pi / 3 * (t / s) ** 3])
    coef = CL._coef(CL._forms(plan, k))
    worst_c4 = 1.0
    for i in range(12):
        v = rng.normal(size=3)
        v *= math.sqrt(st["bank"]["mu"]) * (0.0 if i == 0 else rng.random() ** (1 / 3)) / np.linalg.norm(v)
        A = np.tensordot(np.linalg.solve(U, v), B, 1)
        Ac = A - A.reshape(N, -1).mean(1).repeat(G)[:, None]
        law = math.cos(math.sqrt(float(CL._m_of(coef, v[None])[0]))) ** 2
        c4 = math.cos(math.sqrt(v @ v) + PL.exec_provider_sigma(plan, sp)[0]) ** 2
        corners = np.array([(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)], float)
        for mode in range(4):
            if mode < 3:
                psi = mode * math.pi / 3
                p = Wm[0, 0] * math.cos(psi) ** 2 + Wm[1, 1] * math.sin(psi) ** 2 + Wm[0, 1] * math.sin(2 * psi)
                sg = corners[((Ac[None] + 0.5 * (corners @ e)[:, None, :]) ** 2 * p[None]).sum(-1).argmax(0)]
            else:
                sg = rng.choice([-1.0, 1.0], size=(M, 3))
            r = response(A + 0.5 * sg @ e)
            assert r >= law
            worst_c4 = min(worst_c4, r - c4)
    assert worst_c4 < 0.0          # the uniform-weight C-4 value is not a pointwise bound here: cross_ant/1 replaces it, no min


def test_atoms_bound_and_convergence(plan):
    k = _stage(plan)
    m, w, rec = CL.stage_atoms(plan, k)
    assert w.sum() == pytest.approx(1.0, abs=1e-12) and np.all(np.diff(m) >= 0)
    # independent offsets on the cell: the atoms dominate their distribution
    rng = np.random.default_rng(1)
    x = rng.random((40000, 3))
    a, b = x - np.round(x), x - 0.5 - np.round(x - 0.5)
    v = np.where(((a * a).sum(1) < (b * b).sum(1))[:, None], a, b) * 4 * math.sqrt(plan["stages"][k]["bank"]["mu"] / 5)
    mv = np.sort(CL._m_of(CL._coef(CL._forms(plan, k)), v))
    for q in (0.1, 0.5, 0.9, 0.99):
        assert np.interp(q, np.cumsum(w), m) >= mv[int(q * mv.size)] * (1 - 0.01)
    m2, w2, _ = CL.stage_atoms(plan, k, n_half=12)
    assert float(m2 @ w2) >= float(m @ w) * (1 - 1e-3)      # coarser cubes only raise the bound


def test_quadrature_margin(plan, monkeypatch):
    """Doubling the nodes moves the forms by less than the outward margin M_REL."""
    k = _stage(plan)
    c0, z0 = CL._coef(CL._forms(plan, k))
    monkeypatch.setattr(CL, "GL_PER_RAD", 2 * CL.GL_PER_RAD)
    monkeypatch.setattr(CL, "GL_MIN", 2 * CL.GL_MIN)
    c1, z1 = CL._coef(CL._forms(plan, k))
    assert np.max(np.abs(c1 - c0)) < 0.3 * CL.M_REL * np.max(np.abs(c0)) and np.max(np.abs(z1 / z0 - 1)) < 0.3 * CL.M_REL


def test_switch_and_consumers(plan, monkeypatch):
    k = _stage(plan)
    on = PL.plan_ladder_stages(plan, cross=True)
    assert on[k].get("cross") is not None
    r, w = CY.atom_sets(on[k])[0]
    m = CL.stage_atoms(plan, k)[0]
    assert np.array_equal(r, on[k]["cross"][0]) and np.array_equal(w, on[k]["cross"][1])
    assert np.allclose(r, np.cos(np.sqrt(m)) ** 2) and np.all(CL.keep_lower(m, 0.97) < r)
    # default call (planner searches) and the off switch: rows of C-4, bit-identical
    off = PL.plan_ladder_stages(plan)
    monkeypatch.setenv("VERNIER_CROSS_LAW", "c4")
    off2 = PL.plan_ladder_stages(plan, cross=True)
    assert all("cross" not in s and "centre_alpha" not in s for s in off + off2)
    assert [(s["mu"], s["sigma"], s["L"]) for s in off] == [(s["mu"], s["sigma"], s["L"]) for s in off2]
    assert PL.c1_c2_depth(plan, 1e3)["cross_law"] is None
    monkeypatch.setenv("VERNIER_CROSS_LAW", "bogus")
    with pytest.raises(ValueError):
        CL.enabled()


def test_centre_alpha(monkeypatch):
    """Lattice and segments share one epoch (factor 1); a lattice about -T / 2, as a partition of the window into two
    blocks would give for the single-block final stage, is charged."""
    plan = _figure_plan("fr_pt_hp30")
    K = len(plan["stages"]) - 1
    assert all(CL.centre_alpha(plan, k) == 1.0 for k in range(K + 1))
    monkeypatch.setattr(TB, "_stage_centre", lambda p, st: -0.5 * st["T"])
    assert CL.centre_alpha(plan, K) > 100


def test_n2_complete_certificate_stands_alone(monkeypatch):
    """hp00's entry (law v6 + per-segment pass) is complete: the family value no longer caps it; entries without the
    per-segment pass stay capped; the scaled-down-start ratio stays."""
    e = [r for r in N2._rows().values() if r.get("plan_ref") == "fig_hp00_rc34"][0]
    assert N2.complete_entry(e) and e["D_cap_base"] == pytest.approx(26.70668)
    for bad in ({"D_raw_seg": None}, {"law_version": 5}, {"stages_ge1": None}, {"per_segment": "pending"}):
        assert not N2.complete_entry({**e, **bad})
    plan = {"stages": [{}]}
    monkeypatch.setattr(N2, "applies", lambda p: True)
    monkeypatch.setattr(N2, "lattice_key", lambda p, full=True: "k")
    from vernier import pr_fidelity as PR
    monkeypatch.setattr(PR, "applies", lambda p: False)
    run = lambda ent, D, ds: N2._certificate_adjust_s0(plan, D, d_start=ds)[0]  # noqa: E731
    for ent, want in ((e, e["D_cap_base"]), ({**e, "D_raw_seg": None}, 25.6)):
        monkeypatch.setattr(N2, "_rows", lambda ent=ent: {(None, "k"): ent})
        assert run(ent, 25.6, 25.6) == pytest.approx(want)
    monkeypatch.setattr(N2, "_rows", lambda: {(None, "k"): e})
    half = 0.5 * e["D_base_row"]
    assert run(e, half, half) == pytest.approx(0.5 * e["D_cap_base"])
    monkeypatch.setenv("VERNIER_N2_FAMILY_CAP", "always")
    assert run(e, 25.6, 25.6) == pytest.approx(25.6)
