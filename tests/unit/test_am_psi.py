# SPDX-License-Identifier: GPL-3.0-or-later
"""Per-orientation antenna-pattern capture law of per-detector power stages (am_capture MODE psi_cells)."""
import json
import math
from pathlib import Path

import numpy as np
import pytest
from scipy import stats

from vernier import am_capture as am


@pytest.fixture(autouse=True)
def _offbin_audit_mode(monkeypatch):
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery."""
    monkeypatch.setenv("VERNIER_OFFBIN", "off")


ATLAS = Path(__file__).resolve().parents[2] / "python" / "vernier" / "data" / "frontier.jsonl"
STORED = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"


def _row(rid):
    for line in ATLAS.open():
        r = json.loads(line)
        if r["id"] == rid:
            return r
    raise KeyError(rid)


def _jks(cosi, psi, phi0):
    Ap, Ax = 0.5 * (1.0 + cosi * cosi), cosi
    c2, s2, cp, sp = math.cos(2 * psi), math.sin(2 * psi), math.cos(phi0), math.sin(phi0)
    return (np.array([Ap * cp * c2 - Ax * sp * s2, Ap * cp * s2 + Ax * sp * c2]),
            np.array([-Ap * sp * c2 - Ax * cp * s2, -Ap * sp * s2 + Ax * cp * c2]))


def _synthetic(rng, cond=1.0):
    """Random M > 0 and 0 <= Q <= M (Q = M^1/2 K M^1/2 with 0 <= K <= I); cond scales M's anisotropy."""
    U = np.linalg.qr(rng.normal(size=(2, 2)))[0]
    M = U @ np.diag([1.0, 1.0 / cond]) @ U.T
    V = np.linalg.qr(rng.normal(size=(2, 2)))[0]
    K = V @ np.diag(rng.uniform(0.0, 1.0, 2)) @ V.T
    w, E = np.linalg.eigh(M)
    Mh = E @ np.diag(np.sqrt(w)) @ E.T
    return M, Mh @ K @ Mh


def test_rho_is_the_jks_ratio_and_phi0_free():
    rng = np.random.default_rng(3)
    for _ in range(20):
        M, Q = _synthetic(rng, cond=rng.uniform(1, 50))
        c, psi = rng.uniform(-1, 1), rng.uniform(0, math.pi)
        vals = []
        for phi0 in rng.uniform(0, 2 * math.pi, 4):
            vc, vs = _jks(c, psi, phi0)
            vals.append((vc @ Q @ vc + vs @ Q @ vs) / (vc @ M @ vc + vs @ M @ vs))
        assert np.ptp(vals) < 1e-12
        assert am.rho_exact(M, Q, c, psi) == pytest.approx(vals[0], rel=1e-12)


def test_rho_at_linear_polarisation_reaches_lambda_min():
    """c = 0: the amplitude pair sweeps every unit vector, so min over psi of rho = lambda_min(M^-1 Q) exactly."""
    rng = np.random.default_rng(4)
    M, Q = _synthetic(rng, cond=20)
    lam = np.min(np.linalg.eigvals(np.linalg.solve(M, Q)).real)
    r = am.rho_exact(M, Q, 0.0, np.linspace(0, math.pi, 200001))
    assert r.min() == pytest.approx(lam, rel=1e-6)


@pytest.mark.parametrize("cond", [1.0, 5.0, 200.0])
def test_cell_min_is_the_exact_cell_minimum(cond):
    rng = np.random.default_rng(int(cond))
    M, Q = _synthetic(rng, cond)
    eps = np.array([0.0, 0.1, 0.5, 0.9, 1.0])
    N = 16
    v = am.cell_min_rho(M, Q, eps, N)
    for i in range(N):
        w = np.linspace(2 * math.pi * i / N, 2 * math.pi * (i + 1) / N, 4001)
        for a, e in enumerate(eps):
            num = 0.5 * np.trace(Q) + e * (0.5 * (Q[0, 0] - Q[1, 1]) * np.cos(w) + Q[0, 1] * np.sin(w))
            den = 0.5 * np.trace(M) + e * (0.5 * (M[0, 0] - M[1, 1]) * np.cos(w) + M[0, 1] * np.sin(w))
            dense = np.min(num / den)
            assert v[a, i] <= dense + 1e-12
            assert v[a, i] >= dense - 1e-6 * max(1.0, abs(dense))


@pytest.mark.parametrize("rid,k", [("sj-n3-e1800-r0-n3_k7_fex1_st5", 0),     # 25.2 h sc_a
                                   ("sj-n3-e1600-r0-n3_k8_fex1_st6", 0),     # 6.3 h
                                   ("unify-0238", 0)])                       # single 66 s dib segment
def test_cell_law_is_a_lower_bound_everywhere(rid, k):
    p = _row(rid)["plan"]
    M, Q, _ = am.stage_matrices(p, k)
    lam = am.retained_lower(M, Q)
    law = am.PsiCells(M, Q, lam, n=32)
    n = 100
    rl = law.rho_lower(n)
    rng = np.random.default_rng(11)
    c = rng.random(100000)
    psi = rng.uniform(0, math.pi, 100000)
    rho = am.rho_exact(M, Q, c, psi)
    j = np.minimum((c * n).astype(int), n - 1)
    i = np.minimum((np.mod(4 * psi, 2 * math.pi) / (2 * math.pi) * 32).astype(int), 31)
    assert np.all(rho >= rl[j, i])
    assert np.all(rl >= max(0.0, lam - am.ABS_MARGIN) - 1e-15) and np.all(rl <= 1.0)
    assert rl.mean() <= rho.mean() + 1e-12
    # tight: the cell law loses little beyond the margin (step gap of the psi cells)
    assert rl.mean() >= rho.mean() - am.ABS_MARGIN - law.pert - 0.1 * (rho.max() - rho.min()) - 1e-4


def test_cell_law_on_near_singular_and_isotropic_cases():
    rng = np.random.default_rng(5)
    for cond in (1.0, 1e3):
        M, Q = _synthetic(rng, cond)
        law = am.PsiCells(M, Q, am.retained_lower(M, Q), n=8)
        rl = law.rho_lower(40)
        c = rng.random(20000)
        psi = rng.uniform(0, math.pi, 20000)
        rho = am.rho_exact(M, Q, c, psi)
        j = np.minimum((c * 40).astype(int), 39)
        i = np.minimum((np.mod(4 * psi, 2 * math.pi) / (2 * math.pi) * 8).astype(int), 7)
        assert np.all(rho >= rl[j, i])
    M = np.eye(2)
    law = am.PsiCells(M, 0.4 * M, 0.4, n=8)
    assert np.allclose(law.rho_lower(10), 0.4 - am.ABS_MARGIN, atol=1e-8)


def test_mode_records_and_model_hook(monkeypatch):
    p = _row("sj-n3-e1600-r0-n3_k8_fex1_st6")["plan"]
    monkeypatch.setenv("VERNIER_AM_MODE", "psi_cells")
    ret, rec = am.stage_retained(p, 0)
    assert rec["mode"] == "psi_cells" and rec["psi_cells"]["N_cells"] == am.N_CELLS
    assert rec["lambda_min"] - am.ABS_MARGIN - 1e-12 <= rec["psi_cells"]["rho_min"] <= rec["psi_cells"]["rho_mean"]
    assert rec["psi_cells"]["rho_max"] == pytest.approx(ret)
    assert all("_psi" not in r for r in am.plan_factors(p))

    class St:
        def __init__(self, k, L):
            self.k, self.L, self.am_psi = k, L, None

    class Mdl:
        pass

    m = Mdl()
    m.stages = [St(k, float(s["L"])) for k, s in enumerate(p["stages"])]
    am.apply_to_model(m, p)
    psi_st = [s for s in m.stages if s.am_psi is not None]
    assert [s.k for s in psi_st] == [r["k"] for r in m.am_capture]
    rel, w = am.psi_factors(psi_st[0], 50)
    assert rel.shape == (50, am.N_CELLS) and np.all((rel >= 0) & (rel <= 1)) and w.sum() == pytest.approx(1.0)
    monkeypatch.setenv("VERNIER_AM_PSI_CELLS", "6")
    with pytest.raises(ValueError):
        am.n_cells()


def test_certified_mixture_miss_bounds_the_exact_psi_average():
    """PowerCertifier.stage_miss with a psi-cell law >= the exact E_psi miss (fine psi quadrature, scipy ncx2) at
    every population node, for a one-stage model with a strongly orientation-dependent capture."""
    from vernier import cert as C, twins as T
    rng = np.random.default_rng(8)
    M, Q = _synthetic(rng, cond=30.0)
    lam = am.retained_lower(M, Q)
    law = am.PsiCells(M, Q, lam, n=16)
    n = 40
    law.scale = float(law.rho_lower(n).max())
    st = T.StageModel(k=0, K=1.0, dof=4, x=30.0, L=1000.0 * law.scale, law=T.law_atoms([1.0], [1.0]))
    st.am_psi = law
    model = T.LadderModel(stages=[st])
    D = 3.0
    pc = C.PowerCertifier(model, D * 0.9, D * 1.1, n=n)
    beta = pc.stage_miss(0, D)[0]
    g = T.g_pop(np.arange(n) / n)
    psi = (np.arange(4000) + 0.5) / 4000 * math.pi
    rel = law.factors(n)[0]
    assert rel.min() < 0.4                      # the law reaches far below the L scale (table range must follow)
    for j in range(n):
        c = j / n
        lam_true = model.snr_rate * 1000.0 * g[j] / D ** 2 * am.rho_exact(M, Q, c, psi)
        exact = float(np.mean(stats.ncx2.cdf(30.0, 4, lam_true)))
        assert beta[j] >= exact - 1e-9
        # not vacuous: within a few percent of the exact psi average at every node
        assert beta[j] <= exact + 0.03
    # float search mode agrees with the certified mixture
    assert np.max(np.abs(model.misses(D, n)[0] - beta)) < 2e-3


def test_certificate_psi_cells_between_worst_and_psi_avg(monkeypatch):
    """N1 LEAN-AZF-ZOOM (one 1.18 h h4 stage, lambda_min 0.089, trace ratio 0.980): psi_cells certifies below
    psi_avg (Jensen) and far above worst."""
    from vernier import cert as C, retained as R
    d = json.loads(STORED.read_text())[10]
    assert d["family"] == "N1" and "LEAN-AZF-ZOOM" in d["plan"]["meta"]["name"]
    out = {}
    for md in ("psi_avg", "worst", "psi_cells"):
        monkeypatch.setenv("VERNIER_AM_MODE", md)
        with R.use(R.LINEAR):
            c = C.certify(d["plan"], price_table=d["price_table"])
        out[md] = c["meta"]["D_cert_raw"]
        if md == "psi_cells":
            rec = c["meta"]["am_capture"][0]
            assert rec["mode"] == "psi_cells" and "psi_cells" in rec
            assert "psi-cell mixture" in c["power"]["miss"][0]["law"]
    assert out["worst"] < out["psi_cells"] < out["psi_avg"]
    assert out["psi_cells"] > 0.9 * out["psi_avg"]


def test_keep_mask_stage_uses_psi_cells_by_default(monkeypatch):
    """Keep-masked per-detector power stages get the psi-cell law of the KEPT terms under the default
    mode; relative_capture r satisfies rho_keep[j, i] >= r rho_all[j, i] on every (interval, cell)."""
    import json
    from pathlib import Path
    import numpy as np
    from vernier import antenna_keep as ak
    monkeypatch.delenv("VERNIER_AM_MODE", raising=False)
    f = Path(__file__).resolve().parents[2] / "python" / "vernier" / "data" / "frontier_keep.jsonl"
    plan = json.loads(f.open().readline())["plan"]
    ks = [k for k in range(len(plan["stages"])) if ak.stage_keep(plan, k) is not None]
    assert ks
    k = ks[0]
    ret, rec = am.stage_retained(plan, k)
    assert rec["mode"] == "psi_cells" and "keep_mask" in rec and rec["_psi"].scale == ret
    pc = rec["psi_cells"]
    assert 0.0 <= pc["rho_min"] <= pc["rho_mean"] <= pc["rho_max"] == ret <= 1.0
    r = ak.relative_capture(plan, k)
    c = ak._capture_bounds(plan, k, None)
    rk = am.PsiCells(c["M"], c["Q_keep"], c["lam_keep"]).rho_lower(400)
    ra = am.PsiCells(c["M"], c["Q_all"], c["lam_all"]).rho_lower(400)
    assert 0.0 < r <= 1.0 and np.all(rk >= r * ra - 1e-15)
    monkeypatch.setenv("VERNIER_AM_MODE", "psi_avg")
    ret2, rec2 = am.stage_retained(plan, k)
    assert rec2["mode"] == "psi_avg" and "psi_cells" not in rec2
