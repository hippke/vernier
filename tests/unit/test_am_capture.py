# SPDX-License-Identifier: GPL-3.0-or-later
"""Antenna-pattern capture factor of per-detector power stages (vernier.am_capture)."""
import json
import math
from pathlib import Path

import numpy as np
import pytest

from vernier import am_capture as am


@pytest.fixture(scope="module", autouse=True)
def _offbin_audit_mode():
    """Off-bin shift law: per-detector fixture plans certify through the twins path only in the audit mode (product law); the
    default fails closed there (tests/unit/test_offbin.py). This module tests other certificate machinery.
    Module scope: the module-scoped certificate fixtures run in audit mode too."""
    mp = pytest.MonkeyPatch()
    mp.setenv("VERNIER_OFFBIN", "off")
    yield
    mp.undo()


ATLAS = Path(__file__).resolve().parents[2] / "python" / "vernier" / "data" / "frontier.jsonl"


def _row(rid):
    for line in ATLAS.open():
        r = json.loads(line)
        if r["id"] == rid:
            return r
    raise KeyError(rid)


def _jks_amplitudes(cosi, psi, phi0):
    """(v_c, v_s): the JKS amplitude pairs multiplying (a, b) in the cos and sin quadratures."""
    Ap, Ax = 0.5 * (1.0 + cosi * cosi), cosi
    c2, s2, cp, sp = math.cos(2 * psi), math.sin(2 * psi), math.cos(phi0), math.sin(phi0)
    A1 = Ap * cp * c2 - Ax * sp * s2
    A2 = Ap * cp * s2 + Ax * sp * c2
    A3 = -Ap * sp * c2 - Ax * cp * s2
    A4 = -Ap * sp * s2 + Ax * cp * c2
    return np.array([A1, A2]), np.array([A3, A4])


def test_long_segments_lose_almost_everything(monkeypatch):
    # b_incl 1e18 pick: 25.2 h sc_a segments resolve the sidereal sidebands
    p = _row("sj-n3-e1800-r0-n3_k7_fex1_st5")["plan"]
    recs = am.plan_factors(p)          # default psi_cells: 'retained' is the L scale max rho_ij
    assert [r["k"] for r in recs] == [0, 1]
    for r in recs:
        assert r["kind"] == "sc_a" and r["T_seg"] > 9e4 and r["mode"] == "psi_cells"
        assert 0.0 < r["psi_cells"]["rho_mean"] < 0.03 and r["retained"] < 0.05
        assert r["psi_cells"]["rho_min"] <= r["psi_cells"]["rho_mean"] <= r["retained"]
    monkeypatch.setenv("VERNIER_AM_MODE", "psi_avg")     # psi-averaged factor (audit mode)
    am._CACHE.clear()
    recs = am.plan_factors(p)
    for r in recs:
        assert r["mode"] == "psi_avg" and 0.0 < r["retained"] < 0.03
        assert r["lambda_min"] <= r["trace_ratio"] + 1e-12


def test_short_segments_keep_almost_everything():
    p = _row("sj-n2-e1000-r0-n2_k5_ss1_sub2_z1")["plan"]          # 886 s fft_seg segments
    recs = am.plan_factors(p)
    assert recs and all(0.99 < r["retained"] <= 1.0 for r in recs)


def test_trace_ratio_is_the_orientation_average_and_lambda_min_a_bound():
    p = _row("sj-n3-e1600-r0-n3_k8_fex1_st6")["plan"]          # 6.3 h segments
    M, Q, used = am.stage_matrices(p, 0)
    assert used > 100
    rng = np.random.default_rng(7)
    num = den = 0.0
    lam_min = am.retained_lower(M, Q)
    worst = 1.0
    for _ in range(4000):
        vc, vs = _jks_amplitudes(rng.uniform(-1, 1), rng.uniform(0, math.pi), rng.uniform(0, 2 * math.pi))
        lp = vc @ Q @ vc + vs @ Q @ vs
        lf = vc @ M @ vc + vs @ M @ vs
        num += lp
        den += lf
        worst = min(worst, lp / lf)
    tr = am.trace_ratio_lower(M, Q)
    assert abs(num / den - tr) < 0.02 * tr
    assert worst >= lam_min - 1e-9
    assert 0.4 < tr < 0.55


def test_apply_to_model_scales_only_per_detector_power_stages():
    p = _row("sj-n3-e1800-r0-n3_k7_fex1_st5")["plan"]

    class St:
        def __init__(self, k, L):
            self.k, self.L = k, L

    class Mdl:
        pass

    m = Mdl()
    m.stages = [St(k, float(s["L"])) for k, s in enumerate(p["stages"])]
    L0 = [s.L for s in m.stages]
    am.apply_to_model(m, p)
    f = {r["k"]: r["retained"] for r in m.am_capture}
    for st, l0 in zip(m.stages, L0):
        assert st.L == pytest.approx(l0 * f.get(st.k, 1.0), rel=0, abs=0)
    assert set(f) == {0, 1}


def test_mode_env(monkeypatch):
    p = _row("sj-n3-e1600-r0-n3_k8_fex1_st6")["plan"]
    monkeypatch.delenv("VERNIER_AM_MODE", raising=False)
    c, rc = am.stage_retained(p, 0)
    assert rc["mode"] == "psi_cells" == am.DEFAULT_MODE         # psi_cells is the default
    monkeypatch.setenv("VERNIER_AM_MODE", "psi_avg")
    a, ra = am.stage_retained(p, 0)
    monkeypatch.setenv("VERNIER_AM_MODE", "worst")
    b, rb = am.stage_retained(p, 0)
    assert ra["mode"] == "psi_avg" and rb["mode"] == "worst"
    assert b <= a
    assert b <= rc["psi_cells"]["rho_min"] + am.ABS_MARGIN + 1e-12 and rc["psi_cells"]["rho_mean"] <= a + 1e-3
    monkeypatch.setenv("VERNIER_AM_MODE", "nonsense")
    with pytest.raises(ValueError):
        am.stage_retained(p, 0)


def test_certificate_applies_the_factor_to_a_stored_power_design(monkeypatch):
    """R10 H 1e20 (fft_seg stages of 1-4 days): the corrected certificate records the factor and its depth lies far
    below the legacy (factor off) value of the stored round certificate."""
    from vernier import cert as C, retained as R
    # pins the psi-averaged law (the psi_cells certificate of this day-long design takes minutes;
    # tests/unit/test_am_psi.py covers psi_cells end to end)
    monkeypatch.setenv("VERNIER_AM_MODE", "psi_avg")
    data = Path(__file__).resolve().parent / "test_cert_data" / "stored_designs.json"
    d = next(x for x in json.loads(data.read_text()) if x["family"] == "R10H" and "1e+20" in x["plan"]["meta"]["name"])
    with R.use(R.LINEAR):
        c = C.certify(d["plan"], price_table=d["price_table"])
    recs = c["meta"]["am_capture"]
    assert recs and all(0.0 < r["retained"] < 0.05 for r in recs)
    assert c["power"]["D_P"] < 0.5 * d["expected"]["D_cert"]
