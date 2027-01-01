# SPDX-License-Identifier: GPL-3.0-or-later
"""The cos^2(sqrt m) retained-power law (vernier.retained, Lean PruneTree.phase_loss_cos_sqrt).

- cos2/1 atoms are rigorous lower bounds of cos^2(sqrt m) and never below linear/1 (1 - m);
- the linear/1 law is bit-identical to the formulas used before the cos^2 law (twins.law_lattice, plan_law.ladder_pdet);
- certificates carry `model.retained_power_law` only for cos2/1 (linear/1 certificates stay byte-identical);
- under cos2/1 the certified depth of a stored N4 design is >= its linear/1 depth and the certificate validates;
- gap amplification under cos2/1 amplifies the mismatch (cos^2(sqrt(amp m))), never the loss 1 - r.
"""
import math

import numpy as np
import pytest

from vernier import cert as C
from vernier import gap_law as GL
from vernier import plan_law as PL
from vernier import retained as R
from vernier import twins as T


def _exact(mu, t, sigma, amp=1.0):
    m = amp * (np.sqrt(mu * t) + sigma) ** 2
    return np.where(m < (math.pi / 2) ** 2, np.cos(np.sqrt(np.minimum(m, (math.pi / 2) ** 2))) ** 2, 0.0)


@pytest.mark.parametrize("mu,sigma,amp", [(0.3, 0.161, 1.0), (0.05, 0.0, 1.0), (0.25, 0.12, 1.7), (2.0, 0.5, 1.0)])
def test_cos2_is_rigorous_and_tighter(mu, sigma, amp):
    t, _ = T.offset_law("a3star", 400)
    lin = R.retained(mu, t, sigma, amp=amp, law=R.LINEAR)
    c2 = R.retained(mu, t, sigma, amp=amp, law=R.COS2)
    ex = _exact(mu, t, sigma, amp)
    assert np.all(c2 >= lin)                           # cos^2(sqrt m) >= 1 - m
    assert np.all(c2 <= ex + 1e-15)                    # rounded down
    assert np.all(ex - c2 <= 1e-14)                    # and tight
    assert np.all(c2 >= 0.0)


def test_linear_is_bit_identical_to_pre_cos2_formulas():
    t, w = T.offset_law("a3star", 400)
    mu, sig = 0.2481, 0.1612
    old = np.clip(1.0 - (np.sqrt(mu * t) + sig) ** 2, 0.0, None)
    with R.use(R.LINEAR):
        law = T.law_lattice(mu, sig)
    assert law.r.tobytes() == old.tobytes()
    assert law.describe == f"lattice a3star mu={mu} sigma={sig} n=400"
    old_amp = np.clip(1.0 - 1.3 * (np.sqrt(mu * t) + sig) ** 2, 0.0, None)
    assert R.retained(mu, t, sig, amp=1.3, law=R.LINEAR).tobytes() == old_amp.tobytes()


def test_law_selection(monkeypatch):
    monkeypatch.delenv("VERNIER_RETAINED_LAW", raising=False)
    assert R.current() == R.DEFAULT == R.COS2
    monkeypatch.setenv("VERNIER_RETAINED_LAW", R.LINEAR)
    assert R.current() == R.LINEAR
    with R.use(R.COS2):
        assert R.current() == R.COS2
    assert R.current() == R.LINEAR
    with pytest.raises(ValueError):
        R.check("cos3")
    assert R.of_cert({"model": {}}) == R.LINEAR
    assert R.of_cert({"model": {"retained_power_law": "cos2/1"}}) == R.COS2


def test_gap_amplification_amplifies_mismatch():
    t, _ = T.offset_law("a3star", 400)
    with R.use(R.COS2):
        law = T.law_lattice(0.2, 0.1)
    amp = GL.amplify_law(law, 1.5)
    assert np.array_equal(amp.r, R.retained(0.2, t, 0.1, amp=1.5, law=R.COS2))
    assert np.all(amp.r >= np.clip(1.0 - 1.5 * (np.sqrt(0.2 * t) + 0.1) ** 2, 0.0, None))
    with R.use(R.LINEAR):
        law_l = T.law_lattice(0.2, 0.1)
    amp_l = GL.amplify_law(law_l, 1.5)
    assert np.array_equal(amp_l.r, np.clip(1.0 - 1.5 * (1.0 - law_l.r), 0.0, None))


def test_plan_law_cos2_not_below_linear():
    st = [{"dof": 4 * 96, "L": 2.0e7, "x": 520.0, "mu": 0.29, "sigma": 0.16},
          {"dof": 4, "L": 2.5e7, "x": 110.0, "mu": 0.05, "sigma": 0.12}]
    with R.use(R.LINEAR):
        D_l, _ = PL.certify_ladder(st)
    with R.use(R.COS2):
        D_c, _ = PL.certify_ladder(st)
    assert D_c >= D_l


def test_lattice_laws_follow_the_law(stored_designs):
    d = [x for x in stored_designs if x["family"] == "N4"][0]
    with R.use(R.LINEAR):
        m_l = T.ladder_model(d["plan"])
    with R.use(R.COS2):
        m_c = T.ladder_model(d["plan"])
    n = 0
    for a, b in zip(m_l.stages, m_c.stages):
        if b.law.lattice_params:
            n += 1
            assert b.law.lattice_params["law"] == R.COS2 and a.law.lattice_params["law"] == R.LINEAR
            assert np.all(b.law.r >= a.law.r) and np.any(b.law.r > a.law.r)
    assert n >= 1


@pytest.mark.slow
def test_cert_tag_and_depth(stored_designs):
    d = [x for x in stored_designs if x["family"] == "N4"
         and x["plan"]["meta"]["model"].get("final", {}).get("rule", "union") == "union"][0]
    plan = dict(d["plan"])
    # 2-stage slice keeps the test fast: the law only changes the miss term
    with R.use(R.LINEAR):
        m_l = T.ladder_model(plan)
        D_l = C.certify_depth(m_l, 0.9, 100)[0]
    with R.use(R.COS2):
        m_c = T.ladder_model(plan)
        D_c = C.certify_depth(m_c, 0.9, 100)[0]
    assert D_c >= D_l
    lat = [st for st in m_c.stages if st.law.lattice_params]
    assert lat and all(st.law.lattice_params["law"] == R.COS2 for st in lat)


def test_cert_document_tag(n4_cert_shared):
    _, c = n4_cert_shared                       # linear/1 (conftest): no tag, byte-compatible with old certificates
    assert "retained_power_law" not in c["model"]
    tagged = dict(c, model=dict(c["model"], retained_power_law=R.COS2))
    C.validate(tagged)
    with pytest.raises(Exception):
        C.validate(dict(c, model=dict(c["model"], retained_power_law="cos3/1")))
