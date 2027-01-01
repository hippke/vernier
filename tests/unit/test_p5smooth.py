# SPDX-License-Identifier: GPL-3.0-or-later
"""5-smooth provider oversampling P (opt-in).  The executor accepts P = r 2^k <= 64 with r in {1, 3, 5, 9}
(the FFT size classes), the default A3* P choice is unchanged (powers of 2), and the planner knob a3star_p="5smooth"
picks the 5-smooth P of largest stride contraction."""
import copy

import pytest

from vernier import lowlevel, plan as planmod, planner, planner_shapes as S

from test_spectra_guards import _tiny_power_plan


@pytest.mark.parametrize("P", [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 32, 36, 40, 48, 64])
def test_p5smooth_accepted(P):
    p = _tiny_power_plan(kind="fft_seg")
    p["spectra"][0]["P"] = P
    planmod.validate(p)                      # schema + semantics
    lowlevel.Plan(lowlevel.load(), planmod.canonical_bytes(p))


@pytest.mark.parametrize("P", [7, 11, 14, 15, 25, 27, 80])
def test_p5smooth_rejected(P):
    p = _tiny_power_plan(kind="fft_seg")
    p["spectra"][0]["P"] = P
    with pytest.raises(Exception):
        planmod.validate(p)                  # schema enum
    with pytest.raises(lowlevel.VernierError):
        lowlevel.Plan(lowlevel.load(), planmod.canonical_bytes(p))


def test_p5smooth_spectra_size_class():
    """A P = 3 provider runs at an FFT length in the r = 3 size class (n P with n = 2^m at the I10 rate)."""
    ll = lowlevel.load()
    for P in (3, 5, 6):
        p = _tiny_power_plan(kind="fft_seg")
        p["spectra"][0]["P"] = P
        cp = lowlevel.Plan(ll, planmod.canonical_bytes(p))
        assert cp is not None


# (T, L, N, metric, mu, P_min, P_max) cases where the power-of-2 choice is contracted (kappa < 0.9)
_CASES = [
    (814370.8874, 30946093.72, 38, "semi", 0.119046473364393, 4, 8),     # injection-campaign design fr_pt_ab_hp75, stage 0
    (136752.3139, 9572661.974, 70, "semi", 0.21608538812666914, 8, 8),   # fr_pt_hp35
    (759907.0511, 31156189.09, 41, "semi", 0.20943026289405473, 8, 8),   # fr_pt_ab_hp70
]


@pytest.mark.parametrize("case", _CASES)
def test_default_choice_unchanged(case):
    """Default set: identical to the explicit pow2 context (bit-identical plans when the knob is off)."""
    T, L, N, metric, mu, pmin, pmax = case
    a = S._a3star_contraction(T, L, N, metric, mu, P_min=pmin, P_max=pmax)
    with S.a3star_p_set("pow2"):
        b = S._a3star_contraction(T, L, N, metric, mu, P_min=pmin, P_max=pmax)
    assert a == b
    assert a[0] in S.A3STAR_P_SETS["pow2"]


@pytest.mark.parametrize("case", _CASES)
def test_5smooth_choice_contracts_less(case):
    T, L, N, metric, mu, pmin, pmax = case
    P2, q2, k2 = S._a3star_contraction(T, L, N, metric, mu, P_min=pmin, P_max=pmax)
    with S.a3star_p_set("5smooth"):
        P5, q5, k5 = S._a3star_contraction(T, L, N, metric, mu, P_min=pmin, P_max=pmax)
    assert P5 in S.A3STAR_P_SETS["5smooth"]
    assert P2 // 2 < P5 <= P2                                   # never above the power-of-2 choice
    assert k5 >= k2 - 1e-12 and 0.0 < k5 <= 1.0
    step = S._a3star_f_step_hz(T, L, N, metric, mu)
    assert q5 * (1.0 / (P5 * T)) <= step * (1.0 + 1e-12)     # integer stride never exceeds the lattice step
    assert S._A3STAR_P_SET == "pow2"                            # context restored


@pytest.mark.parametrize("case,expect", [(_CASES[0], (3, 1)), (_CASES[1], (5, 2)), (_CASES[2], (5, 2))])
def test_5smooth_expected_picks(case, expect):
    """Injection-campaign designs, stage 0: hp75 P4 -> 3 (kappa 0.73 -> 0.98), hp35 / hp70 P8 -> 5 (0.82 / 0.83 -> 0.87 / 0.89)."""
    T, L, N, metric, mu, pmin, pmax = case
    with S.a3star_p_set("5smooth"):
        P5, q5, k5 = S._a3star_contraction(T, L, N, metric, mu, P_min=pmin, P_max=pmax)
    assert (P5, q5) == expect


def test_planner_knob_context_and_signature():
    import inspect
    assert inspect.signature(planner.plan).parameters["allow_approximate"].default is None
    with pytest.raises(ValueError):
        with S.a3star_p_set("primes"):
            pass
    assert S._A3STAR_P_SET == "pow2"
