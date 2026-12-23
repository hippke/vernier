-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuPhaseSum`: a sum of nearly aligned phasors is large

Source: THEOREM.md sect. 8 ("the nearest template's phase error ... is bounded by a small constant at every
original sample, hence retains a constant fraction of the squared signal-to-noise ratio").

Statement.
* `yu_phase_sum`: if `|2π xⱼ| ≤ 1` for all `j` then `|∑ⱼ e^{2πi xⱼ}| ≥ n/2`.

Proof plan.
* `‖S‖ ≥ Re S` (`Complex.re_le_norm`); `Re S = ∑ⱼ cos(2π xⱼ)` (`Complex.re_sum`; rewrite
  `2 * π * I * x = ((2πx : ℝ) : ℂ) * I` by `push_cast; ring`, then `Complex.exp_ofReal_mul_I_re`).
* `cos y ≥ 1 - y²/2 ≥ 1/2` for `|y| ≤ 1` (`Real.one_sub_sq_div_two_le_cos`, `sq_abs`, `abs_le`, `nlinarith`).
* `Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yu_phase_sum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, |2 * Real.pi * x j| ≤ 1) :
    (n : ℝ) / 2 ≤ ‖∑ j, Complex.exp (2 * Real.pi * Complex.I * (x j : ℂ))‖ := by
  -- The real part of a phasor is the cosine of its phase.
  have hre : (∑ j, Complex.exp (2 * Real.pi * Complex.I * (x j : ℂ))).re
      = ∑ j, Real.cos (2 * Real.pi * x j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (x j : ℂ)
        = (((2 * Real.pi * x j : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  -- For `|y| ≤ 1`, `cos y ≥ 1/2`.
  have hcos : ∀ j, (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * x j) := by
    intro j
    have h1 := hx j
    have hsq : (2 * Real.pi * x j) ^ 2 ≤ 1 := by
      have : |2 * Real.pi * x j| ^ 2 ≤ 1 := by
        have h0 : 0 ≤ |2 * Real.pi * x j| := abs_nonneg _
        nlinarith
      rwa [sq_abs] at this
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x j)
    linarith
  have hsum : ∑ _j : Fin n, (1 / 2 : ℝ) ≤ ∑ j, Real.cos (2 * Real.pi * x j) :=
    Finset.sum_le_sum fun j _ => hcos j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnorm := Complex.re_le_norm (∑ j, Complex.exp (2 * Real.pi * Complex.I * (x j : ℂ)))
  rw [hre] at hnorm
  linarith

end GwExponent.Algebra
