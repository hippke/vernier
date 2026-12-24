-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpBesselCos: moments of the cosine over a full period

`∫₀^{2π} cos^{2k} = 2π C(2k,k)/4^k`, `∫₀^{2π} cos^{2k+1} = 0`.

## Proof plan
Mathlib's reduction formula `integral_cos_pow` (`Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`):
`∫ x in a..b, cos x ^ (n + 2) = (cos b ^ (n + 1) * sin b - cos a ^ (n + 1) * sin a) / (n + 2) + (n + 1) / (n + 2) * ∫ cos x ^ n`;
on `0..2π` the boundary term vanishes (`Real.sin_zero`, `Real.sin_two_pi`). Induction on `k`: base cases `∫ 1 = 2π`
(`integral_one`/`intervalIntegral.integral_const`), `∫ cos = sin 2π - sin 0 = 0` (`integral_cos`); step for the even case
`C(2k+2,k+1)/4^{k+1} = (2k+1)/(2k+2) · C(2k,k)/4^k` (`Nat.succ_mul_choose_eq`, `Nat.choose_succ_succ`, cast and `field_simp`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

/-- Reduction over a full period: `I(n+2) = (n+1)/(n+2) · I(n)` (boundary term vanishes at `0` and `2π`). -/
theorem op_cos_red (n : ℕ) :
    ∫ α in (0 : ℝ)..(2 * π), Real.cos α ^ (n + 2) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ α in (0 : ℝ)..(2 * π), Real.cos α ^ n := by
  rw [integral_cos_pow]
  simp [Real.sin_two_pi, Real.sin_zero]

theorem op_integral_cos_pow_even (k : ℕ) :
    ∫ α in (0 : ℝ)..(2 * π), Real.cos α ^ (2 * k) = 2 * π * ((2 * k).choose k : ℝ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hN
    have hN' : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      rw [show 2 * k + 2 = 2 * (k + 1) from by ring]; exact hN
    have hY : ((k : ℝ) + 1) * (((2 * k + 2).choose (k + 1) : ℕ) : ℝ)
        = 2 * (2 * (k : ℝ) + 1) * (((2 * k).choose k : ℕ) : ℝ) := by
      exact_mod_cast hN'
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2, op_cos_red, ih]
    push_cast
    field_simp
    linear_combination (-2 * 4 ^ k) * hY

theorem op_integral_cos_pow_odd (k : ℕ) :
    ∫ α in (0 : ℝ)..(2 * π), Real.cos α ^ (2 * k + 1) = 0 := by
  induction k with
  | zero => simp [integral_cos, Real.sin_two_pi]
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h2, op_cos_red, ih, mul_zero]

end GwPaper.Op
