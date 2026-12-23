-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs

/-!
# Part Yf, package `YfCS`: `ℓ¹ ≤ √(#entries) · ℓ²` for complex k-tensors

Source: EXTENSION.md sect. D ("by Cauchy-Schwarz ... `n^{k/2}`"). The note's product-structured Cauchy-Schwarz
`|∑_J A_J ∏ᵢ gᵢ(Jᵢ)| ≤ ‖A‖_F ∏ᵢ ‖gᵢ‖₂` is not needed: all factors have modulus `≤ 1 + δ`, so the plain bound
`∑_J |A_J| |c_J| ≤ max|c| · n^{k/2} ‖A‖_F` gives the same estimate.

Statements.
* `yeFrob_nonneg`: `0 ≤ yeFrob A`.
* `yf_sum_norm_le`: `∑_J ‖A_J‖ ≤ (√n)^k · √(yeFrob A)`.

Plan.
* `yeFrob_nonneg`: `Finset.sum_nonneg` + `sq_nonneg`/`positivity`.
* `yf_sum_norm_le`: `Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun J => ‖A J‖)` gives
  `(∑ ‖A J‖)² ≤ (∑ 1) * (∑ ‖A J‖²) = n^k * yeFrob A` (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fun`,
  `Fintype.card_fin`, `nsmul_eq_mul`, `one_pow`, `one_mul`). The right side of the claim squared is the same:
  `((√n)^k √F)² = ((√n)²)^k (√F)² = n^k F` (`mul_pow`, `← pow_mul`, `pow_right_comm`, `Real.sq_sqrt`, `Nat.cast_pow`).
  Conclude with `pow_le_pow_iff_left₀ (Finset.sum_nonneg ..) (by positivity) two_ne_zero` (or `abs_le_abs` +
  `sq_le_sq'`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The Frobenius-type sum `yeFrob A = ∑ J, ‖A J‖²` is nonnegative. -/
theorem yeFrob_nonneg {k n : ℕ} (A : (Fin k → Fin n) → ℂ) : 0 ≤ yeFrob A := by
  unfold yeFrob
  exact Finset.sum_nonneg fun J _ => sq_nonneg _

/-- Cauchy-Schwarz on the `n^k` index tuples: `(∑ J, ‖A J‖)² ≤ n^k · yeFrob A`. -/
private lemma yf_sum_norm_sq_le {k n : ℕ} (A : (Fin k → Fin n) → ℂ) :
    (∑ J, ‖A J‖) ^ 2 ≤ (n : ℝ) ^ k * yeFrob A := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin n))
    (fun _ => (1 : ℝ)) (fun J => ‖A J‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  unfold yeFrob
  push_cast at h
  exact h

/-- `ℓ¹ ≤ √(#entries) · ℓ²` for a complex `k`-tensor: `∑ J, ‖A J‖ ≤ (√n)^k · √(yeFrob A)`. -/
theorem yf_sum_norm_le {k n : ℕ} (A : (Fin k → Fin n) → ℂ) :
    ∑ J, ‖A J‖ ≤ Real.sqrt n ^ k * Real.sqrt (yeFrob A) := by
  have hF : 0 ≤ yeFrob A := yeFrob_nonneg A
  have hS : 0 ≤ ∑ J, ‖A J‖ := Finset.sum_nonneg fun J _ => norm_nonneg _
  have hR : 0 ≤ Real.sqrt n ^ k * Real.sqrt (yeFrob A) := by positivity
  have hsq : (Real.sqrt n ^ k * Real.sqrt (yeFrob A)) ^ 2 = (n : ℝ) ^ k * yeFrob A := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hF]
  have h := yf_sum_norm_sq_le A
  rw [← hsq] at h
  exact (pow_le_pow_iff_left₀ hS hR two_ne_zero).1 h

end GwExponent.Algebra
