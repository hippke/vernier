-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Cjd: summing termwise Cauchy-Schwarz bounds (CONJD Thm C, last step "Cauchy-Schwarz over k")

Statement (`cjd_sum_cs`): if `S k ^ 2 ≤ A k * B k` with `A k, B k ≥ 0` for all `k ∈ s`, then
`(∑_s S)^2 ≤ (∑_s A) (∑_s B)`.

Proof plan (about 30 lines).
* `|S k| ≤ √(A k) √(B k)` (`Real.sqrt_le_sqrt`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul`).
* `|∑ S| ≤ ∑ √A √B` (`abs_sum_le_sum_abs`, `sum_le_sum`); square (`sq_le_sq'` or `pow_le_pow_left` with `abs_nonneg`,
  `sq_abs`); `Finset.sum_mul_sq_le_sq_mul_sq s √A √B` and `Real.sq_sqrt`.
-/

open Finset

namespace GwExponent.Algebra

theorem cjd_sum_cs {K : Type*} (s : Finset K) (S A B : K → ℝ)
    (hA : ∀ k ∈ s, 0 ≤ A k) (hB : ∀ k ∈ s, 0 ≤ B k) (h : ∀ k ∈ s, S k ^ 2 ≤ A k * B k) :
    (∑ k ∈ s, S k) ^ 2 ≤ (∑ k ∈ s, A k) * (∑ k ∈ s, B k) := by
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s hA hB h

end GwExponent.Algebra
