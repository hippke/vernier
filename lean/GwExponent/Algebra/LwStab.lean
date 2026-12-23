-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwDefs

/-!
# Basic facts on the noise stability (package `LwStab`)

Statements (any `f : (ι → Bool) → ℝ`):
* `lw_noiseStab_nonneg`: `0 ≤ r → 0 ≤ noiseStab f r`;
* `lw_noiseStab_one`: `noiseStab f 1 = nullVar f`;
* `lw_noiseStab_le_nullVar`: `0 ≤ r ≤ 1 → noiseStab f r ≤ nullVar f`.

Source: SIGNDET.md sect. 2, Prop LW (b) ("at r = 1 ... S_1 = 1").

Proof plan.
1. `lw_noiseStab_nonneg`: `unfold noiseStab; exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hr _) (sq_nonneg _)`.
2. `lw_noiseStab_one`: `unfold noiseStab; simp only [one_pow, one_mul]; exact (nullVar_eq_sum_walsh f).symm`
   (`nullVar_eq_sum_walsh` in `Walsh`: `nullVar f = ∑ S ∈ univ.filter (·.Nonempty), walsh f S ^ 2`).
3. `lw_noiseStab_le_nullVar`: `rw [nullVar_eq_sum_walsh]; unfold noiseStab; apply Finset.sum_le_sum; intro S _`;
   `r ^ |S| * w² ≤ w²` from `mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr0 hr1)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Walsh form of the noise stability is a sum of nonnegative terms for `r ≥ 0`. -/
theorem lw_noiseStab_nonneg (f : (ι → Bool) → ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ noiseStab f r := by
  unfold noiseStab
  exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hr _) (sq_nonneg _)

/-- At `r = 1` the noise stability is the null variance (Parseval over the nonempty Walsh sets). -/
theorem lw_noiseStab_one (f : (ι → Bool) → ℝ) : noiseStab f 1 = nullVar f := by
  unfold noiseStab
  simp only [one_pow, one_mul]
  exact (nullVar_eq_sum_walsh f).symm

theorem lw_noiseStab_le_nullVar (f : (ι → Bool) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    noiseStab f r ≤ nullVar f := by
  rw [nullVar_eq_sum_walsh]
  unfold noiseStab
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr0 hr1)

end GwExponent.Algebra
