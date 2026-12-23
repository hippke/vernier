-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs

/-!
# Multinomial weights (package `TreeMultinom`, TREE Lemma 4.3: "the multinomials telescope")

`w1 k f = C(k, f)` and `w2 k f k1 = C(k, f) C(k - f, k1)` are the class sizes `ω`; the point of Lemma 4.3 is
`ω / √(k!) = √ω / √(f! ∏ |K|!)`.

Proof plan. `Nat.choose_mul_factorial_mul_factorial` (twice for `w2`), cast to `ℝ` (`push_cast`), then
`Real.sqrt_mul`, `Real.sqrt_mul_self`, `field_simp` with positivity of factorials (`Nat.factorial_pos`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Casts of factorial products are nonzero (for division by `f! (k - f)!` and similar). -/
private lemma fact_cast_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

theorem w1_mul {k f : ℕ} (hf : f ≤ k) :
    (w1 k f : ℝ) * ((f.factorial : ℝ) * ((k - f).factorial : ℝ)) = (k.factorial : ℝ) := by
  have h : Nat.choose k f * f.factorial * (k - f).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hf
  have h' : ((Nat.choose k f * f.factorial * (k - f).factorial : ℕ) : ℝ) = (k.factorial : ℝ) := by
    rw [h]
  push_cast at h'
  unfold w1
  linear_combination h'

theorem w2_mul {k f k1 : ℕ} (hf : f + k1 ≤ k) :
    (w2 k f k1 : ℝ) * ((f.factorial : ℝ) * ((k1.factorial : ℝ) * ((k - f - k1).factorial : ℝ))) =
      (k.factorial : ℝ) := by
  have h1 : Nat.choose k f * f.factorial * (k - f).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : Nat.choose (k - f) k1 * k1.factorial * (k - f - k1).factorial = (k - f).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h1' : ((Nat.choose k f * f.factorial * (k - f).factorial : ℕ) : ℝ) = (k.factorial : ℝ) := by
    rw [h1]
  have h2' : ((Nat.choose (k - f) k1 * k1.factorial * (k - f - k1).factorial : ℕ) : ℝ) =
      ((k - f).factorial : ℝ) := by
    rw [h2]
  push_cast at h1' h2'
  unfold w2
  push_cast
  linear_combination ((Nat.choose k f : ℝ) * (f.factorial : ℝ)) * h2' + h1'

theorem sqrt_w1_eq {k f : ℕ} (hf : f ≤ k) :
    Real.sqrt (w1 k f : ℝ) = Real.sqrt (k.factorial : ℝ) /
      (Real.sqrt (f.factorial : ℝ) * Real.sqrt ((k - f).factorial : ℝ)) := by
  have hw : (w1 k f : ℝ) = (k.factorial : ℝ) /
      ((f.factorial : ℝ) * ((k - f).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero (fact_cast_ne f) (fact_cast_ne (k - f)))]
    exact w1_mul hf
  rw [hw, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]

theorem sqrt_w2_eq {k f k1 : ℕ} (hf : f + k1 ≤ k) :
    Real.sqrt (w2 k f k1 : ℝ) = Real.sqrt (k.factorial : ℝ) /
      (Real.sqrt (f.factorial : ℝ) * (Real.sqrt (k1.factorial : ℝ) *
        Real.sqrt ((k - f - k1).factorial : ℝ))) := by
  have hw : (w2 k f k1 : ℝ) = (k.factorial : ℝ) /
      ((f.factorial : ℝ) * ((k1.factorial : ℝ) * ((k - f - k1).factorial : ℝ))) := by
    rw [eq_div_iff (mul_ne_zero (fact_cast_ne f)
      (mul_ne_zero (fact_cast_ne k1) (fact_cast_ne (k - f - k1))))]
    exact w2_mul hf
  rw [hw, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)]

end GwExponent.Algebra
