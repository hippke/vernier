-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBTwoPoint
import GwExponent.Algebra.BBDefs

/-!
# Two-function hypercontractivity on one bit (package `BBOneBit`, part BB)

Statement. For `0 < r ≤ 1` and `F, G : Bool → ℝ` with `F, G ≥ 0`:
`∑_{a, b} bitK r a b · F a · G b ≤ bitNorm (1 + r) F · bitNorm (1 + r) G`.
This is the base case of the tensorisation in `BBTensorFin`.

Proof plan.
* Put `A = (F true + F false)/2`, `B = (F true - F false)/2`, `A' , B'` for `G`. Expand the left side with
  `Fintype.sum_bool` (twice), `bitK`, `sgn` (`sgn true = 1`, `sgn false = -1`, `simp [sgn]`): it equals
  `A A' + r B B'` (`ring`). (`bitK_true_true` etc. can be done inline by `simp [bitK, sgn]; ring`.)
* Cauchy-Schwarz in `ℝ²`: `A A' + r B B' ≤ √(A² + r B²) √(A'² + r B'²)`: by
  `Real.le_sqrt`-free route: `(A A' + r B B')² ≤ (A² + r B²)(A'² + r B'²)` because the difference is
  `r (A B' - A' B)² ≥ 0` (`nlinarith`/`ring_nf`); then `abs_le_of_sq_le_sq'`-style or
  `Real.le_sqrt (mul_nonneg ..)` + `Real.sqrt_mul` (both factors `≥ 0`).
* `√(A² + r B²) ≤ bitNorm (1+r) F` by `bb_two_point hr0 hr1` with `a = A ≥ 0`, `b = B`, `|B| ≤ A`
  (`abs_le.2 ⟨by linarith, by linarith⟩` from `F true, F false ≥ 0`), and `A + B = F true`, `A - B = F false`
  (`ring`; rewrite inside `bitNorm` with `congr`/`show`). Same for `G`.
* Combine with `mul_le_mul` (`Real.sqrt_nonneg`, `bitNorm ≥ 0` from `Real.rpow_nonneg`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- A one-bit `p`-norm of a nonnegative function is nonnegative. -/
theorem bitNorm_nonneg (p : ℝ) {F : Bool → ℝ} (hF : ∀ a, 0 ≤ F a) : 0 ≤ bitNorm p F := by
  unfold bitNorm
  apply Real.rpow_nonneg
  have h1 : 0 ≤ F true ^ p := Real.rpow_nonneg (hF true) p
  have h2 : 0 ≤ F false ^ p := Real.rpow_nonneg (hF false) p
  linarith

/-- Two-dimensional Cauchy-Schwarz in the form used for the one-bit inequality:
`A A' + r B B' ≤ √(A² + r B²) √(A'² + r B'²)` for `r ≥ 0`. -/
private theorem bb_cs_two (r A B A' B' : ℝ) (hr : 0 ≤ r) :
    A * A' + r * B * B' ≤ Real.sqrt (A ^ 2 + r * B ^ 2) * Real.sqrt (A' ^ 2 + r * B' ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [mul_nonneg hr (sq_nonneg (A * B' - A' * B))]

/-- The one-function two-point bound in the form `√(a² + r b²) ≤ ‖F‖_{1+r}` for `F = (a + b, a - b)`
with `F ≥ 0`: the input of `bb_two_point` rewritten in terms of `F`. -/
private theorem bb_one_fun {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (F : Bool → ℝ) (hF : ∀ a, 0 ≤ F a) :
    Real.sqrt (((F true + F false) / 2) ^ 2 + r * ((F true - F false) / 2) ^ 2)
      ≤ bitNorm (1 + r) F := by
  have hA : 0 ≤ (F true + F false) / 2 := by linarith [hF true, hF false]
  have hB : |(F true - F false) / 2| ≤ (F true + F false) / 2 := by
    rw [abs_le]
    constructor <;> linarith [hF true, hF false]
  have h := bb_two_point hr0 hr1 hA hB
  rw [show (F true + F false) / 2 + (F true - F false) / 2 = F true by ring,
    show (F true + F false) / 2 - (F true - F false) / 2 = F false by ring] at h
  exact h

theorem bb_one_bit {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (F G : Bool → ℝ) (hF : ∀ a, 0 ≤ F a)
    (hG : ∀ b, 0 ≤ G b) :
    ∑ a, ∑ b, bitK r a b * F a * G b ≤ bitNorm (1 + r) F * bitNorm (1 + r) G := by
  have key : ∑ a, ∑ b, bitK r a b * F a * G b
      = (F true + F false) / 2 * ((G true + G false) / 2)
        + r * ((F true - F false) / 2) * ((G true - G false) / 2) := by
    simp [bitK, sgn]
    ring
  rw [key]
  calc (F true + F false) / 2 * ((G true + G false) / 2)
        + r * ((F true - F false) / 2) * ((G true - G false) / 2)
      ≤ Real.sqrt (((F true + F false) / 2) ^ 2 + r * ((F true - F false) / 2) ^ 2)
        * Real.sqrt (((G true + G false) / 2) ^ 2 + r * ((G true - G false) / 2) ^ 2) :=
        bb_cs_two r _ _ _ _ hr0.le
    _ ≤ bitNorm (1 + r) F * bitNorm (1 + r) G :=
        mul_le_mul (bb_one_fun hr0 hr1 F hF) (bb_one_fun hr0 hr1 G hG) (Real.sqrt_nonneg _)
          (bitNorm_nonneg _ hF)

end GwExponent.Algebra
