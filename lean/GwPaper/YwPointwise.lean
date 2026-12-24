-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: pointwise split of the simulation error (package)

`(e^{cy - c²/2} - (1 + sgn(y > 0) Lc g))² ≤ 2 (1 + cy - e^{cy - c²/2})² + 2 c² (|y| - L g)²`.

Proof plan. `cy - sgn(y > 0) L c g = ± c (|y| - L g)` (cases `0 < y`: `abs_of_pos`; else `abs_of_nonpos`, `sgn false
= -1`), so the left side is `(A + B)²` with `A = e - 1 - cy`, `B² = c² (|y| - L g)²`; `(A + B)² ≤ 2A² + 2B²`
(`add_sq_le_sq_add_sq`-type: `nlinarith [sq_nonneg (A - B)]`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_pointwise (c L y gv : ℝ) :
    (Real.exp (c * y - c ^ 2 / 2) - (1 + sgn (decide (0 < y)) * (L * c) * gv)) ^ 2 ≤
      2 * (1 + c * y - Real.exp (c * y - c ^ 2 / 2)) ^ 2 + 2 * c ^ 2 * (|y| - L * gv) ^ 2 := by
  have aux : ∀ A B : ℝ, (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := fun A B => by
    nlinarith [sq_nonneg (A - B)]
  by_cases h : 0 < y
  · have hs : sgn (decide (0 < y)) = 1 := by simp [sgn, h]
    rw [hs, abs_of_pos h]
    have h1 : Real.exp (c * y - c ^ 2 / 2) - (1 + 1 * (L * c) * gv) =
        -(1 + c * y - Real.exp (c * y - c ^ 2 / 2)) + c * (y - L * gv) := by ring
    rw [h1]
    have := aux (-(1 + c * y - Real.exp (c * y - c ^ 2 / 2))) (c * (y - L * gv))
    rw [neg_sq, mul_pow] at this
    linarith
  · have hs : sgn (decide (0 < y)) = -1 := by simp [sgn, h]
    have hy : y ≤ 0 := le_of_not_gt h
    rw [hs, abs_of_nonpos hy]
    have h1 : Real.exp (c * y - c ^ 2 / 2) - (1 + -1 * (L * c) * gv) =
        -(1 + c * y - Real.exp (c * y - c ^ 2 / 2)) + (-c) * (-y - L * gv) := by ring
    rw [h1]
    have := aux (-(1 + c * y - Real.exp (c * y - c ^ 2 / 2))) ((-c) * (-y - L * gv))
    rw [neg_sq, mul_pow, neg_sq] at this
    linarith

end GwPaper.Yw
