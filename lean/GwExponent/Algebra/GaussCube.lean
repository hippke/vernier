-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Separation of cubes away from the origin (package `GaussCube`, GE L1 sub-lemma)

Source: GE.md Thm 2.1 Step 4. For `|x|, |y| ≥ w ≥ 0`: `x² + xy + y² ≥ w²`, hence `w² |x - y| ≤ |x³ - y³|`.

Proof plan.
* `cube_quad_ge`: `x² + xy + y² ≥ (x² + y²)/2` (from `(x + y)² ≥ 0`) and `x² ≥ w²`, `y² ≥ w²`
  (`sq_abs`, `pow_le_pow_left₀ hw hx 2`); `nlinarith`.
* `cube_sep`: `x³ - y³ = (x - y)(x² + xy + y²)`, `abs_mul`, `abs_of_nonneg` (the quadratic is `≥ w² ≥ 0`),
  `mul_le_mul_of_nonneg_left`.
-/

namespace GwExponent.Algebra

/-- Squares dominate `w²` when `|x| ≥ w ≥ 0`. -/
private lemma sq_ge_of_abs_ge {w x : ℝ} (hw : 0 ≤ w) (hx : w ≤ |x|) : w ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ hw hx 2

theorem cube_quad_ge {w x y : ℝ} (hw : 0 ≤ w) (hx : w ≤ |x|) (hy : w ≤ |y|) :
    w ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by
  have hx2 : w ^ 2 ≤ x ^ 2 := sq_ge_of_abs_ge hw hx
  have hy2 : w ^ 2 ≤ y ^ 2 := sq_ge_of_abs_ge hw hy
  nlinarith [sq_nonneg (x + y)]

/-- Separation of cubes: `w² |x - y| ≤ |x³ - y³|` for `|x|, |y| ≥ w ≥ 0`. -/
theorem cube_sep {w x y : ℝ} (hw : 0 ≤ w) (hx : w ≤ |x|) (hy : w ≤ |y|) :
    w ^ 2 * |x - y| ≤ |x ^ 3 - y ^ 3| := by
  have hQ : w ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := cube_quad_ge hw hx hy
  have hQnn : 0 ≤ x ^ 2 + x * y + y ^ 2 := le_trans (sq_nonneg w) hQ
  have hfac : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hQnn]
  have h := mul_le_mul_of_nonneg_left hQ (abs_nonneg (x - y))
  rw [mul_comm (w ^ 2)]
  exact h

end GwExponent.Algebra
