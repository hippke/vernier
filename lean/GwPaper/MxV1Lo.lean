-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxV1Lo — numeric leaf (target 3)

**Statement.** `Real.exp ((5765 : ℝ) / 2000) < 3 * ((9765 : ℝ) / 4000) ^ 2`
Equivalent to `I(9.765) < log 3`, i.e. `v_1 > 9.765`.

Checked with mpmath at 50 digits: lhs 17.85886, rhs 17.87910, relative margin 1.1e-3.

**Proof plan.** Reduce to bounds on `exp` at a rational point: write the exponent as an integer plus a small
rational remainder, e.g. `exp x = exp 1 ^ k * exp r` (`Real.exp_nat_mul`, `Real.exp_add`), bound `exp 1` by
`Real.exp_one_gt_d9` / `Real.exp_one_lt_d9` and `exp r` (`|r| ≤ 1`) by `Real.exp_bound` with `n = 8`
(or `Real.add_one_le_exp`-type lower bounds / Taylor partial sums), then `norm_num`. A relative accuracy of
1e-4 suffices. The shared toolkit `GwPaper.Nv*` (interval bounds for exp) may be used once it exists.


-/

namespace GwPaper.Mx

theorem mx_v1_lo_leaf : Real.exp ((5765 : ℝ) / 2000) < 3 * ((9765 : ℝ) / 4000) ^ 2 := by
  have hx : (5765 : ℝ) / 2000 = 3 - 47 / 400 := by norm_num
  rw [hx, Real.exp_sub]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hq : 1 + (47 / 400 : ℝ) + (47 / 400 : ℝ) ^ 2 / 2 ≤ Real.exp (47 / 400) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have hpos : 0 < Real.exp (47 / 400) := Real.exp_pos _
  rw [h3, div_lt_iff₀ hpos]
  have he3 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
  have key : (2.7182818286 : ℝ) ^ 3 < 3 * ((9765 : ℝ) / 4000) ^ 2 * (1 + (47 / 400 : ℝ) + (47 / 400 : ℝ) ^ 2 / 2) := by
    norm_num
  have hmul : 3 * ((9765 : ℝ) / 4000) ^ 2 * (1 + (47 / 400 : ℝ) + (47 / 400 : ℝ) ^ 2 / 2)
      ≤ 3 * ((9765 : ℝ) / 4000) ^ 2 * Real.exp (47 / 400) :=
    mul_le_mul_of_nonneg_left hq (by norm_num)
  linarith

end GwPaper.Mx
