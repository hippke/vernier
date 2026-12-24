-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxV2Lo — numeric leaf (target 3)

**Statement.** `Real.exp ((7405 : ℝ) / 2000) < 5 * ((11405 : ℝ) / 4000) ^ 2`
Equivalent to `I(11.405) < log 5`, i.e. `v_2 > 11.405`.

Checked with mpmath at 50 digits: lhs 40.54855, rhs 40.64813, relative margin 2.4e-3.

**Proof plan.** Reduce to bounds on `exp` at a rational point: write the exponent as an integer plus a small
rational remainder, e.g. `exp x = exp 1 ^ k * exp r` (`Real.exp_nat_mul`, `Real.exp_add`), bound `exp 1` by
`Real.exp_one_gt_d9` / `Real.exp_one_lt_d9` and `exp r` (`|r| ≤ 1`) by `Real.exp_bound` with `n = 8`
(or `Real.add_one_le_exp`-type lower bounds / Taylor partial sums), then `norm_num`. A relative accuracy of
1e-4 suffices. The shared toolkit `GwPaper.Nv*` (interval bounds for exp) may be used once it exists.


-/

namespace GwPaper.Mx

theorem mx_v2_lo_leaf : Real.exp ((7405 : ℝ) / 2000) < 5 * ((11405 : ℝ) / 4000) ^ 2 := by
  have hx0 : (0:ℝ) ≤ 1405/2000 := by norm_num
  have hx1 : (1405/2000:ℝ) ≤ 1 := by norm_num
  have hb := Real.exp_bound' hx0 hx1 (n := 8) (by norm_num)
  have hE : Real.exp (1405/2000) ≤ (2.0188 : ℝ) := by
    refine le_trans hb ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsplit : Real.exp ((7405:ℝ)/2000) = Real.exp 1 ^ 3 * Real.exp (1405/2000) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : Real.exp 1 ^ 3 ≤ (2.7182818286:ℝ)^3 :=
    pow_le_pow_left₀ hpos.le Real.exp_one_lt_d9.le 3
  have hE0 : 0 ≤ Real.exp (1405/2000) := (Real.exp_pos _).le
  have key : Real.exp 1 ^ 3 * Real.exp (1405/2000) ≤ (2.7182818286:ℝ)^3 * (2.0188 : ℝ) :=
    mul_le_mul h3 hE hE0 (by norm_num)
  have fin : (2.7182818286:ℝ)^3 * (2.0188 : ℝ) < 5 * ((11405 : ℝ) / 4000) ^ 2 := by norm_num
  rw [hsplit]
  exact lt_of_le_of_lt key fin

end GwPaper.Mx
