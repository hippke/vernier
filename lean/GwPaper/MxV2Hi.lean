-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxV2Hi — numeric leaf (target 3)

**Statement.** `5 * ((11415 : ℝ) / 4000) ^ 2 < Real.exp ((7415 : ℝ) / 2000)`
Equivalent to `log 5 < I(11.415)`, i.e. `v_2 < 11.415`.

Checked with mpmath at 50 digits: lhs 40.71945, rhs 40.75180, relative margin 7.9e-4.

**Proof plan.** Reduce to bounds on `exp` at a rational point: write the exponent as an integer plus a small
rational remainder, e.g. `exp x = exp 1 ^ k * exp r` (`Real.exp_nat_mul`, `Real.exp_add`), bound `exp 1` by
`Real.exp_one_gt_d9` / `Real.exp_one_lt_d9` and `exp r` (`|r| ≤ 1`) by `Real.exp_bound` with `n = 8`
(or `Real.add_one_le_exp`-type lower bounds / Taylor partial sums), then `norm_num`. A relative accuracy of
1e-4 suffices. The shared toolkit `GwPaper.Nv*` (interval bounds for exp) may be used once it exists.


-/

namespace GwPaper.Mx

theorem mx_v2_hi_leaf : 5 * ((11415 : ℝ) / 4000) ^ 2 < Real.exp ((7415 : ℝ) / 2000) := by
  have hsplit : Real.exp ((7415 : ℝ) / 2000) = Real.exp 3 * Real.exp ((283 : ℝ) / 400) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hthree : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hA : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hr : |(283 : ℝ) / 400| ≤ 1 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  have hb := Real.exp_bound hr (n := 8) (by norm_num)
  have hlow := (abs_le.1 hb).1
  have key : 5 * ((11415 : ℝ) / 4000) ^ 2 < (2.7182818283 : ℝ) ^ 3 *
      (∑ m ∈ Finset.range 8, ((283 : ℝ) / 400) ^ m / (m.factorial : ℝ) -
        |(283 : ℝ) / 400| ^ 8 * ((Nat.succ 8 : ℕ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)))) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsplit, hthree]
  calc 5 * ((11415 : ℝ) / 4000) ^ 2 < (2.7182818283 : ℝ) ^ 3 *
      (∑ m ∈ Finset.range 8, ((283 : ℝ) / 400) ^ m / (m.factorial : ℝ) -
        |(283 : ℝ) / 400| ^ 8 * ((Nat.succ 8 : ℕ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)))) := key
    _ ≤ (2.7182818283 : ℝ) ^ 3 * Real.exp ((283 : ℝ) / 400) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
    _ < Real.exp 1 ^ 3 * Real.exp ((283 : ℝ) / 400) :=
        mul_lt_mul_of_pos_right hA (Real.exp_pos _)

end GwPaper.Mx
