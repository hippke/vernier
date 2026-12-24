-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxV1Hi — numeric leaf (target 3)

**Statement.** `3 * ((9775 : ℝ) / 4000) ^ 2 < Real.exp ((5775 : ℝ) / 2000)`
Equivalent to `log 3 < I(9.775)`, i.e. `v_1 < 9.775`.

Checked with mpmath at 50 digits: lhs 17.91574, rhs 17.94838, relative margin 1.8e-3.

**Proof plan.** Reduce to bounds on `exp` at a rational point: write the exponent as an integer plus a small
rational remainder, e.g. `exp x = exp 1 ^ k * exp r` (`Real.exp_nat_mul`, `Real.exp_add`), bound `exp 1` by
`Real.exp_one_gt_d9` / `Real.exp_one_lt_d9` and `exp r` (`|r| ≤ 1`) by `Real.exp_bound` with `n = 8`
(or `Real.add_one_le_exp`-type lower bounds / Taylor partial sums), then `norm_num`. A relative accuracy of
1e-4 suffices. The shared toolkit `GwPaper.Nv*` (interval bounds for exp) may be used once it exists.


-/

namespace GwPaper.Mx

theorem mx_v1_hi_leaf : 3 * ((9775 : ℝ) / 4000) ^ 2 < Real.exp ((5775 : ℝ) / 2000) := by
  have h := Real.sum_le_exp_of_nonneg (x := (5775 : ℝ) / 2000) (by norm_num) 14
  have h2 : (3 * ((9775 : ℝ) / 4000) ^ 2) < ∑ i ∈ Finset.range 14, ((5775 : ℝ) / 2000) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith

end GwPaper.Mx
