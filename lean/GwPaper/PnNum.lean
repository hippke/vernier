-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# PnNum: the numeric leaves of the necessity bound at level 0.01 and power 0.9

Statements (checked with mpmath at 50 digits):
* `pn_exp_leaf`: `exp(4.205) ≤ 70` (true value 67.0206; margin 4.4 %). `4.205 = 5.8²/8 = 2.9²/2`.
* `pn_power_leaf`: `0.01 + √((70 - 1) · 0.01) < 0.9` (value 0.84066).

Proof plan.
* `pn_exp_leaf`: `4.205 = 4 + 0.205`, `Real.exp_add`; `Real.exp 4 = (Real.exp 1)^4` (`← Real.exp_nat_mul` or `Real.exp_one_pow`)
  `< 2.7182818286^4 < 54.5982` (`Real.exp_one_lt_d9`, `pow_lt_pow_left₀`); `Real.exp 0.205 ≤ 1.2276` from
  `Real.exp_bound (x := 0.205) (n := 4)` (`|x| ≤ 1`: `|exp x - Σ_{i<n} x^i/i!| ≤ |x|^n (n.succ / (n! n))`; `Finset.sum_range_succ`,
  `norm_num [Nat.factorial]`), product `≤ 67.03 ≤ 70` (`mul_le_mul`, `norm_num`). Any other route (e.g. the Nv toolkit, or
  `Real.exp_approx`) is fine.
* `pn_power_leaf` (checked):
  `have : √((70 - 1) * (0.01:ℝ)) < 0.89 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num` then `linarith`.
-/

namespace GwPaper.Pm

theorem pn_exp_leaf : Real.exp (4.205 : ℝ) ≤ 70 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h4le : Real.exp 4 ≤ 55 := by
    rw [h4]
    have h5 : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
      pow_le_pow_left₀ h1pos h1.le 4
    have h6 : (2.7182818286 : ℝ) ^ 4 ≤ 55 := by norm_num
    linarith
  have hb : Real.exp 0.205 ≤ 1.2276 := by
    have := Real.exp_bound' (x := (0.205 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hsplit : Real.exp (4.205 : ℝ) = Real.exp 4 * Real.exp 0.205 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have hpos : 0 ≤ Real.exp 0.205 := (Real.exp_pos _).le
  calc Real.exp 4 * Real.exp 0.205 ≤ 55 * 1.2276 := mul_le_mul h4le hb hpos (by norm_num)
    _ ≤ 70 := by norm_num

theorem pn_power_leaf : (0.01 : ℝ) + √((70 - 1) * 0.01) < 0.9 := by
  have : √((70 - 1) * (0.01:ℝ)) < 0.89 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end GwPaper.Pm
