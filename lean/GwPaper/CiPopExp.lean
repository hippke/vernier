-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CiPopData

/-!
# CiPopExp: the numeric constants of the population-power checker (package of part Ci; numeric leaves)

Statements (plain real inequalities; checked with mpmath at 50 digits):
* `ci_xThr_half`: `xThr / 2 = 13073/200`.
* `ci_exp_tau`: `ciLfix / 2^128 ≤ exp(-xThr/2)` (`ciLfix = 13937363721`, `exp(-65.365)·2^128 = 13937363768.66`,
  relative margin `3.4e-9`).
* `ci_u2_le`: `ciU2 / 2^64 ≤ (xThr/2)²/2` (`ciU2 = ⌊65.365²/2 · 2^64⌋`).
* `ci_rdepth140`: `Rdepth 140 · 5/32 = 5913/98` (exact).

## Proof plan
* `ci_xThr_half`: `unfold xThr; norm_num`.
* `ci_exp_tau`: as `GwQ5.exp_tau` (GwQ5/Node.lean): `exp(xThr/2) = exp(1)^65 · exp(365/1000)`
  (`ci_xThr_half`, `Real.exp_add`, `Real.exp_natCast_mul` with `(65:ℝ) = (65:ℕ) * 1`); `exp 1 ≤ 2.7182818286`
  (`Real.exp_one_lt_d9.le`, `pow_le_pow_left₀`); `Real.exp_bound` with `|365/1000| ≤ 1`, `n = 14`
  (upper end of `abs_le`); then `Real.exp_neg`, `le_div_iff₀`, `simp only [Finset.sum_range_succ, Nat.factorial]`,
  `unfold ciLfix`, `norm_num`. The Python mirror asserts `ciLfix · 2.7182818286^65 · (T14(0.365) + rem) ≤ 2^128`
  with exactly this bound.
* `ci_u2_le`: `rw [ci_xThr_half]; unfold ciU2; norm_num`.
* `ci_rdepth140`: `unfold GwQ1.Rdepth; norm_num`.

-/

open Real

noncomputable section

namespace GwPaper.Cr

theorem ci_xThr_half : xThr / 2 = 13073 / 200 := by
  unfold xThr; norm_num

theorem ci_exp_tau : (ciLfix : ℝ) / 2 ^ 128 ≤ Real.exp (-(xThr / 2)) := by
  rw [ci_xThr_half]
  have hr : |(365 / 1000 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.exp_bound hr (n := 14) (by norm_num)
  have h2 := (abs_le.1 h).2
  have hU : Real.exp (13073 / 200 : ℝ) ≤ (2.7182818286 : ℝ) ^ 65 *
      (∑ m ∈ Finset.range 14, (365 / 1000 : ℝ) ^ m / (m.factorial : ℝ) +
        |(365 / 1000 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) := by
    rw [show (13073 / 200 : ℝ) = 65 + 365 / 1000 by norm_num, Real.exp_add,
      show (65 : ℝ) = (65 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 65) (by linarith)
      (Real.exp_pos _).le (by positivity)
  have he := Real.exp_pos (13073 / 200 : ℝ)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ he]
  calc (ciLfix : ℝ) / 2 ^ 128 * Real.exp (13073 / 200 : ℝ) ≤ (ciLfix : ℝ) / 2 ^ 128 *
      ((2.7182818286 : ℝ) ^ 65 *
        (∑ m ∈ Finset.range 14, (365 / 1000 : ℝ) ^ m / (m.factorial : ℝ) +
          |(365 / 1000 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
    _ ≤ 1 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 365 / 1000)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
        unfold ciLfix
        norm_num

theorem ci_u2_le : (ciU2 : ℝ) / ((2 ^ 64 : ℕ) : ℝ) ≤ (xThr / 2) ^ 2 / 2 := by
  rw [ci_xThr_half]; unfold ciU2; norm_num

theorem ci_rdepth140 : GwQ1.Rdepth 140 * 5 / 32 = ((5913 : ℕ) : ℝ) / ((98 : ℕ) : ℝ) := by
  unfold GwQ1.Rdepth; norm_num

end GwPaper.Cr
