-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CfNumExp65 (numeric leaf): `exp(-65)` at scale `2^160`

Values `exp(-65) 2^160 (1 ∓ 1e-7)` rounded outward (mpmath 60 digits).

## Plan
`exp(-65) = (exp 1)⁻¹ ^ 65` (`Real.exp_neg`, `← Real.exp_one_pow`, `Real.exp_nat_mul`); `Real.exp_one_gt_d9`,
`Real.exp_one_lt_d9` give relative error `65 · 1.1e-10 ≈ 7.2e-9 < 1e-7`; `pow_le_pow_left`, `inv_pow`, `norm_num`.
-/

open Real

noncomputable section

namespace GwPaper.Cr

theorem cf_exp65_bounds :
    (86229911246454803013 : ℝ) / 2 ^ 160 ≤ Real.exp (-65) ∧ Real.exp (-65) ≤ (86229928492438776903 : ℝ) / 2 ^ 160 := by
  have hexp : Real.exp (-65) = (Real.exp 1)⁻¹ ^ 65 := by
    rw [inv_pow, ← Real.exp_natCast_mul, ← Real.exp_neg]
    norm_num
  have hA : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hB : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlo : (1 / (2.7182818286 : ℝ)) ≤ (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hpos hB.le
  have hhi : (Real.exp 1)⁻¹ ≤ 1 / (2.7182818283 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hA.le
  rw [hexp]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlo 65)
    norm_num
  · refine le_trans (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hhi 65) ?_
    norm_num

end GwPaper.Cr
