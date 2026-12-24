-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CfNumCmu (numeric leaf): bounds of the constant `cfCmu ≈ 1.354e-22` at scale `2^300`

Relative margin `1e-11` on each side (mpmath 60 digits). The expression is `cfCmu`
with `Tspan = 365·86400`, `tauSD = 330·(36525/100)·86400`, `fHi = 1500`, `fLo = 20` written out.

## Plan
Needs `π` to ~13 digits: `Real.pi_gt_d20`, `Real.pi_lt_d20` (20 digits). `π^1.5`: bracket by rationals `p ≤ π^1.5 ≤ q`
via `p² ≤ π³ ≤ q²` (`Real.rpow_natCast`, `Real.sqrt_eq_rpow`-style: `π^1.5 = √(π³)`, `Real.le_sqrt`, `Real.sqrt_le'`);
`√13608000` likewise (`Real.le_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_le_left`); then `div_le_div` monotonicity and
`norm_num`. (The Nv toolkit may replace the hand bounds later.)
-/

open Real

noncomputable section

namespace GwPaper.Cr

set_option exponentiation.threshold 512 in
theorem cf_Cmu_bounds :
    (275463221625764478410056917609042649596416577647974986143914113630208 : ℝ) / 2 ^ 300 ≤
        Real.sqrt 13608000 / (π ^ ((3 : ℝ) / 2) * (365 * 86400 : ℝ) ^ 6 *
          (5 * ((1500 : ℝ) ^ 3 - 20 ^ 3) / (3 * (330 * (36525 / 100) * 86400 : ℝ) ^ 3))) ∧
      Real.sqrt 13608000 / (π ^ ((3 : ℝ) / 2) * (365 * 86400 : ℝ) ^ 6 *
          (5 * ((1500 : ℝ) ^ 3 - 20 ^ 3) / (3 * (330 * (36525 / 100) * 86400 : ℝ) ^ 3))) ≤
        (275463221631273742842627299821569491770722699061646378911010335490048 : ℝ) / 2 ^ 300 := by
  have hpi1 : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hpi2 : π < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hpos : 0 < π := Real.pi_pos
  -- P = π^(3/2)
  set P : ℝ := π ^ ((3 : ℝ) / 2) with hPdef
  have hPpos : 0 < P := Real.rpow_pos_of_pos hpos _
  have hP2 : P ^ 2 = π ^ 3 := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have hpi3a : (3.14159265358979323846 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ hpi1 (by norm_num) (by norm_num)
  have hpi3b : π ^ 3 < (3.14159265358979323847 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi2 hpos.le (by norm_num)
  have hPlo : (55683279968317078 / 10 ^ 16 : ℝ) ≤ P := by
    apply le_of_sq_le_sq _ hPpos.le
    rw [hP2]; refine le_trans ?_ hpi3a.le; norm_num
  have hPhi : P ≤ (55683279968317079 / 10 ^ 16 : ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hP2]; refine le_trans hpi3b.le ?_; norm_num
  have hs0 : 0 ≤ Real.sqrt 13608000 := Real.sqrt_nonneg _
  have hslo : (36889022757454554179 / 10 ^ 16 : ℝ) ≤ Real.sqrt 13608000 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have hshi : Real.sqrt 13608000 ≤ (36889022757454554180 / 10 ^ 16 : ℝ) := by
    apply Real.sqrt_le_iff.mpr; constructor
    · norm_num
    · norm_num
  have hK : (0 : ℝ) < (365 * 86400 : ℝ) ^ 6 *
          (5 * ((1500 : ℝ) ^ 3 - 20 ^ 3) / (3 * (330 * (36525 / 100) * 86400 : ℝ) ^ 3)) := by norm_num
  set K : ℝ := (365 * 86400 : ℝ) ^ 6 *
          (5 * ((1500 : ℝ) ^ 3 - 20 ^ 3) / (3 * (330 * (36525 / 100) * 86400 : ℝ) ^ 3)) with hKdef
  have hKv : K = (365 * 86400 : ℝ) ^ 6 *
          (5 * ((1500 : ℝ) ^ 3 - 20 ^ 3) / (3 * (330 * (36525 / 100) * 86400 : ℝ) ^ 3)) := hKdef
  have hE : ∀ s : ℝ, s / (P * (365 * 86400 : ℝ) ^ 6 *
          (5 * ((1500 : ℝ) ^ 3 - 20 ^ 3) / (3 * (330 * (36525 / 100) * 86400 : ℝ) ^ 3))) = s / (P * K) := by
    intro s; rw [hKv, mul_assoc]
  rw [hE]
  constructor
  · calc (275463221625764478410056917609042649596416577647974986143914113630208 : ℝ) / 2 ^ 300
        ≤ (36889022757454554179 / 10 ^ 16 : ℝ) / ((55683279968317079 / 10 ^ 16 : ℝ) * K) := by
          rw [hKv]; norm_num
      _ ≤ _ := by
          apply div_le_div₀ hs0 hslo (by positivity) (mul_le_mul_of_nonneg_right hPhi hK.le)
  · calc Real.sqrt 13608000 / (P * K)
        ≤ (36889022757454554180 / 10 ^ 16 : ℝ) / ((55683279968317078 / 10 ^ 16 : ℝ) * K) := by
          apply div_le_div₀ (by norm_num) hshi (by rw [hKv]; positivity) (mul_le_mul_of_nonneg_right hPlo hK.le)
      _ ≤ _ := by rw [hKv]; norm_num

end GwPaper.Cr
