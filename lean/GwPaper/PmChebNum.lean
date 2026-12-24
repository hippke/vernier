-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmChebNum: numeric leaf for the Chebyshev constant at `α = 0.01`, `β = 0.9`, `K = 70`

`√(2/0.01) = √200 = 14.142...`, `(2 + 280)/(70 - √200)² = 0.0903817 ≤ 0.1` (mpmath).

Proof plan: `2/0.01 = 200` (`norm_num`); `14.14 ≤ √200 ≤ 14.15` (`Real.le_sqrt`, `Real.sqrt_le'`, squares by `norm_num`);
then `70 - √200 ≥ 55.85`, `(70 - √200)² ≥ 3119.2`, `282/3119.2 ≤ 0.1` (`div_le_iff₀`, `nlinarith`).
-/

open Real

noncomputable section

namespace GwPaper.Pm

theorem cheb_paper_const : √(2 / 0.01) < 70 ∧ (2 + 4 * 70) / (70 - √(2 / 0.01)) ^ 2 ≤ 1 - 0.9 := by
  have h200 : (2 / 0.01 : ℝ) = 200 := by norm_num
  rw [h200]
  set s : ℝ := √200 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 200 := Real.sq_sqrt (by norm_num)
  have hlo : (14.14 : ℝ) ≤ s := by nlinarith
  have hhi : s ≤ 14.15 := by nlinarith
  have hlt : s < 70 := by linarith
  have hpos : (0 : ℝ) < (70 - s) ^ 2 := by
    have : (0 : ℝ) < 70 - s := by linarith
    positivity
  have hbig : (3119.2 : ℝ) ≤ (70 - s) ^ 2 := by nlinarith
  refine ⟨hlt, ?_⟩
  have h01 : (1 : ℝ) - 0.9 = 0.1 := by norm_num
  rw [h01, div_le_iff₀ hpos]
  nlinarith

end GwPaper.Pm
