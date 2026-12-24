-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmThreshNum: numeric leaf `1.97 ≤ √960/(5π) ≤ 1.98`

mpmath (50 digits): `√960/(5π) = 1.97249422099679...`.

Proof plan: `√960 ∈ [30.983, 30.984]` (`Real.le_sqrt`, `Real.sqrt_le_left`/`Real.sqrt_le'` with `norm_num` on squares:
`30.983² = 959.946... ≤ 960 ≤ 960.008... = 30.984²`), `π ∈ (3.1415, 3.1416)` (`Real.pi_gt_d4`? use `Real.pi_gt_d2`-family:
`Real.pi_gt_3141592`/`Real.pi_gt_d6` and `Real.pi_lt_d6`), then `div_le_div_iff₀` and `norm_num`/`nlinarith`.
-/

open Real

noncomputable section

namespace GwPaper.Pm

theorem thresh_bounds : 1.97 ≤ √960 / (5 * π) ∧ √960 / (5 * π) ≤ 1.98 := by
  have hpi1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi2 : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hs1 : (30.983 : ℝ) ≤ √960 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs2 : √960 ≤ (30.984 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hpos : (0 : ℝ) < 5 * π := by linarith
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

end GwPaper.Pm
