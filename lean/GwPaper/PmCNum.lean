-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmCNum: numeric leaf `7.637 ≤ 5√21/3 ≤ 7.638`

Paper Sect. 2.2: `c(∞) = 5√21/3 ≈ 7.64`. mpmath (50 digits): `5√21/3 = 7.63762615825973...`
(relative margins 8e-5 and 5e-5).

Proof plan: `unfold cInf`; bracket `√21` by `4.5825 ≤ √21 ≤ 4.5828` (`Real.le_sqrt`, `Real.sqrt_le'` / `Real.sqrt_le_sqrt` with
`norm_num` on the squares `4.5825² = 20.9993... ≤ 21 ≤ 21.0020... = 4.5828²`), then `constructor <;> linarith` / `norm_num`.
-/

open Real

noncomputable section

namespace GwPaper.Pm

theorem cInf_bounds : 7.637 ≤ cInf ∧ cInf ≤ 7.638 := by
  unfold cInf
  have hs0 : (0 : ℝ) ≤ √21 := Real.sqrt_nonneg 21
  have hs2 : (√21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hlo : (4.5825 : ℝ) ≤ √21 := by nlinarith
  have hhi : √21 ≤ (4.5828 : ℝ) := by nlinarith
  constructor <;> linarith

end GwPaper.Pm
