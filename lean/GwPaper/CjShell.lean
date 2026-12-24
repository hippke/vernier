-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdMainPt
import GwPaper.CjDefs

/-!
# CjShell: the radial shell `cdRc² < cdV ≤ 8613/10000` (package)

`cd_normSq_le`: `‖G‖² ≤ cdP v = 1 - v + (81/100) v²`; `cdP` is convex, so on `[0.6084, 0.8613]` it is at most
`max(cdP 0.6084, cdP 0.8613) = max(0.69142…, 0.73956…) ≤ 0.7396 = (43/50)²` (mpmath: `cdP(0.8613) = 0.7395594…`).
Then `‖G‖ ≤ 43/50` by `abs_le_of_sq_le_sq'`/`pow_le_pow_left` inverse
(`sq_le_sq'`, `norm_nonneg`). Pure `nlinarith [mul_nonneg (v - 0.6084 ≥ 0) (0.8613 - v ≥ 0)]` for the convexity step.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_sup_shell (y : Θ) (hv : cdV y ≤ cjVsh) : ‖cdG y‖ ≤ 43 / 50 ∨ cdV y ≤ cdRc ^ 2 := by
  by_cases h : cdV y ≤ cdRc ^ 2
  · exact Or.inr h
  · left
    have hlo : (6084 / 10000 : ℝ) ≤ cdV y := by
      have h' : cdRc ^ 2 < cdV y := not_le.mp h
      unfold cdRc at h'
      norm_num at h'
      linarith
    have hhi : cdV y ≤ 8613 / 10000 := hv
    have hP : cdP (cdV y) ≤ (43 / 50) ^ 2 := by
      unfold cdP cdQ
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    have h1 := cd_normSq_le y
    have hn := norm_nonneg (cdG y)
    nlinarith [h1, hP, hn]

end GwPaper.Cr
