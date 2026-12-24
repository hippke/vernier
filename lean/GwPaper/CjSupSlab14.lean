-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab14: sup certificate on the slab `c ∈ [7, 15/2]` (kernel leaf)

Box `a ∈ [-76, 76]`, `b ∈ [0, 51/2]`, `c ∈ [7, 15/2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
Plan: `have := cj_chk_sup_sound 2 lo hi d (by decide +kernel)` with `lo = ![-4A, 0, 4c₀]`, `hi = ![4A, 4B, 4c₁]`
(scale `2^{-2}`), then `convert this using 2` and `norm_num` on the coordinates (`Fin` cases, `Matrix.cons_val_*`).
If one `decide +kernel` exceeds the 6 GB cap, split the box in `a` (and `b`) into sub-boxes, one theorem each, and
glue with `cj_box_split` (memory is per declaration). Choose the depth `d` from the Python mirror of the checker
(see `CjChkCode`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_sup_slab_14 : CjBoxSupCert ![(-76 : ℝ), 0, (7 : ℝ)] ![(76 : ℝ), (51 / 2 : ℝ), (15 / 2 : ℝ)] := by
  have h := cj_chk_sup_sound 2 (![-304, 0, 28] : Fin 3 → ℤ) (![304, 102, 30] : Fin 3 → ℤ) 15
    (by decide +kernel)
  have e1 : (fun i => (((![-304, 0, 28] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) = ![(-76 : ℝ), 0, (7 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  have e2 : (fun i => (((![304, 102, 30] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) = ![(76 : ℝ), (51 / 2 : ℝ), (15 / 2 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2] at h
  exact h

end GwPaper.Cr
