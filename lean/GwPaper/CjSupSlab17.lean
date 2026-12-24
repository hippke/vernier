-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab17: sup certificate on the slab `c ∈ [17/2, 9]` (kernel leaf)

Box `a ∈ [-179/2, 179/2]`, `b ∈ [0, 30]`, `c ∈ [17/2, 9]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

theorem cj_sup_slab_17 : CjBoxSupCert ![(-179 / 2 : ℝ), 0, (17 / 2 : ℝ)] ![(179 / 2 : ℝ), (30 : ℝ), (9 : ℝ)] := by
  -- depth 13 (slab 17: 149 nodes, min depth 13, 193878 ops; one declaration)
  have h : cjChkSup 2 ![-358, 0, 34] ![358, 120, 36] 13 = true := by decide +kernel
  have key := cj_chk_sup_sound 2 ![-358, 0, 34] ![358, 120, 36] 13 h
  have e1 : (![(-179 / 2 : ℝ), 0, (17 / 2 : ℝ)]) =
      (fun i : Fin 3 => ((((![-358, 0, 34] : Fin 3 → ℤ) i : ℤ) : ℝ)) / 2 ^ 2) := by
    funext i; fin_cases i <;> norm_num
  have e2 : (![(179 / 2 : ℝ), (30 : ℝ), (9 : ℝ)]) =
      (fun i : Fin 3 => ((((![358, 120, 36] : Fin 3 → ℤ) i : ℤ) : ℝ)) / 2 ^ 2) := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2]
  exact key

end GwPaper.Cr
