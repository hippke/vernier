-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab15: sup certificate on the slab `c ∈ [15/2, 8]` (kernel leaf)

Box `a ∈ [-161/2, 161/2]`, `b ∈ [0, 27]`, `c ∈ [15/2, 8]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

theorem cj_sup_slab_15 : CjBoxSupCert ![(-161 / 2 : ℝ), 0, (15 / 2 : ℝ)] ![(161 / 2 : ℝ), (27 : ℝ), (8 : ℝ)] := by
  -- depth 14 (scan of the current checker source: true for d >= 14, false below); 2^2 scale: a in [-322, 322]/4, b in [0, 108]/4, c in [30, 32]/4
  have h : cjChkSup 2 ![-322, 0, 30] ![322, 108, 32] 14 = true := by decide +kernel
  have key := cj_chk_sup_sound 2 ![-322, 0, 30] ![322, 108, 32] 14 h
  have e1 : (![(-161 / 2 : ℝ), 0, (15 / 2 : ℝ)]) =
      (fun i : Fin 3 => ((((![-322, 0, 30] : Fin 3 → ℤ) i : ℤ) : ℝ)) / 2 ^ 2) := by
    funext i; fin_cases i <;> norm_num
  have e2 : (![(161 / 2 : ℝ), (27 : ℝ), (8 : ℝ)]) =
      (fun i : Fin 3 => ((((![322, 108, 32] : Fin 3 → ℤ) i : ℤ) : ℝ)) / 2 ^ 2) := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2]
  exact key

end GwPaper.Cr
