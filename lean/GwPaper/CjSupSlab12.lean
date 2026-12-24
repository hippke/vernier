-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab12: sup certificate on the slab `c ∈ [6, 13/2]` (kernel leaf)

Box `a ∈ [-67, 67]`, `b ∈ [0, 45/2]`, `c ∈ [6, 13/2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
Plan: `have := cj_chk_sup_sound 2 lo hi d (by decide +kernel)` with `lo = ![-4A, 0, 4c₀]`, `hi = ![4A, 4B, 4c₁]`
(scale `2^{-2}`), then `convert this using 2` and `norm_num` on the coordinates (`Fin` cases, `Matrix.cons_val_*`).
If one `decide +kernel` exceeds the 6 GB cap, split the box in `a` (and `b`) into sub-boxes, one theorem each, and
glue with `cj_box_split` (memory is per declaration). Choose the depth `d` from the Python mirror of the checker
(see `CjChkCode`).

Status (2026-12-24): done. The leaf is `decide +kernel` on `cjChkSup 2 ![-268, 0, 24] ![268, 90, 26] 15 = true`
(depth from the Python mirror, slab 12: 291 nodes). Tested against the landed checker source of `GwPaper/CjChkCode.lean`
(concatenated test file, about 32-42 s, within the 6 GB cap). Needs the rebuilt `.olean` of `GwPaper.CjChkCode`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_sup_slab_12 : CjBoxSupCert ![(-67 : ℝ), 0, (6 : ℝ)] ![(67 : ℝ), (45 / 2 : ℝ), (13 / 2 : ℝ)] := by
  have h : cjChkSup 2 ![-268, 0, 24] ![268, 90, 26] 15 = true := by decide +kernel
  have key := cj_chk_sup_sound 2 ![-268, 0, 24] ![268, 90, 26] 15 h
  have e1 : (![(-67 : ℝ), 0, (6 : ℝ)]) =
      (fun i : Fin 3 => ((((![-268, 0, 24] : Fin 3 → ℤ) i : ℤ) : ℝ)) / 2 ^ 2) := by
    funext i; fin_cases i <;> norm_num
  have e2 : (![(67 : ℝ), (45 / 2 : ℝ), (13 / 2 : ℝ)]) =
      (fun i : Fin 3 => ((((![268, 90, 26] : Fin 3 → ℤ) i : ℤ) : ℝ)) / 2 ^ 2) := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2]
  exact key

end GwPaper.Cr
