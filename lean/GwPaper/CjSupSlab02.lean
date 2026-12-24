-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab02: sup certificate on the slab `c ∈ [1, 3/2]` (kernel leaf)

Box `a ∈ [-22, 22]`, `b ∈ [0, 15/2]`, `c ∈ [1, 3/2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

/-- Glue: the slab statement from one successful run of the checker at scale `2^{-2}` (any depth `d`).
Once `cjChkSup` has a real body, close the leaf with `cjSupSlab02_of_chk d (by decide +kernel)`
(or split the box with `cj_box_split` if the kernel run exceeds the 6 GB cap). -/
theorem cjSupSlab02_of_chk (d : ℕ) (h : cjChkSup 2 ![-88, 0, 4] ![88, 30, 6] d = true) :
    CjBoxSupCert ![(-22 : ℝ), 0, (1 : ℝ)] ![(22 : ℝ), (15 / 2 : ℝ), (3 / 2 : ℝ)] := by
  have key := cj_chk_sup_sound 2 ![-88, 0, 4] ![88, 30, 6] d h
  have e1 : (fun i => (((![-88, 0, 4] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) =
      ![(-22 : ℝ), 0, (1 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  have e2 : (fun i => (((![88, 30, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) =
      ![(22 : ℝ), (15 / 2 : ℝ), (3 / 2 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2] at key
  exact key

set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_02_p0 : cjchkGood (cjchkPath [false] ⟨2, -88, 0, 4, 88, 30, 6⟩) :=
  cj_chk_good_of_rec 13 _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_02_p1 : cjchkGood (cjchkPath [true] ⟨2, -88, 0, 4, 88, 30, 6⟩) :=
  cj_chk_good_of_rec 13 _ (by decide +kernel)

theorem cj_sup_slab_02_int : CjBoxSupCert ![((-88 : ℤ) : ℝ) / 2 ^ 2, ((0 : ℤ) : ℝ) / 2 ^ 2, ((4 : ℤ) : ℝ) / 2 ^ 2]
    ![((88 : ℤ) : ℝ) / 2 ^ 2, ((30 : ℤ) : ℝ) / 2 ^ 2, ((6 : ℤ) : ℝ) / 2 ^ 2] :=
  cj_chk_cert_of_good 2 (-88) (0) (4) (88) (30) (6)
    (cj_chk_good_split _ [] cj_sup_slab_02_p0 cj_sup_slab_02_p1)

theorem cj_sup_slab_02 : CjBoxSupCert ![(-22 : ℝ), 0, (1 : ℝ)] ![(22 : ℝ), (15 / 2 : ℝ), (3 / 2 : ℝ)] := by
  have e1 : (![(-22 : ℝ), 0, (1 : ℝ)]) =
      ![((-88 : ℤ) : ℝ) / 2 ^ 2, ((0 : ℤ) : ℝ) / 2 ^ 2, ((4 : ℤ) : ℝ) / 2 ^ 2] := by
    funext i; fin_cases i <;> norm_num
  have e2 : (![(22 : ℝ), (15 / 2 : ℝ), (3 / 2 : ℝ)]) =
      ![((88 : ℤ) : ℝ) / 2 ^ 2, ((30 : ℤ) : ℝ) / 2 ^ 2, ((6 : ℤ) : ℝ) / 2 ^ 2] := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2]
  exact cj_sup_slab_02_int

end GwPaper.Cr
