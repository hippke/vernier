-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab11: sup certificate on the slab `c ∈ [11/2, 6]` (kernel leaf)

Box `a ∈ [-125/2, 125/2]`, `b ∈ [0, 21]`, `c ∈ [11/2, 6]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

-- depth plan 11 (7 parts, cost units <= 798)
-- cost units 30
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p0 : cjchkGood (cjchkPath [false, false] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 3 _ (by decide +kernel)

-- cost units 26
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p1 : cjchkGood (cjchkPath [false, true, false] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 4 _ (by decide +kernel)

-- cost units 82
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p2 : cjchkGood (cjchkPath [false, true, true, false] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 9 _ (by decide +kernel)

-- cost units 322
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p3 : cjchkGood (cjchkPath [false, true, true, true, false, false] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 10 _ (by decide +kernel)

-- cost units 798
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p4 : cjchkGood (cjchkPath [false, true, true, true, false, true] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 9 _ (by decide +kernel)

-- cost units 2
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p5 : cjchkGood (cjchkPath [false, true, true, true, true] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 0 _ (by decide +kernel)

-- cost units 46
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_11_p6 : cjchkGood (cjchkPath [true] ⟨2, -250, 0, 22, 250, 84, 24⟩) :=
  cj_chk_good_of_rec 8 _ (by decide +kernel)

theorem cj_sup_slab_11_int : CjBoxSupCert ![((-250 : ℤ) : ℝ) / 2 ^ 2, ((0 : ℤ) : ℝ) / 2 ^ 2, ((22 : ℤ) : ℝ) / 2 ^ 2]
    ![((250 : ℤ) : ℝ) / 2 ^ 2, ((84 : ℤ) : ℝ) / 2 ^ 2, ((24 : ℤ) : ℝ) / 2 ^ 2] :=
  cj_chk_cert_of_good 2 (-250) (0) (22) (250) (84) (24)
    (cj_chk_good_split _ [] (cj_chk_good_split _ [false] cj_sup_slab_11_p0 (cj_chk_good_split _ [false, true] cj_sup_slab_11_p1 (cj_chk_good_split _ [false, true, true] cj_sup_slab_11_p2 (cj_chk_good_split _ [false, true, true, true] (cj_chk_good_split _ [false, true, true, true, false] cj_sup_slab_11_p3 cj_sup_slab_11_p4) cj_sup_slab_11_p5)))) cj_sup_slab_11_p6)

theorem cj_sup_slab_11 : CjBoxSupCert ![(-125 / 2 : ℝ), 0, (11 / 2 : ℝ)] ![(125 / 2 : ℝ), (21 : ℝ), (6 : ℝ)] := by
  convert cj_sup_slab_11_int using 1 <;> funext i <;> fin_cases i <;> norm_num

end GwPaper.Cr
