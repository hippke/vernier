-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab05: sup certificate on the slab `c ∈ [5/2, 3]` (kernel leaf)

Box `a ∈ [-71/2, 71/2]`, `b ∈ [0, 12]`, `c ∈ [5/2, 3]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

/-- Coordinate wrapper (proved): the slab certificate follows from the kernel checker on the integer box
`![-142, 0, 10] .. ![142, 48, 12]` at scale `2^{-2}`. Once `cjChkSup` has a real body, the leaf is
`cj_sup_slab_05_of_chk d (by decide +kernel)` (or a `cj_box_split` glue of such sub-boxes). -/
theorem cj_sup_slab_05_of_chk (d : ℕ) (h : cjChkSup 2 ![-142, 0, 10] ![142, 48, 12] d = true) :
    CjBoxSupCert ![(-71 / 2 : ℝ), 0, (5 / 2 : ℝ)] ![(71 / 2 : ℝ), (12 : ℝ), (3 : ℝ)] := by
  have := cj_chk_sup_sound 2 _ _ d h
  convert this using 1 <;> funext i <;> fin_cases i <;> norm_num

-- cost units 38
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p0 : cjchkGood (cjchkPath [false, false] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 5 _ (by decide +kernel)

-- cost units 46
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p1 : cjchkGood (cjchkPath [false, true, false] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 6 _ (by decide +kernel)

-- cost units 222
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p2 : cjchkGood (cjchkPath [false, true, true, false] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 9 _ (by decide +kernel)

-- cost units 252
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p3 : cjchkGood (cjchkPath [false, true, true, true, false, false] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 8 _ (by decide +kernel)

-- cost units 143
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p4 : cjchkGood (cjchkPath [false, true, true, true, false, true, false, false] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 8 _ (by decide +kernel)

-- cost units 864
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p5 : cjchkGood (cjchkPath [false, true, true, true, false, true, false, true] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 8 _ (by decide +kernel)

-- cost units 138
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p6 : cjchkGood (cjchkPath [false, true, true, true, false, true, true] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 6 _ (by decide +kernel)

-- cost units 6
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p7 : cjchkGood (cjchkPath [false, true, true, true, true] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 1 _ (by decide +kernel)

-- cost units 162
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_05_p8 : cjchkGood (cjchkPath [true] ⟨2, -142, 0, 10, 142, 48, 12⟩) :=
  cj_chk_good_of_rec 12 _ (by decide +kernel)

theorem cj_sup_slab_05_int : CjBoxSupCert ![((-142 : ℤ) : ℝ) / 2 ^ 2, ((0 : ℤ) : ℝ) / 2 ^ 2, ((10 : ℤ) : ℝ) / 2 ^ 2]
    ![((142 : ℤ) : ℝ) / 2 ^ 2, ((48 : ℤ) : ℝ) / 2 ^ 2, ((12 : ℤ) : ℝ) / 2 ^ 2] :=
  cj_chk_cert_of_good 2 (-142) (0) (10) (142) (48) (12)
    (cj_chk_good_split _ [] (cj_chk_good_split _ [false] cj_sup_slab_05_p0 (cj_chk_good_split _ [false, true] cj_sup_slab_05_p1 (cj_chk_good_split _ [false, true, true] cj_sup_slab_05_p2 (cj_chk_good_split _ [false, true, true, true] (cj_chk_good_split _ [false, true, true, true, false] cj_sup_slab_05_p3 (cj_chk_good_split _ [false, true, true, true, false, true] (cj_chk_good_split _ [false, true, true, true, false, true, false] cj_sup_slab_05_p4 cj_sup_slab_05_p5) cj_sup_slab_05_p6)) cj_sup_slab_05_p7)))) cj_sup_slab_05_p8)



theorem cj_sup_slab_05 : CjBoxSupCert ![(-71 / 2 : ℝ), 0, (5 / 2 : ℝ)] ![(71 / 2 : ℝ), (12 : ℝ), (3 : ℝ)] := by
  have h := cj_sup_slab_05_int
  convert h using 1 <;> (funext i; fin_cases i <;> norm_num)

end GwPaper.Cr
