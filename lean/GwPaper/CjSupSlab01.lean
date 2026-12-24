-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab01: sup certificate on the slab `c ∈ [1/2, 1]` (kernel leaf)

Box `a ∈ [-35/2, 35/2]`, `b ∈ [0, 6]`, `c ∈ [1/2, 1]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

-- depth plan 1 (2 parts, cost units 629 / 681)
set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_01_p0 : cjchkGood (cjchkPath [false] ⟨2, -70, 0, 2, 70, 24, 4⟩) :=
  cj_chk_good_of_rec 12 _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem cj_sup_slab_01_p1 : cjchkGood (cjchkPath [true] ⟨2, -70, 0, 2, 70, 24, 4⟩) :=
  cj_chk_good_of_rec 13 _ (by decide +kernel)

theorem cj_sup_slab_01_int : CjBoxSupCert ![((-70 : ℤ) : ℝ) / 2 ^ 2, ((0 : ℤ) : ℝ) / 2 ^ 2, ((2 : ℤ) : ℝ) / 2 ^ 2]
    ![((70 : ℤ) : ℝ) / 2 ^ 2, ((24 : ℤ) : ℝ) / 2 ^ 2, ((4 : ℤ) : ℝ) / 2 ^ 2] :=
  cj_chk_cert_of_good 2 (-70) (0) (2) (70) (24) (4)
    (cj_chk_good_split _ [] cj_sup_slab_01_p0 cj_sup_slab_01_p1)

theorem cj_sup_slab_01 : CjBoxSupCert ![(-35 / 2 : ℝ), 0, (1 / 2 : ℝ)] ![(35 / 2 : ℝ), (6 : ℝ), (1 : ℝ)] := by
  convert cj_sup_slab_01_int using 1 <;> funext i <;> fin_cases i <;> norm_num

end GwPaper.Cr
