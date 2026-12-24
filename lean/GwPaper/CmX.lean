-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmSplit
import GwPaper.CmQuarter
import GwPaper.CmFarCut
import GwPaper.CmFarSlab0
import GwPaper.CmFarSlab1
import GwPaper.CmFarSlab2
import GwPaper.CmFarSlab3
import GwPaper.CmFarSlab4
import GwPaper.CmFarSlab5
import GwPaper.CmFarSlab6
import GwPaper.CmFarSlab7
import GwPaper.CmTailC
import GwPaper.CmTailB
import GwPaper.CmTailA
import GwPaper.CmNearAll
import GwPaper.CmNearFace0
import GwPaper.CmNearFace1
import GwPaper.CmNearFace2
import GwPaper.CmNearFace3
import GwPaper.CmNearFace4
import GwPaper.CmNearFace5

/-!
# CmX: the outside-core integrals `∫_{cdOut} ‖G‖^20 ≤ 20`, `∫_{cdOut} ‖G‖^32 ≤ 1` (package)

Plan. `cm_out_split`; near: `cm_near_cover` + `cm_near_face_0..5`; far: `cm_far_quarter` (factor 4), `cm_far_cut`,
`cm_far_slab_0..7`, `cm_tail_c`, `cm_tail_b`, `cm_tail_a`. All bounds are `ENNReal.ofReal` of nonnegative rationals:
combine with `add_le_add`, `mul_le_mul_left'`, `← ENNReal.ofReal_add`, `ENNReal.ofReal_mul`, `Finset.sum_range_succ`, and
finish with `ENNReal.ofReal_le_ofReal` + `norm_num`:
power 20: `(1/20 + 1/20 + 3/10 + 3/10 + 21/10 + 21/10) + 4 (Σ slabs 343/100 + 1/5 + 1/10000 + 1/10000) = 19.4208 ≤ 20`;
power 32: `(1/1000·2 + 3/250·2 + 11/100·2) + 4 (Σ slabs 721/10000 + 1/5000 + 1/10000 + 1/10000) = 0.536 ≤ 1`.
With the proposed `CdDefs` values (`cdX10 = 20`, `cdX16 = 1`) `CdOutX10`/`CdOutX16` are closed by
`by unfold cdX10; exact cm_X10` and `by unfold cdX16; exact cm_X16` (diffs in `cm_proposal/`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Scalar step: `4 * ofReal x = ofReal (4 x)` for `x ≥ 0`. -/
private lemma cmx_four_mul (x : ℝ) : (4 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (4 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem cm_X10 : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ 20 ≤ ENNReal.ofReal 20 := by
  show ∫⁻ y in cdOut, cmF 20 y ≤ ENNReal.ofReal 20
  have hsplit := cm_out_split 20
  have hnear := cm_near_cover 20
  have hquart := cm_far_quarter 20
  have hcut := cm_far_cut 20
  have n0 := (cm_near_face_0).1
  have n1 := (cm_near_face_1).1
  have n2 := (cm_near_face_2).1
  have n3 := (cm_near_face_3).1
  have n4 := (cm_near_face_4).1
  have n5 := (cm_near_face_5).1
  have s0 := (cm_far_slab_0).1
  have s1 := (cm_far_slab_1).1
  have s2 := (cm_far_slab_2).1
  have s3 := (cm_far_slab_3).1
  have s4 := (cm_far_slab_4).1
  have s5 := (cm_far_slab_5).1
  have s6 := (cm_far_slab_6).1
  have s7 := (cm_far_slab_7).1
  have tc := (cm_tail_c).1
  have tb := (cm_tail_b).1
  have ta := (cm_tail_a).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcut
  have hN : (∫⁻ y in cmNear, cmF 20 y) ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) +
      ENNReal.ofReal (3 / 10) + ENNReal.ofReal (3 / 10) + ENNReal.ofReal (21 / 10) + ENNReal.ofReal (21 / 10) :=
    hnear.trans (by gcongr)
  have hF : (∫⁻ y in cmFar, cmF 20 y) ≤ 4 * (ENNReal.ofReal (27 / 100) + ENNReal.ofReal (4 / 5) +
      ENNReal.ofReal (24 / 25) + ENNReal.ofReal (33 / 50) + ENNReal.ofReal (7 / 20) + ENNReal.ofReal (19 / 100) +
      ENNReal.ofReal (3 / 25) + ENNReal.ofReal (2 / 25) + ENNReal.ofReal (1 / 5) + ENNReal.ofReal (1 / 10000) +
      ENNReal.ofReal (1 / 10000)) :=
    hquart.trans (by gcongr; exact hcut.trans (by gcongr))
  refine hsplit.trans ((add_le_add hN hF).trans ?_)
  simp (disch := norm_num) only [← ENNReal.ofReal_add]
  rw [cmx_four_mul]
  simp (disch := norm_num) only [← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  norm_num

theorem cm_X16 : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ 32 ≤ ENNReal.ofReal 1 := by
  show ∫⁻ y in cdOut, cmF 32 y ≤ ENNReal.ofReal 1
  have hsplit := cm_out_split 32
  have hnear := cm_near_cover 32
  have hquart := cm_far_quarter 32
  have hcut := cm_far_cut 32
  have n0 := (cm_near_face_0).2
  have n1 := (cm_near_face_1).2
  have n2 := (cm_near_face_2).2
  have n3 := (cm_near_face_3).2
  have n4 := (cm_near_face_4).2
  have n5 := (cm_near_face_5).2
  have s0 := (cm_far_slab_0).2
  have s1 := (cm_far_slab_1).2
  have s2 := (cm_far_slab_2).2
  have s3 := (cm_far_slab_3).2
  have s4 := (cm_far_slab_4).2
  have s5 := (cm_far_slab_5).2
  have s6 := (cm_far_slab_6).2
  have s7 := (cm_far_slab_7).2
  have tc := (cm_tail_c).2
  have tb := (cm_tail_b).2
  have ta := (cm_tail_a).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcut
  have hN : (∫⁻ y in cmNear, cmF 32 y) ≤ ENNReal.ofReal (1 / 1000) + ENNReal.ofReal (1 / 1000) +
      ENNReal.ofReal (3 / 250) + ENNReal.ofReal (3 / 250) + ENNReal.ofReal (11 / 100) + ENNReal.ofReal (11 / 100) :=
    hnear.trans (by gcongr)
  have hF : (∫⁻ y in cmFar, cmF 32 y) ≤ 4 * (ENNReal.ofReal (3 / 500) + ENNReal.ofReal (7 / 250) +
      ENNReal.ofReal (3 / 125) + ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 400) + ENNReal.ofReal (1 / 1000) +
      ENNReal.ofReal (1 / 2500) + ENNReal.ofReal (1 / 5000) + ENNReal.ofReal (1 / 5000) +
      ENNReal.ofReal (1 / 10000) + ENNReal.ofReal (1 / 10000)) :=
    hquart.trans (by gcongr; exact hcut.trans (by gcongr))
  refine hsplit.trans ((add_le_add hN hF).trans ?_)
  simp (disch := norm_num) only [← ENNReal.ofReal_add]
  rw [cmx_four_mul]
  simp (disch := norm_num) only [← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  norm_num

end GwPaper.Cr
