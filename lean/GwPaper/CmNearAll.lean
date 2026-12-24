-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmNearAll: the near region is covered by the six cones (package)

Plan. `y ∈ cmNear` has `y ≠ 0` (`cdV 0 = 0 < cdRc²`); take `i` with `|y i|` maximal (`Finset.exists_max_image` on
`Finset.univ`), `s = decide (0 < y i)`: then `0 < cmSg s * y i = |y i|` and `|y j| ≤ |y i|`, so `y ∈ cmCone i s`.
Then `lintegral_mono_set` and `lintegral_union_le` five times (the six sets in the order of the statement).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Every point of the near region lies in one of the six cube-face cones (`i` maximises `|y i|`). -/
private theorem cm_near_mem_cone (y : Θ) (hy : y ∈ cmNear) : ∃ i s, y ∈ cmCone i s := by
  obtain ⟨hR1, -⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |y k|) Finset.univ_nonempty
  have hi' : ∀ k, |y k| ≤ |y i| := fun k => hi k (Finset.mem_univ k)
  have hpos : 0 < |y i| := by
    rcases (abs_nonneg (y i)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∀ k, y k = 0 := fun k => by
        have h2 : |y k| = 0 := by linarith [hi' k, abs_nonneg (y k)]
        exact abs_eq_zero.mp h2
      have hV : cdV y = 0 := by simp [cdV, h0]
      have hR : (0 : ℝ) < cdRc ^ 2 := by norm_num [cdRc]
      linarith
  have hne : y i ≠ 0 := fun h0 => by simp [h0] at hpos
  rcases lt_or_gt_of_ne hne with hneg | hposi
  · have hc : cmSg false * y i = |y i| := by simp [cmSg, abs_of_neg hneg]
    refine ⟨i, false, ?_⟩
    show 0 < cmSg false * y i ∧ ∀ j, |y j| ≤ cmSg false * y i
    rw [hc]
    exact ⟨hpos, hi'⟩
  · have hc : cmSg true * y i = |y i| := by simp [cmSg, abs_of_pos hposi]
    refine ⟨i, true, ?_⟩
    show 0 < cmSg true * y i ∧ ∀ j, |y j| ≤ cmSg true * y i
    rw [hc]
    exact ⟨hpos, hi'⟩

theorem cm_near_cover (n : ℕ) :
    ∫⁻ y in cmNear, cmF n y ≤
      (∫⁻ y in cmNear ∩ cmCone 0 true, cmF n y) + (∫⁻ y in cmNear ∩ cmCone 0 false, cmF n y) +
      (∫⁻ y in cmNear ∩ cmCone 1 true, cmF n y) + (∫⁻ y in cmNear ∩ cmCone 1 false, cmF n y) +
      (∫⁻ y in cmNear ∩ cmCone 2 true, cmF n y) + ∫⁻ y in cmNear ∩ cmCone 2 false, cmF n y := by
  have hcov : cmNear ⊆ (((((cmNear ∩ cmCone 0 true) ∪ (cmNear ∩ cmCone 0 false)) ∪
      (cmNear ∩ cmCone 1 true)) ∪ (cmNear ∩ cmCone 1 false)) ∪ (cmNear ∩ cmCone 2 true)) ∪
      (cmNear ∩ cmCone 2 false) := by
    intro y hy
    obtain ⟨i, s, h⟩ := cm_near_mem_cone y hy
    have hy' : y ∈ cmNear ∩ cmCone i s := ⟨hy, h⟩
    fin_cases i <;> cases s <;> simp_all
  refine le_trans (lintegral_mono_set hcov) ?_
  refine le_trans (lintegral_union_le _ _ _) ?_
  gcongr
  refine le_trans (lintegral_union_le _ _ _) ?_
  gcongr
  refine le_trans (lintegral_union_le _ _ _) ?_
  gcongr
  refine le_trans (lintegral_union_le _ _ _) ?_
  gcongr
  refine le_trans (lintegral_union_le _ _ _) ?_
  gcongr

end GwPaper.Cr
