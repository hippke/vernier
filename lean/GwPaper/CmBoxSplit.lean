-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmBoxSplit: halving a box (package)

Plan. `cmBox lo hi ⊆ cmBox lo (update hi i t) ∪ cmBox (update lo i t) hi` (`le_total (y i) t`;
`Function.update_apply`, cases `j = i`), then `lintegral_mono_set` and `lintegral_union_le` (after `Set.inter_union_distrib_left`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_box_split (S : Set Θ) (lo hi : Θ) (i : Fin 3) (t : ℝ) (n : ℕ) :
    ∫⁻ y in S ∩ cmBox lo hi, cmF n y ≤
      (∫⁻ y in S ∩ cmBox lo (Function.update hi i t), cmF n y) +
        ∫⁻ y in S ∩ cmBox (Function.update lo i t) hi, cmF n y := by
  have hsub : S ∩ cmBox lo hi ⊆
      (S ∩ cmBox lo (Function.update hi i t)) ∪ (S ∩ cmBox (Function.update lo i t) hi) := by
    rintro y ⟨hS, hy⟩
    rcases le_total (y i) t with h | h
    · left
      refine ⟨hS, fun j => ?_⟩
      have hj := hy j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_apply, ite_true]
        exact ⟨hj.1, h⟩
      · simp only [Function.update_apply, hji, ite_false]
        exact hj
    · right
      refine ⟨hS, fun j => ?_⟩
      have hj := hy j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_apply, ite_true]
        exact ⟨h, hj.2⟩
      · simp only [Function.update_apply, hji, ite_false]
        exact hj
  exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)

end GwPaper.Cr
