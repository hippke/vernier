-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbFaces

/-!
# Tb package `TbCdfMeas`: ball ⊆ (cell ∩ ball) ∪ 14 caps, as a measure inequality

Statement: `tb_cdf_meas`: for every `F ⊇ truncOctOpen` and every `r`,
`vol (tbBall r) ≤ vol (F ∩ tbBall r) + Σ_{p} vol (tbBall r ∩ tbHalf (tbSqN p) 1)
  + Σ_{σ} vol (tbBall r ∩ tbHalf (tbHexN σ) (√3/2))` (6 square and 8 hexagonal faces).

Proof plan.
1. Set inclusion `tbBall r ⊆ (F ∩ tbBall r) ∪ (⋃ p, tbBall r ∩ tbHalf (tbSqN p) 1) ∪ (⋃ σ, tbBall r ∩ tbHalf
   (tbHexN σ) (√3/2))`: for `x ∈ tbBall r`, if `x ∈ truncOctOpen` then `x ∈ F` (`hsup`); otherwise `tb_face_cover`.
   (`Set.mem_union`, `Set.mem_iUnion`, `by_cases`.)
2. `measure_mono` then `measure_union_le` (twice) and `measure_iUnion_fintype_le` for the two unions; `add_le_add`,
   `le_refl`; associate with `add_assoc` as needed (`gcongr`).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cdf_meas (F : Set (Fin 3 → ℝ)) (hsup : truncOctOpen ⊆ F) (r : ℝ) :
    volume (tbBall r) ≤ volume (F ∩ tbBall r) + ∑ p : Fin 3 × Bool, volume (tbBall r ∩ tbHalf (tbSqN p) 1) +
      ∑ σ : Fin 3 → Bool, volume (tbBall r ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) := by
  have hsub : tbBall r ⊆ (F ∩ tbBall r) ∪ (⋃ p : Fin 3 × Bool, tbBall r ∩ tbHalf (tbSqN p) 1) ∪
      (⋃ σ : Fin 3 → Bool, tbBall r ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) := by
    intro x hx
    by_cases hxo : x ∈ truncOctOpen
    · exact Or.inl (Or.inl ⟨hsup hxo, hx⟩)
    · rcases tb_face_cover x hxo with ⟨p, hp⟩ | ⟨σ, hσ⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, hx, hp⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨σ, hx, hσ⟩)
  have h1 : volume ((F ∩ tbBall r) ∪ (⋃ p : Fin 3 × Bool, tbBall r ∩ tbHalf (tbSqN p) 1) ∪
      (⋃ σ : Fin 3 → Bool, tbBall r ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2))) ≤
      volume (F ∩ tbBall r) + volume (⋃ p : Fin 3 × Bool, tbBall r ∩ tbHalf (tbSqN p) 1) +
        volume (⋃ σ : Fin 3 → Bool, tbBall r ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) :=
    (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
  have h2 : volume (⋃ p : Fin 3 × Bool, tbBall r ∩ tbHalf (tbSqN p) 1) ≤
      ∑ p : Fin 3 × Bool, volume (tbBall r ∩ tbHalf (tbSqN p) 1) :=
    measure_iUnion_fintype_le _ _
  have h3 : volume (⋃ σ : Fin 3 → Bool, tbBall r ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) ≤
      ∑ σ : Fin 3 → Bool, volume (tbBall r ∩ tbHalf (tbHexN σ) (Real.sqrt 3 / 2)) :=
    measure_iUnion_fintype_le _ _
  exact (measure_mono hsub).trans (h1.trans (add_le_add (add_le_add le_rfl h2) h3))

end GwPaper.Ct
