-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmSplit: `∫_{cdOut} F ≤ ∫_{cmNear} F + ∫_{cmFar} F` (package)

Plan. `cdOut ⊆ cmNear ∪ cmFar` (`cdV y > cdRc²`: either `cdV y ≤ 6` or `> 6`; `le_or_gt`), then
`lintegral_mono_set` and `lintegral_union_le`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_out_split (n : ℕ) :
    ∫⁻ y in cdOut, cmF n y ≤ (∫⁻ y in cmNear, cmF n y) + ∫⁻ y in cmFar, cmF n y := by
  have hsub : cdOut ⊆ cmNear ∪ cmFar := by
    intro y hy
    have hy' : cdRc ^ 2 < cdV y := hy
    rcases le_or_gt (cdV y) cmV1 with h | h
    · exact Or.inl ⟨hy', h⟩
    · exact Or.inr h
  calc ∫⁻ y in cdOut, cmF n y ≤ ∫⁻ y in cmNear ∪ cmFar, cmF n y := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in cmNear, cmF n y) + ∫⁻ y in cmFar, cmF n y := lintegral_union_le _ _ _

end GwPaper.Cr
