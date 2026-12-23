-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamGlue

/-!
# The range of `projX` has cut rank `≤ R` (package `LamProjRank`, part Lam)

Statement. For every `S`, `CutRankLE X R (projX X e S)` (`e : Fin R → (SideA X → ι) → ℝ` arbitrary).

Proof plan. Witnesses `u r w := e r (splitW X w).1` and `v r w := ∑ a, e r a * S (glue X a w)`; `projX` is literally
`∑_r u r w * v r w` (`rfl`). `RowsDep X (u r)`: if `w, w'` agree on `X` then `(splitW X w).1 = (splitW X w').1`
(`funext`, `Equiv.piEquivPiSubtypeProd_apply`). `RowsDep Xᶜ (v r)`: if `w, w'` agree on `Xᶜ` (`Finset.mem_compl`) then
`glue X a w = glue X a w'` (`glue_eq_of_agree`), so the sums agree termwise.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- The `X`-side factor `w ↦ e r (w|_X)` depends only on the rows in `X`. -/
private lemma rowsDep_splitW_side (X : Finset κ) {w w' : κ → ι}
    (h : ∀ c ∈ X, w c = w' c) : (splitW X w).1 = (splitW X w').1 := by
  funext ⟨c, hc⟩
  simp only [splitW, Equiv.piEquivPiSubtypeProd_apply]
  exact h c hc

/-- The complementary factor `w ↦ ∑_a e r a * S (glue X a w)` depends only on the rows outside `X`. -/
private lemma rowsDep_glue_sum (X : Finset κ) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ) (S : (κ → ι) → ℝ)
    (r : Fin R) {w w' : κ → ι} (h : ∀ c ∈ Xᶜ, w c = w' c) :
    ∑ a, e r a * S (glue X a w) = ∑ a, e r a * S (glue X a w') := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [glue_eq_of_agree X a (fun c hc => h c (Finset.mem_compl.mpr hc))]

/-- The range of `projX` has cut rank at most `R` across `X`: the factors are `e r` on the `X`-rows
and the `S`-sums on the complementary rows. -/
theorem cutRank_projX (X : Finset κ) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ) (S : (κ → ι) → ℝ) :
    CutRankLE X R (projX X e S) := by
  refine ⟨fun r w => e r (splitW X w).1, fun r w => ∑ a, e r a * S (glue X a w), ?_, ?_, ?_⟩
  · intro r w w' h
    show e r (splitW X w).1 = e r (splitW X w').1
    rw [rowsDep_splitW_side X h]
  · intro r w w' h
    exact rowsDep_glue_sum X e S r h
  · intro w
    rfl

end GwExponent.Algebra
