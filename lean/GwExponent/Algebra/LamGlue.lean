-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamDefs

/-!
# Gluing words along a cut; linearity of `projX` (package `LamGlue`, part Lam)

Statements.
* `glue_of_mem`, `glue_of_not_mem`: the rows of `glue X a w` (`a` on `X`, `w` off `X`);
* `splitW_glue`: `splitW X (glue X a w) = (a, (splitW X w).2)`; `glue_glue`: `glue X a (glue X a' w) = glue X a w`;
  `glue_split`: `glue X (splitW X w).1 w = w`;
* `glue_eq_of_agree`: if `w, w'` agree off `X` then `glue X a w = glue X a w'`;
* `projX_add`, `projX_sub`, `projX_sum` (linearity in `S`).

Proof plan. Unfold `glue`, `splitW` (`Equiv.piEquivPiSubtypeProd`, `Equiv.piEquivPiSubtypeProd_symm_apply`,
`Equiv.piEquivPiSubtypeProd_apply`); `dif_pos`/`dif_neg`; `Prod.ext`; `funext`. (Copy the private
`splitW_symm_of_mem`/`_of_not_mem` of `CutSplit.lean`, two lines each.) Linearity: unfold `projX`, `Pi.add_apply`,
`mul_add`, `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_comm`; `projX_sum` by `Finset.induction_on`
from `projX_add` and `projX X e 0 = 0` (`simp [projX]`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem glue_of_mem (X : Finset κ) (a : SideA X → ι) (w : κ → ι) (c : κ) (hc : c ∈ X) :
    glue X a w c = a ⟨c, hc⟩ := by
  simp [glue, splitW, hc]

theorem glue_of_not_mem (X : Finset κ) (a : SideA X → ι) (w : κ → ι) (c : κ) (hc : c ∉ X) :
    glue X a w c = w c := by
  simp [glue, splitW, hc]

theorem splitW_glue (X : Finset κ) (a : SideA X → ι) (w : κ → ι) :
    splitW X (glue X a w) = (a, (splitW X w).2) := by
  unfold glue
  exact (splitW X).apply_symm_apply _

theorem glue_glue (X : Finset κ) (a a' : SideA X → ι) (w : κ → ι) :
    glue X a (glue X a' w) = glue X a w := by
  show (splitW X).symm (a, (splitW X (glue X a' w)).2) = (splitW X).symm (a, (splitW X w).2)
  rw [splitW_glue]

theorem glue_split (X : Finset κ) (w : κ → ι) : glue X (splitW X w).1 w = w := by
  unfold glue
  rw [Prod.mk.eta]
  exact (splitW X).symm_apply_apply w

theorem glue_eq_of_agree (X : Finset κ) (a : SideA X → ι) {w w' : κ → ι}
    (h : ∀ c, c ∉ X → w c = w' c) : glue X a w = glue X a w' := by
  have hB : (splitW X w).2 = (splitW X w').2 := by
    funext b
    simp only [splitW, Equiv.piEquivPiSubtypeProd_apply]
    exact h b.1 b.2
  unfold glue
  rw [hB]

theorem projX_add (X : Finset κ) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ) (S S' : (κ → ι) → ℝ) :
    projX X e (S + S') = projX X e S + projX X e S' := by
  unfold projX
  funext w
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem projX_sub (X : Finset κ) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ) (S S' : (κ → ι) → ℝ) :
    projX X e (S - S') = projX X e S - projX X e S' := by
  unfold projX
  funext w
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem projX_sum (X : Finset κ) {R : ℕ} (e : Fin R → (SideA X → ι) → ℝ) {K : ℕ}
    (S : Fin K → (κ → ι) → ℝ) : projX X e (∑ k, S k) = ∑ k, projX X e (S k) := by
  have hzero : projX X e 0 = 0 := by
    funext w
    simp [projX]
  have key : ∀ s : Finset (Fin K), projX X e (∑ k ∈ s, S k) = ∑ k ∈ s, projX X e (S k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, projX_add, ih]
  exact key Finset.univ

end GwExponent.Algebra
