-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarDefs

/-!
# Dbar: permutation graphs and the coefficients of `det_j`

Source: MSR.md sect. 3 (matching-full polynomials: every monomial of `det_j` is a perfect matching
`{(σ i, i)}` and every `σ` has coefficient `sign σ`).

Statements.
* `mem_dbarGraph`: `l ∈ dbarGraph σ ↔ l.1 = σ l.2`.
* `dbarGraph_card`: `|dbarGraph σ| = j`.
* `dbarGraph_injective`: distinct permutations have distinct graphs.
* `detCoef_graph`: `detCoef (dbarGraph σ) = sign σ`.
* `detCoef_eq_zero`: `detCoef M = 0` if `M` is no permutation graph.

Proof plan (about 60 lines).
* `mem_dbarGraph`: `simp [dbarGraph, Finset.mem_image]`, `eq_comm`, `Prod.ext_iff`.
* `dbarGraph_card`: `Finset.card_image_of_injective` (`i ↦ (σ i, i)` is injective by the second coordinate),
  `Finset.card_univ`, `Fintype.card_fin`.
* `dbarGraph_injective`: `Equiv.ext`; `(σ i, i) ∈ dbarGraph σ = dbarGraph τ`, then `mem_dbarGraph`.
* `detCoef_graph`: `Finset.sum_eq_single σ` (other terms vanish by `dbarGraph_injective`), `if_pos rfl`.
* `detCoef_eq_zero`: `Finset.sum_eq_zero`, `if_neg (h σ)`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem mem_dbarGraph (σ : Equiv.Perm (Fin j)) (l : DLet j) : l ∈ dbarGraph σ ↔ l.1 = σ l.2 := by
  unfold dbarGraph
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro h
    exact ⟨l.2, Prod.ext h.symm rfl⟩

theorem dbarGraph_card (σ : Equiv.Perm (Fin j)) : (dbarGraph σ).card = j := by
  unfold dbarGraph
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
  simp

theorem dbarGraph_injective : Function.Injective (dbarGraph (j := j)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi : (σ i, i) ∈ dbarGraph σ := (mem_dbarGraph σ _).2 rfl
  rw [h, mem_dbarGraph] at hi
  exact hi

theorem detCoef_graph (σ : Equiv.Perm (Fin j)) :
    detCoef (dbarGraph σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  unfold detCoef
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne
    exact if_neg (fun h => hne (dbarGraph_injective h))
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem detCoef_eq_zero (M : Finset (DLet j)) (h : ∀ σ : Equiv.Perm (Fin j), dbarGraph σ ≠ M) :
    detCoef M = 0 := by
  unfold detCoef
  exact Finset.sum_eq_zero (fun σ _ => if_neg (h σ))

end GwExponent.Algebra
