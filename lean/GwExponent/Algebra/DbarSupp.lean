-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Dbar: support of the flattening

Statements.
* `dbarFlat_ne_zero`: a nonzero entry `(S, T)` of `dbarFlat A` comes from a permutation:
  `S = graph σ ∩ A`, `T = graph σ \ A`.
* `dbarFlat_graph`: the entry at `(graph σ ∩ A, graph σ \ A)` is `sign σ`.

Proof plan (about 50 lines).
* `dbarFlat_ne_zero`: unfold `dbarFlat`; the `if` is true, so `S ⊆ A`, `T ⊆ univ \ A`, and `detCoef (S ∪ T) ≠ 0`;
  by `detCoef_eq_zero` (contrapositive, `not_forall`, `not_not`) there is `σ` with `dbarGraph σ = S ∪ T`.
  Then `S = (S ∪ T) ∩ A` and `T = (S ∪ T) \ A` from the subset facts (`Finset.ext`, `mem_inter`, `mem_sdiff`,
  `mem_union`; `T ⊆ univ \ A` gives `x ∈ T → x ∉ A`).
* `dbarFlat_graph`: `if_pos` with `inter_subset_right` and `sdiff_subset_sdiff (subset_univ _) le_rfl`;
  `(G ∩ A) ∪ (G \ A) = G` (`Finset.inter_union_sdiff` or `ext` + `tauto`); `detCoef_graph`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- A nonzero entry of `dbarFlat A` has `S ⊆ A` and `T ⊆ Aᶜ`, so `S ∪ T` is the graph of some
permutation (otherwise `detCoef (S ∪ T) = 0`); the two sides then split that graph along `A`. -/
theorem dbarFlat_ne_zero (A S T : Finset (DLet j)) (h : dbarFlat A S T ≠ 0) :
    ∃ σ : Equiv.Perm (Fin j), S = dbarGraph σ ∩ A ∧ T = dbarGraph σ \ A := by
  unfold dbarFlat at h
  by_cases hc : S ⊆ A ∧ T ⊆ univ \ A
  · rw [if_pos hc] at h
    have hd : detCoef (S ∪ T) ≠ 0 := fun h0 => h (by rw [h0]; simp)
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin j), dbarGraph σ = S ∪ T := by
      by_contra hne
      push_neg at hne
      exact hd (detCoef_eq_zero _ hne)
    refine ⟨σ, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        rw [hσ, mem_inter]
        exact ⟨mem_union_left _ hx, hc.1 hx⟩
      · intro hx
        rw [mem_inter, hσ] at hx
        rcases mem_union.1 hx.1 with h1 | h1
        · exact h1
        · exact absurd hx.2 (mem_sdiff.1 (hc.2 h1)).2
    · ext x
      constructor
      · intro hx
        rw [hσ, mem_sdiff]
        exact ⟨mem_union_right _ hx, (mem_sdiff.1 (hc.2 hx)).2⟩
      · intro hx
        rw [mem_sdiff, hσ] at hx
        rcases mem_union.1 hx.1 with h1 | h1
        · exact absurd (hc.1 h1) hx.2
        · exact h1
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- The entry at `(graph σ ∩ A, graph σ \ A)` is `sign σ`: the two letter sets union to `graph σ`,
and the flattening condition holds because `graph σ ∩ A ⊆ A` and `graph σ \ A ⊆ Aᶜ`. -/
theorem dbarFlat_graph (A : Finset (DLet j)) (σ : Equiv.Perm (Fin j)) :
    dbarFlat A (dbarGraph σ ∩ A) (dbarGraph σ \ A) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) := by
  have hcond : dbarGraph σ ∩ A ⊆ A ∧ dbarGraph σ \ A ⊆ univ \ A :=
    ⟨Finset.inter_subset_right, fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩⟩
  have hu : (dbarGraph σ ∩ A) ∪ (dbarGraph σ \ A) = dbarGraph σ := by
    ext x
    constructor
    · intro hx
      rcases mem_union.1 hx with h1 | h1
      · exact (mem_inter.1 h1).1
      · exact (mem_sdiff.1 h1).1
    · intro hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.2 ⟨hx, hxA⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxA⟩)
  unfold dbarFlat
  rw [if_pos hcond, hu, detCoef_graph]

end GwExponent.Algebra
