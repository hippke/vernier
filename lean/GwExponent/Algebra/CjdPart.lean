-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdUnfold

/-!
# Cjd: the correlation splits over crossing sizes and rest sets (CONJD Thm C, step 1)

Statement (`cjd_part`): if crossing sets lie inside the graphs and all crossing sizes lie in `Wn` (`Wn` of sizes
`≤ j`), then `∑_σ c σ Q(graph σ) = ∑_{k ∈ Wn} ∑_{D : |D| = j-k} (cjdExt D Q) ⬝ᵥ (cjdExt D (cjdPoly c))`.
(CONJD: `<Q, P> = ∑_t w_t <c_t(Q), c_t(P)>`, with `w = 1`.)

Proof plan (about 60 lines).
* Per `k ∈ Wn`: unfold `dotProduct`, `cjdExt`; `(if p then a else 0) * (if p then b else 0) = if p then a * b else 0`
  (`ite_mul`, `mul_ite`, `ite_self`/`by split_ifs`); this is the LHS of `cjd_unfold … k (hWj k hk) (fun α D => Q (α ∪ D))`.
  Its RHS has `Q (cr ∪ (graph σ \ cr)) = Q (graph σ)` (`Finset.union_sdiff_of_subset (hsub σ)`).
* `∑_{k ∈ Wn} ∑_{σ : |cr| = k} = ∑_σ` by `Finset.sum_fiberwise_of_maps_to` (maps-to from `hW`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_part (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ)
    (hsub : ∀ σ : Equiv.Perm (Fin j), cjdCr nx κ (dbarGraph σ) ⊆ dbarGraph σ)
    (Wn : Finset ℕ) (hW : ∀ σ : Equiv.Perm (Fin j), (cjdCr nx κ (dbarGraph σ)).card ∈ Wn)
    (hWj : ∀ k ∈ Wn, k ≤ j) (Q : Finset (DLet j) → ℝ) (c : Equiv.Perm (Fin j) → ℝ) :
    ∑ σ : Equiv.Perm (Fin j), c σ * Q (dbarGraph σ)
      = ∑ k ∈ Wn, ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
          cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D (cjdPoly c) := by
  classical
  -- per size k: the extraction dot product is the re-indexed sum over the permutations of that size
  have hstep : ∀ k ∈ Wn, ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
      cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D (cjdPoly c)
      = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card = k),
          c σ * Q (dbarGraph σ) := by
    intro k hk
    have h1 : ∀ D : Finset (DLet j), cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D (cjdPoly c)
        = ∑ α : Finset (DLet j), (if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
            then Q (α ∪ D) * cjdPoly c (α ∪ D) else 0) := by
      intro D
      unfold dotProduct cjdExt
      apply Finset.sum_congr rfl
      intro α _
      by_cases h : Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h, zero_mul]
    rw [Finset.sum_congr rfl (fun D _ => h1 D)]
    have hu := cjd_unfold nx κ hsub c k (hWj k hk) (fun α D => Q (α ∪ D))
    rw [hu]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Finset.union_sdiff_of_subset (hsub σ)]
  rw [Finset.sum_congr rfl hstep]
  exact (Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card)
    (fun σ _ => hW σ) _).symm

end GwExponent.Algebra
