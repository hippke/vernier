-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdDefs

/-!
# Cjd: re-indexing sums over (rest set, crossing set) as sums over permutations (CONJD (P3), (P4))

Statement (`cjd_unfold`): if the crossing set of every permutation graph lies inside it (`hsub`), then for every
size `k ≤ j` and every `F`,
`∑_{D : |D| = j-k} ∑_α [α ∩ D = ∅, |α ∪ D| = j, cr(α ∪ D) = α] F α D · P(α ∪ D)
   = ∑_{σ : |cr(graph σ)| = k} c σ · F (cr(graph σ)) (graph σ \ cr(graph σ))`,
with `P = cjdPoly c`, `cr = cjdCr nx κ`. (A pair `(α, D)` contributes only if `α ∪ D` is a permutation graph, and
then `α = cr(α ∪ D)` and `D = (α ∪ D) \ α`: the pair is determined by `σ`, (P3)-(P4).)

Proof plan (about 120 lines).
* Expand `cjdPoly c (α ∪ D) = ∑_σ [graph σ = α ∪ D] c σ` (`Finset.mul_sum`, `ite_mul`), move `∑_σ` outside
  (`Finset.sum_comm` twice). For fixed `σ` the inner double sum over `(D, α)` has at most one nonzero term:
  `α = cr(graph σ)`, `D = graph σ \ α` (`Finset.sum_eq_single`, twice; in the "other terms" cases use
  `graph σ = α ∪ D`, disjointness: `D = (α ∪ D) \ α` by `Finset.union_sdiff_cancel_left`).
* The surviving term is present iff `|D| = j - k` iff `|cr(graph σ)| = k` (`card_sdiff`, `hsub σ`, `dbarGraph_card`,
  `hk`, `omega`); conditions hold: `disjoint_sdiff`, `union_sdiff_of_subset (hsub σ)`, `dbarGraph_card`.
* Finish with `Finset.sum_filter` (`if |cr| = k then … else 0`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_unfold (nx : Finset (DLet j) → Finset (DLet j)) (κ : ℕ)
    (hsub : ∀ σ : Equiv.Perm (Fin j), cjdCr nx κ (dbarGraph σ) ⊆ dbarGraph σ)
    (c : Equiv.Perm (Fin j) → ℝ) (k : ℕ) (hk : k ≤ j)
    (F : Finset (DLet j) → Finset (DLet j) → ℝ) :
    ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k), ∑ α : Finset (DLet j),
        (if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
          then F α D * cjdPoly c (α ∪ D) else 0)
      = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (cjdCr nx κ (dbarGraph σ)).card = k),
          c σ * F (cjdCr nx κ (dbarGraph σ)) (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)) := by
  -- (a) expand the polynomial: each (D, α)-term is a sum over the permutations σ with graph σ = α ∪ D
  have hexp : ∀ (D α : Finset (DLet j)),
      (if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
        then F α D * cjdPoly c (α ∪ D) else 0)
        = ∑ σ : Equiv.Perm (Fin j), if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α ∧
            dbarGraph σ = α ∪ D then c σ * F α D else 0 := by
    intro D α
    by_cases h : Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α
    · rw [if_pos h]
      unfold cjdPoly
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hg : dbarGraph σ = α ∪ D
      · rw [if_pos hg, if_pos ⟨h.1, h.2.1, h.2.2, hg⟩]; ring
      · rw [if_neg hg, if_neg (fun h' => hg h'.2.2.2), mul_zero]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      rw [if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
  -- (b) for a fixed σ, only the pair (D, α) = (M \ cr, cr) survives, with M = graph σ and cr = cjdCr M
  have hsum : ∀ σ : Equiv.Perm (Fin j),
      ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k), ∑ α : Finset (DLet j),
        (if Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α ∧ dbarGraph σ = α ∪ D
          then c σ * F α D else 0)
      = if (cjdCr nx κ (dbarGraph σ)).card = k then
          c σ * F (cjdCr nx κ (dbarGraph σ)) (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)) else 0 := by
    intro σ
    -- a contributing pair is forced to be (M \ cr, cr)
    have key : ∀ (D α : Finset (DLet j)),
        (Disjoint α D ∧ (α ∪ D).card = j ∧ cjdCr nx κ (α ∪ D) = α ∧ dbarGraph σ = α ∪ D) →
          α = cjdCr nx κ (dbarGraph σ) ∧ D = dbarGraph σ \ cjdCr nx κ (dbarGraph σ) := by
      rintro D α ⟨hd, -, hcr, hg⟩
      have hα : α = cjdCr nx κ (dbarGraph σ) := by rw [hg]; exact hcr.symm
      have hD : D = dbarGraph σ \ α := by rw [hg, Finset.union_sdiff_cancel_left hd]
      exact ⟨hα, by rw [hD, hα]⟩
    have hU : cjdCr nx κ (dbarGraph σ) ∪ (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)) = dbarGraph σ :=
      Finset.union_sdiff_of_subset (hsub σ)
    have hcardD : (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)).card
        = j - (cjdCr nx κ (dbarGraph σ)).card := by
      rw [Finset.card_sdiff_of_subset (hsub σ), dbarGraph_card]
    have hcrle : (cjdCr nx κ (dbarGraph σ)).card ≤ j := by
      have := Finset.card_le_card (hsub σ)
      rw [dbarGraph_card] at this
      exact this
    by_cases hk' : (cjdCr nx κ (dbarGraph σ)).card = k
    · rw [if_pos hk']
      have hmem : dbarGraph σ \ cjdCr nx κ (dbarGraph σ) ∈ univ.filter
          (fun D : Finset (DLet j) => D.card = j - k) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hcardD, hk']⟩
      have hothers : ∀ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
          D ≠ dbarGraph σ \ cjdCr nx κ (dbarGraph σ) →
          ∑ α : Finset (DLet j), (if Disjoint α D ∧ (α ∪ D).card = j ∧
            cjdCr nx κ (α ∪ D) = α ∧ dbarGraph σ = α ∪ D then c σ * F α D else 0) = 0 := by
        intro D _ hne
        apply Finset.sum_eq_zero
        intro α _
        rw [if_neg (fun h => hne (key D α h).2)]
      have hinner : ∑ α : Finset (DLet j), (if Disjoint α (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))
          ∧ (α ∪ (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))).card = j
          ∧ cjdCr nx κ (α ∪ (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))) = α
          ∧ dbarGraph σ = α ∪ (dbarGraph σ \ cjdCr nx κ (dbarGraph σ))
          then c σ * F α (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)) else 0)
          = c σ * F (cjdCr nx κ (dbarGraph σ)) (dbarGraph σ \ cjdCr nx κ (dbarGraph σ)) := by
        rw [Finset.sum_eq_single_of_mem (cjdCr nx κ (dbarGraph σ)) (Finset.mem_univ _)]
        · exact if_pos ⟨disjoint_sdiff, by rw [hU, dbarGraph_card], by rw [hU], hU.symm⟩
        · intro α _ hα
          exact if_neg (fun h => hα (key _ α h).1)
      rw [Finset.sum_eq_single_of_mem _ hmem hothers, hinner]
    · rw [if_neg hk']
      apply Finset.sum_eq_zero
      intro D hD
      apply Finset.sum_eq_zero
      intro α _
      rw [if_neg]
      intro h
      obtain ⟨-, hDeq⟩ := key D α h
      have h3 := (Finset.mem_filter.1 hD).2
      rw [hDeq, hcardD] at h3
      omega
  rw [Finset.sum_congr rfl (fun D _ => Finset.sum_congr rfl (fun α _ => hexp D α))]
  -- (c) assemble: swap the sums so that σ is outermost, then filter
  rw [Finset.sum_congr rfl (fun D _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin j)))) => hsum σ)]
  rw [Finset.sum_filter]

end GwExponent.Algebra
