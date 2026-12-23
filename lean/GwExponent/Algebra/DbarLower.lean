-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarSupp
import GwExponent.Algebra.DbarBlockC

/-!
# Dbar: grading lower bound for the flattening rank of `det_j`, every bipartition

Statement (`dbarBlocks_card_le_rank`): for EVERY set of letters `A`, the coefficient matrix of `det_j` across
`(A, Aᶜ)` has rank at least the number of distinct weights `(rows, columns)` of the parts `graph σ ∩ A`.
(MSR Lemma 3.1 (a) for one bipartition: nonzero homogeneous vectors of distinct weights are independent.)
No balance condition is needed for this form; note that the number of weights can be `1`
(e.g. `A = univ`), so no unconditional exponential bound holds for arbitrary bipartitions.

Proof plan (about 100 lines).
* For `β ∈ dbarBlocks A` choose `σ β` with `dbarBlock (graph (σ β) ∩ A) = β` (`Finset.mem_image`, `choose`);
  put `S β = graph (σ β) ∩ A`, `T β = graph (σ β) \ A`.
* Key fact: `dbarFlat A (S β) (T β') ≠ 0 → β = β'`. By `dbarFlat_ne_zero` there is `ρ` with `S β = graph ρ ∩ A`,
  `T β' = graph ρ \ A`; by `dbarBlock_sdiff` (for `ρ` and for `σ β'`) the weight of `T β'` is the complement of
  both `β` and `β'`; complements in `Finset (Fin j)` are injective (`Finset.sdiff_sdiff_eq_self` /
  `compl_injective` after `Finset.compl_eq_univ_sdiff`), so `β = β'`.
* The rows `fun β : dbarBlocks A => dbarFlat A (S β)` are linearly independent (`linearIndependent_iff'`;
  apply the relation at column `T β`: only the `β` term survives, with value `c β * sign (σ β) ≠ 0`,
  `dbarFlat_graph`, `Int.cast` of a unit is `±1 ≠ 0`, `Int.units_eq_one_or`).
* `Matrix.rank_eq_finrank_span_row`; the span of these rows is `≤` the span of all rows (`Submodule.span_mono`,
  `Set.range_comp_subset_range`), `Submodule.finrank_mono`; `finrank_span_eq_card` (linear independence) and
  `Fintype.card_coe`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- Every weight `β ∈ dbarBlocks A` is realised by a permutation `σ β`: `dbarBlock (graph (σ β) ∩ A) = β`. -/
private theorem exists_perm_of_mem_dbarBlocks (A : Finset (DLet j)) (β : dbarBlocks A) :
    ∃ σ : Equiv.Perm (Fin j), dbarBlock (dbarGraph σ ∩ A) = β.1 := by
  have h := β.2
  unfold dbarBlocks at h
  obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
  exact ⟨σ, hσ⟩

/-- Off-diagonal vanishing: if the flattening entry `(S β, T β')` is nonzero, the weights `β` and `β'` agree.
The row set of `T β'` is the complement of both weights (`dbarBlock_sdiff`), and complementation is injective. -/
private theorem dbarFlat_chosen_ne_zero_imp {A : Finset (DLet j)} {σ : dbarBlocks A → Equiv.Perm (Fin j)}
    (hσ : ∀ β, dbarBlock (dbarGraph (σ β) ∩ A) = β.1) (β β' : dbarBlocks A)
    (h : dbarFlat A (dbarGraph (σ β) ∩ A) (dbarGraph (σ β') \ A) ≠ 0) : β = β' := by
  obtain ⟨ρ, hS, hT⟩ := dbarFlat_ne_zero A _ _ h
  have h1 : dbarBlock (dbarGraph ρ \ A) = (univ \ β.1.1, univ \ β.1.2) := by
    rw [dbarBlock_sdiff, ← hS, hσ β]
  have h2 : dbarBlock (dbarGraph ρ \ A) = (univ \ β'.1.1, univ \ β'.1.2) := by
    rw [← hT, dbarBlock_sdiff, hσ β']
  have h3 : univ \ β.1.1 = univ \ β'.1.1 := congrArg Prod.fst (h1.symm.trans h2)
  have h4 : univ \ β.1.2 = univ \ β'.1.2 := congrArg Prod.snd (h1.symm.trans h2)
  have e1 : β.1.1 = β'.1.1 := by
    have := congrArg (fun X => univ \ X) h3
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  have e2 : β.1.2 = β'.1.2 := by
    have := congrArg (fun X => univ \ X) h4
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  exact Subtype.ext (Prod.ext e1 e2)

theorem dbarBlocks_card_le_rank (A : Finset (DLet j)) :
    (dbarBlocks A).card ≤ (dbarFlat A).rank := by
  choose σ hσ using exists_perm_of_mem_dbarBlocks A
  -- the rows indexed by the weights are linearly independent
  have hli : LinearIndependent ℚ
      (fun β : dbarBlocks A => fun T : Finset (DLet j) => dbarFlat A (dbarGraph (σ β) ∩ A) T) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg β
    have hT := congrFun hg (dbarGraph (σ β) \ A)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hT
    rw [Finset.sum_eq_single β] at hT
    · have hval : dbarFlat A (dbarGraph (σ β) ∩ A) (dbarGraph (σ β) \ A) ≠ 0 := by
        rw [dbarFlat_graph]
        exact Int.cast_ne_zero.mpr (Units.ne_zero _)
      exact (mul_eq_zero.mp hT).resolve_right hval
    · intro β' _ hne
      have hz : dbarFlat A (dbarGraph (σ β') ∩ A) (dbarGraph (σ β) \ A) = 0 := by
        by_contra hc
        exact hne (dbarFlat_chosen_ne_zero_imp hσ β' β hc)
      simp [hz]
    · intro h
      exact absurd (Finset.mem_univ β) h
  -- the span of these rows lies in the row space of `dbarFlat A`
  have hsub : Set.range
      (fun β : dbarBlocks A => fun T : Finset (DLet j) => dbarFlat A (dbarGraph (σ β) ∩ A) T) ⊆
      Set.range (dbarFlat A).row := by
    rintro _ ⟨β, rfl⟩
    exact ⟨dbarGraph (σ β) ∩ A, rfl⟩
  have hc := finrank_span_eq_card hli
  rw [Fintype.card_coe] at hc
  rw [← Matrix.finrank_span_range_row (dbarFlat A), ← hc]
  exact Submodule.finrank_mono (Submodule.span_mono hsub)

end GwExponent.Algebra
