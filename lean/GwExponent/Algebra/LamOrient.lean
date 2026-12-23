-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamDefs

/-!
# Orientation and ordering of a non-crossing cut family (package `LamOrient`, part Lam)

Statements.
* `cutRankLE_compl`: `CutRankLE Aᶜ R T ↔ CutRankLE A R T` (swap the factors; `compl_compl`).
* `orient`: `orient c₀ A = if c₀ ∈ A then Aᶜ else A` (the side not containing `c₀`) is either `A` or `Aᶜ`
  (`orient_eq`), and `c₀ ∉ orient c₀ A`.
* `laminar_of_not_crosses`: if `¬ Crosses A B` then `orient c₀ A ⊆ orient c₀ B ∨ orient c₀ B ⊆ orient c₀ A ∨
  Disjoint (orient c₀ A) (orient c₀ B)` (QCANCEL Thm L proof, "Orientation").
* `exists_nestOrdered`: for a pairwise non-crossing family `A : Fin K → Finset κ` there is a permutation `σ` with
  `NestOrdered (fun i => orient c₀ (A (σ i)))`.

Proof plan.
* `cutRankLE_compl`: `⟨u, v, hu, hv, h⟩ ↦ ⟨v, u, hv', hu', by simpa [mul_comm]⟩`, with `RowsDep (Aᶜᶜ) = RowsDep A`
  (`compl_compl`); both directions.
* `laminar_of_not_crosses`: put `X = orient c₀ A`, `Y = orient c₀ B`. `Crosses` is invariant under complementing either
  argument (the four intersections are permuted; `compl_compl`), so `¬ Crosses X Y`. `c₀ ∈ Xᶜ ∩ Yᶜ`, so one of `X ∩ Y`,
  `X ∩ Yᶜ`, `Xᶜ ∩ Y` is empty (`Finset.not_nonempty_iff_eq_empty`): disjoint (`Finset.disjoint_iff_inter_eq_empty`),
  `X ⊆ Y` (`Finset.inter_compl` style: `X ∩ Yᶜ = ∅ → X ⊆ Y`, `Finset.subset_iff`, `Finset.mem_compl`), or `Y ⊆ X`.
* `exists_nestOrdered`: `σ := Tuple.sort (fun k => (orient c₀ (A k)).card)`, monotone by `Tuple.monotone_sort`. For
  `i < j`: `|X_{σ i}| ≤ |X_{σ j}|`; by `laminar_of_not_crosses` either `X_{σ i} ⊆ X_{σ j}`, or disjoint, or
  `X_{σ j} ⊆ X_{σ i}` and then equality by cardinality (`Finset.eq_of_subset_of_card_le`), so `⊆` again.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- Complementing the cut `A` on one side of `CutRankLE` (swap the two factors). -/
private theorem cutRankLE_of_compl (A : Finset κ) (R : ℕ) (T : (κ → ι) → ℝ)
    (h : CutRankLE Aᶜ R T) : CutRankLE A R T := by
  obtain ⟨u, v, hu, hv, hT⟩ := h
  have hv' : ∀ r, RowsDep A (v r) := fun r => by simpa only [compl_compl] using hv r
  refine ⟨v, u, hv', hu, fun w => ?_⟩
  rw [hT w]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
theorem cutRankLE_compl (A : Finset κ) (R : ℕ) (T : (κ → ι) → ℝ) :
    CutRankLE Aᶜ R T ↔ CutRankLE A R T := by
  constructor
  · exact cutRankLE_of_compl A R T
  · intro h
    apply cutRankLE_of_compl Aᶜ R T
    rwa [compl_compl]

theorem orient_eq (c₀ : κ) (A : Finset κ) : orient c₀ A = A ∨ orient c₀ A = Aᶜ := by
  unfold orient
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem not_mem_orient (c₀ : κ) (A : Finset κ) : c₀ ∉ orient c₀ A := by
  unfold orient
  split_ifs with h
  · simpa using h
  · exact h

/-- Complementing the first argument of `Crosses` preserves it. -/
private theorem crosses_compl_left {A B : Finset κ} : Crosses Aᶜ B ↔ Crosses A B := by
  unfold Crosses
  simp only [compl_compl]
  tauto

/-- Complementing the second argument of `Crosses` preserves it. -/
private theorem crosses_compl_right {A B : Finset κ} : Crosses A Bᶜ ↔ Crosses A B := by
  unfold Crosses
  simp only [compl_compl]
  tauto

/-- Two sets that avoid `c₀` and do not cross are nested or disjoint. -/
private theorem laminar_aux {X Y : Finset κ} {c₀ : κ} (hX : c₀ ∉ X) (hY : c₀ ∉ Y)
    (h : ¬ Crosses X Y) : X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := by
  have hc : (Xᶜ ∩ Yᶜ).Nonempty := ⟨c₀, Finset.mem_inter.2 ⟨Finset.mem_compl.2 hX, Finset.mem_compl.2 hY⟩⟩
  by_cases h1 : (X ∩ Y).Nonempty
  swap
  · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 h1)))
  by_cases h2 : (X ∩ Yᶜ).Nonempty
  swap
  · refine Or.inl fun x hx => ?_
    by_contra hxY
    exact h2 ⟨x, Finset.mem_inter.2 ⟨hx, Finset.mem_compl.2 hxY⟩⟩
  by_cases h3 : (Xᶜ ∩ Y).Nonempty
  swap
  · refine Or.inr (Or.inl fun y hy => ?_)
    by_contra hyX
    exact h3 ⟨y, Finset.mem_inter.2 ⟨Finset.mem_compl.2 hyX, hy⟩⟩
  exact absurd (show Crosses X Y from ⟨h1, h2, h3, hc⟩) h

theorem laminar_of_not_crosses (c₀ : κ) {A B : Finset κ} (h : ¬ Crosses A B) :
    orient c₀ A ⊆ orient c₀ B ∨ orient c₀ B ⊆ orient c₀ A ∨ Disjoint (orient c₀ A) (orient c₀ B) := by
  have hnc : ¬ Crosses (orient c₀ A) (orient c₀ B) := by
    rcases orient_eq c₀ A with hX | hX <;> rcases orient_eq c₀ B with hY | hY <;> rw [hX, hY]
    · exact h
    · exact fun hc => h (crosses_compl_right.mp hc)
    · exact fun hc => h (crosses_compl_left.mp hc)
    · exact fun hc => h (crosses_compl_left.mp (crosses_compl_right.mp hc))
  exact laminar_aux (not_mem_orient c₀ A) (not_mem_orient c₀ B) hnc

theorem exists_nestOrdered (c₀ : κ) {K : ℕ} (A : Fin K → Finset κ)
    (hnc : ∀ k l, ¬ Crosses (A k) (A l)) :
    ∃ σ : Equiv.Perm (Fin K), NestOrdered (fun i => orient c₀ (A (σ i))) := by
  set f : Fin K → ℕ := fun k => (orient c₀ (A k)).card with hf
  refine ⟨Tuple.sort f, fun k l hkl => ?_⟩
  have hcard : f (Tuple.sort f k) ≤ f (Tuple.sort f l) :=
    Tuple.monotone_sort f (le_of_lt hkl)
  rcases laminar_of_not_crosses c₀ (hnc (Tuple.sort f k) (Tuple.sort f l)) with h | h | h
  · exact Or.inl h
  · -- the later side is contained in the earlier one; equal cardinalities force equality
    have heq := Finset.eq_of_subset_of_card_le h hcard
    exact Or.inl heq.symm.subset
  · exact Or.inr h

end GwExponent.Algebra
