-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs

/-!
# Every letter set lies in exactly one listed class (package `SrPartition`)

Source: BLOCKSYS.md sect. 2, Thm 2 (B1): `∑_π D_π = projection onto distinct-letter tuples`, i.e. the classes
listed in `SplitSys` (case 1: `f ∈ [b, b+6]`, child `k - f`; case 2: `f < b`, `k1 ∈ [8, k - f - 8]`) partition the
admissible data of size `k`.

Statement. If `δ M` is admissible (`SrAdm b M (δ M)`) and `|M| = k`, then
`∑_{f ∈ [b, b+6]} [SrClass δ M f (k - f) 0] + ∑_{f < b} ∑_{k1 ∈ [8, k - f - 8]} [SrClass δ M f k1 (k - f - k1)] = 1`.

Proof plan. `obtain ⟨hP, hcase⟩ := hM`; sizes: `card_union_of_disjoint` twice and `hP.2.2.2` give
`|F| + (|A| + |B|) = k`. Case 1 (`B = ∅`, `b ≤ |F| ≤ b + 6`): the first sum has the single nonzero term `f = |F|`
(`Finset.sum_ite_eq'`-type: rewrite the condition as `f = |F|` using `|A| = k - |F|`, `|B| = 0`); every
case-2 term vanishes since `SrClass` would force `|F| = f < b`. Case 2 (`|F| < b`, `|A|, |B| ≥ 8`): all case-1
terms vanish (`|F| = f ≥ b` impossible); in the double sum exactly `(f, k1) = (|F|, |A|)` survives, and it lies in
the index set (`|A| ≤ k - |F| - 8` because `|B| ≥ 8`). Use `Finset.sum_eq_single` (twice for the double sum) and
`omega` for the index arithmetic.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- On a partition of `M`, the class predicate `SrClass δ M f k1 k2` is the equality of the three part sizes. -/
private lemma srClass_iff_card (δ : Finset ι → SrDatum ι) {M : Finset ι} (hP : SrPart M (δ M))
    (f k1 k2 : ℕ) :
    SrClass δ M f k1 k2 ↔ f = (δ M).F.card ∧ k1 = (δ M).A.card ∧ k2 = (δ M).B.card := by
  unfold SrClass
  exact ⟨fun h => ⟨h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩,
    fun h => ⟨hP, h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩

omit [Fintype ι] in
/-- The three parts of a partition of an `M` with `|M| = k` have sizes summing to `k`. -/
private lemma srPart_card_sum {M : Finset ι} {d : SrDatum ι} {k : ℕ} (hP : SrPart M d) (hMk : M.card = k) :
    d.F.card + (d.A.card + d.B.card) = k := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have e1 : (d.F ∪ d.A ∪ d.B).card = (d.F ∪ d.A).card + d.B.card :=
    card_union_of_disjoint (disjoint_union_left.mpr ⟨h2, h3⟩)
  have e2 : (d.F ∪ d.A).card = d.F.card + d.A.card := card_union_of_disjoint h1
  rw [h4, hMk] at e1
  omega

open Classical in
theorem srClass_partition (δ : Finset ι → SrDatum ι) {b k : ℕ} {M : Finset ι} (hMk : M.card = k)
    (hM : SrAdm b M (δ M)) :
    (∑ f ∈ Icc b (b + 6), (if SrClass δ M f (k - f) 0 then (1 : ℝ) else 0)) +
      ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        (if SrClass δ M f k1 (k - f - k1) then (1 : ℝ) else 0) = 1 := by
  obtain ⟨hP, hcase⟩ := hM
  have hsz := srPart_card_sum hP hMk
  rcases hcase with ⟨hB0, hb1, hb2⟩ | ⟨hF, hA8, hB8⟩
  · -- case 1: `B = ∅`, `|F| ∈ [b, b + 6]`
    have hB0c : (δ M).B.card = 0 := by rw [hB0, Finset.card_empty]
    have T1 : (∑ f ∈ Icc b (b + 6), (if SrClass δ M f (k - f) 0 then (1 : ℝ) else 0)) = 1 := by
      rw [Finset.sum_eq_single (δ M).F.card]
      · exact if_pos ((srClass_iff_card δ hP (δ M).F.card (k - (δ M).F.card) 0).mpr
          ⟨rfl, by omega, by omega⟩)
      · intro f _ hne
        exact if_neg fun h => hne ((srClass_iff_card δ hP f (k - f) 0).mp h).1
      · intro h
        exact absurd (Finset.mem_Icc.mpr ⟨hb1, by omega⟩) h
    have T2 : (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        (if SrClass δ M f k1 (k - f - k1) then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun k1 _ => if_neg fun h => ?_
      have h1 := ((srClass_iff_card δ hP f k1 (k - f - k1)).mp h).1
      have h2 := Finset.mem_range.mp hf
      omega
    rw [T1, T2, add_zero]
  · -- case 2: `|F| < b`, `|A|, |B| ≥ 8`
    have T1 : (∑ f ∈ Icc b (b + 6), (if SrClass δ M f (k - f) 0 then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun f hf => if_neg fun h => ?_
      have h1 := ((srClass_iff_card δ hP f (k - f) 0).mp h).1
      have h2 := Finset.mem_Icc.mp hf
      omega
    have T2 : (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        (if SrClass δ M f k1 (k - f - k1) then (1 : ℝ) else 0)) = 1 := by
      rw [Finset.sum_eq_single (δ M).F.card]
      · rw [Finset.sum_eq_single (δ M).A.card]
        · exact if_pos ((srClass_iff_card δ hP (δ M).F.card (δ M).A.card
            (k - (δ M).F.card - (δ M).A.card)).mpr ⟨rfl, rfl, by omega⟩)
        · intro k1 _ hne
          exact if_neg fun h => hne ((srClass_iff_card δ hP _ k1 _).mp h).2.1
        · intro h
          exact absurd (Finset.mem_Icc.mpr ⟨hA8, by omega⟩) h
      · intro f _ hne
        exact Finset.sum_eq_zero fun k1 _ =>
          if_neg fun h => hne ((srClass_iff_card δ hP f k1 (k - f - k1)).mp h).1
      · intro h
        exact absurd (Finset.mem_range.mpr hF) h
    rw [T1, T2, zero_add]

end GwExponent.Algebra
