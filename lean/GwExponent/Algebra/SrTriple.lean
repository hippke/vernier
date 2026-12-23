-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs

/-!
# Triples of letter sets fixed by the rule are the letter sets of one class (package `SrTriple`)

Source: BLOCKSYS.md sect. 1 (`δ` is a function of the letter set; `pi_δ(ι)` is determined by `M = img ι`).

Statement. `∑_{|S1| = f} ∑_{|S2| = k1} ∑_{|S3| = k2} [S1 ⊥ S2 ∪ S3, S2 ⊥ S3, δ(S1 ∪ (S2 ∪ S3)) = ⟨S1,S2,S3⟩]
G(S1 ∪ (S2 ∪ S3)) = ∑_{|M| = f + (k1 + k2)} [SrClass δ M f k1 k2] G(M)`.

Proof plan. Turn the triple sum into one sum over `T := pc f ×ˢ (pc k1 ×ˢ pc k2)` (`Finset.sum_product`, twice),
move the condition into a filter (`Finset.sum_filter`) on both sides, and use `Finset.sum_nbij'` with
`i (S1, S2, S3) := S1 ∪ (S2 ∪ S3)` and `j M := ((δ M).F, ((δ M).A, (δ M).B))`.
* `i` maps into the filtered right side: `card_union_of_disjoint` twice gives `|M| = f + (k1 + k2)`;
  `SrClass`: `SrPart` from the disjointness hypotheses and `δ M = ⟨S1,S2,S3⟩` (`SrDatum.mk.injEq`), sizes likewise.
* `j` maps into the filtered left side: sizes from `SrClass`; disjointness and `δ (F ∪ (A ∪ B)) = δ M` from
  `SrPart` (`F ∪ A ∪ B = M`, `Finset.union_assoc`); `Finset.disjoint_union_right`.
* `j (i t) = t`: `δ (S1 ∪ (S2 ∪ S3)) = ⟨S1, S2, S3⟩` (the filter condition); `i (j M) = M`: `SrPart`'s union.
* Summands agree: `G (S1 ∪ (S2 ∪ S3)) = G M` by the same equations.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The three parts of a split datum of `M` cover `M` in the order `F ∪ (A ∪ B)`. -/
private lemma srPart_union_eq {M : Finset ι} {d : SrDatum ι} (h : SrPart M d) :
    d.F ∪ (d.A ∪ d.B) = M := by
  obtain ⟨_, _, _, hU⟩ := h
  rw [← Finset.union_assoc]
  exact hU

open Classical in
theorem srTriple_sum (δ : Finset ι → SrDatum ι) (f k1 k2 : ℕ) (G : Finset ι → ℝ) :
    ∑ S1 ∈ (univ : Finset ι).powersetCard f, ∑ S2 ∈ (univ : Finset ι).powersetCard k1,
        ∑ S3 ∈ (univ : Finset ι).powersetCard k2,
          (if Disjoint S1 (S2 ∪ S3) ∧ Disjoint S2 S3 ∧ δ (S1 ∪ (S2 ∪ S3)) = ⟨S1, S2, S3⟩
            then G (S1 ∪ (S2 ∪ S3)) else 0) =
      ∑ M ∈ (univ : Finset ι).powersetCard (f + (k1 + k2)),
        (if SrClass δ M f k1 k2 then G M else 0) := by
  simp only [← Finset.sum_product']
  simp only [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a => a.1 ∪ (a.2.1 ∪ a.2.2))
    (fun M => ((δ M).F, ((δ M).A, (δ M).B))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S1, S2, S3⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hmem ⊢
    obtain ⟨⟨hc1, hc2, hc3⟩, hdisj, hd2, hδ⟩ := hmem
    have hcard : (S1 ∪ (S2 ∪ S3)).card = f + (k1 + k2) := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd2, hc1, hc2, hc3]
    refine ⟨hcard, ?_⟩
    unfold SrClass SrPart
    rw [hδ]
    exact ⟨⟨hdisj.mono_right Finset.subset_union_left, hdisj.mono_right Finset.subset_union_right,
      hd2, Finset.union_assoc _ _ _⟩, hc1, hc2, hc3⟩
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hM ⊢
    obtain ⟨_, hSr⟩ := hM
    unfold SrClass at hSr
    obtain ⟨hpart, hcF, hcA, hcB⟩ := hSr
    refine ⟨⟨hcF, hcA, hcB⟩, Finset.disjoint_union_right.mpr ⟨hpart.1, hpart.2.1⟩, hpart.2.2.1, ?_⟩
    rw [srPart_union_eq hpart]
  · rintro ⟨S1, S2, S3⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hmem
    obtain ⟨_, _, _, hδ⟩ := hmem
    simp only [hδ]
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hM
    obtain ⟨_, hSr⟩ := hM
    unfold SrClass at hSr
    exact srPart_union_eq hSr.1
  · intro a _
    rfl

end GwExponent.Algebra
