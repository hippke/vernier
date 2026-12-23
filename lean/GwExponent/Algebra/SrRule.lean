-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDefs

/-!
# Admissible split rules exist (package `SrRule`)

Source: BLOCKSYS.md sect. 1 (split rules) and sect. 2 (the minimum over δ in `sr(p)` is over a nonempty set).
Statement. For `b ≥ 1` and every `jhi` there is a rule `δ` with `IsSrRule b jhi δ`: send every letter set `M` with
`|M| ≥ 8` to the case-2 datum `(∅, A, M \ A)` with `A ⊆ M`, `|A| = 8` (admissible because `|F| = 0 < b`,
`|A| = 8`, `|M \ A| = |M| - 8 ≥ kLeaf b - 8 = 2b + 8 ≥ 8`); other sets to `(∅, ∅, ∅)` (never queried).

Proof plan. `classical`. `have hA : ∀ M : Finset ι, ∃ A, 8 ≤ M.card → A ⊆ M ∧ A.card = 8` from
`Finset.exists_subset_card_eq` (Mathlib, `Data/Finset/Card.lean`: `n ≤ #s → ∃ t ⊆ s, #t = n`; when `M.card < 8` take
`A = ∅`); `choose A hA using hA`. `refine ⟨fun M => ⟨∅, A M, M \ A M⟩, fun M hM1 hM2 => ?_⟩`; `kLeaf b ≤ M.card`
gives `8 ≤ M.card` (`unfold kLeaf; omega`). `SrPart`: `Finset.disjoint_empty_left` (twice), `Finset.disjoint_sdiff`,
`Finset.empty_union`, `Finset.union_sdiff_of_subset`. Case 2: `Finset.card_empty`, `hb`, `Finset.card_sdiff`
(`(M \ A).card = M.card - A.card` for `A ⊆ M`), `omega`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- For every letter set `M` with at least `8` letters there is an `8`-element subset of `M`
(and for smaller `M` the empty set serves as a placeholder, it is never used). -/
private lemma exists_eight_subset (M : Finset ι) : ∃ A : Finset ι, 8 ≤ M.card → A ⊆ M ∧ A.card = 8 := by
  by_cases h : 8 ≤ M.card
  · obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq h
    exact ⟨t, fun _ => ⟨ht, htc⟩⟩
  · exact ⟨∅, fun h' => absurd h' h⟩

omit [Fintype ι] in
/-- The datum `(∅, A, M \ A)` with `A ⊆ M`, `|A| = 8` is admissible in case 2 when `|M| ≥ 2b + 16`:
`|F| = 0 < b`, `|A| = 8`, `|M \ A| = |M| - 8 ≥ 2b + 8 ≥ 8`. -/
private lemma srAdm_of_eight (b : ℕ) (hb : 1 ≤ b) (M A : Finset ι) (hM : kLeaf b ≤ M.card)
    (hsub : A ⊆ M) (hcard : A.card = 8) : SrAdm b M ⟨∅, A, M \ A⟩ := by
  refine ⟨⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.disjoint_sdiff,
    ?_⟩, Or.inr ⟨?_, ?_, ?_⟩⟩
  · simp only [Finset.empty_union]
    exact Finset.union_sdiff_of_subset hsub
  · simp only [Finset.card_empty]
    omega
  · rw [hcard]
  · rw [Finset.card_sdiff_of_subset hsub, hcard]
    unfold kLeaf at hM
    omega

theorem exists_srRule (b jhi : ℕ) (hb : 1 ≤ b) : ∃ δ : Finset ι → SrDatum ι, IsSrRule b jhi δ := by
  classical
  choose A hA using fun M : Finset ι => exists_eight_subset M
  refine ⟨fun M => ⟨∅, A M, M \ A M⟩, fun M hM1 _ => ?_⟩
  have h8 : 8 ≤ M.card := by
    unfold kLeaf at hM1
    omega
  obtain ⟨hsub, hcard⟩ := hA M h8
  exact srAdm_of_eight b hb M (A M) hM1 hsub hcard

end GwExponent.Algebra
