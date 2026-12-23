-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrCore

/-!
# Every letter set of size `k ≥ k_L` has exactly one split datum (package `StrDatum`)

SPLIT.md Lemma 2.1 / TREE Def 4.1 sizes: with `θ = k - b`, `K = coreSet M` has `|K| > θ` and stops, so both parts of its
split have `≤ k - b` letters and together `> k - b ≥ b + 16` letters; not both are `< 8`. Case 2 (both `≥ 8`):
`f = k - |K| < b`, `k1 = |sp K| ∈ [8, k - f - 8]`. Case 1 (one part `< 8`): the big part `A` has
`k - b - 6 ≤ |A| ≤ k - b`, i.e. `f = k - |A| ∈ [b, b + 6]`.

Proof plan. `coreSet_card`, `coreSet_stops` (with `θ = k - b ≥ b + 16 ≥ 1`), `coreSet_subset` (so `|K| ≤ k`),
`Finset.card_sdiff` + `Finset.card_union_of_disjoint` for `|sp K| + |K \ sp K| = |K|`. Then the indicator sums: in case 2
exactly one `(f, k1)` term is `1` (`Finset.sum_eq_single` twice, `omega` for the ranges), all case-1 terms are `0`
(`IsD1` needs a part `< 8`); in case 1 exactly one `f` term (`f = k - |sel1|`; `sel1` is the big part by its
definition, both orientations), all case-2 terms `0`. All size facts by `omega`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In case 1 with a small second part, `sel1` is the first part of the core's split. -/
private lemma datum_sel1_fst {sp : Finset ι → Finset ι} {θ : ℕ} {M : Finset ι}
    (h : (coreSet sp θ M \ sp (coreSet sp θ M)).card < 8) : sel1 sp θ M = sp (coreSet sp θ M) := by
  unfold sel1
  rw [if_pos h]

/-- In case 1 with a big second part, `sel1` is the second part of the core's split. -/
private lemma datum_sel1_snd {sp : Finset ι → Finset ι} {θ : ℕ} {M : Finset ι}
    (h : ¬ (coreSet sp θ M \ sp (coreSet sp θ M)).card < 8) :
    sel1 sp θ M = coreSet sp θ M \ sp (coreSet sp θ M) := by
  unfold sel1
  rw [if_neg h]

open Classical in
/-- Case-1 indicator sum: under `IsD1` for `sel1`, with `|sel1| ∈ [k - b - 6, k - b]`, exactly the term
`f = k - |sel1|` is `1`. -/
private lemma datum_sum_D1 {sp : Finset ι → Finset ι} {b k : ℕ} (M : Finset ι) (hk : 2 * b + 16 ≤ k)
    (hD : IsD1 sp (k - b) M (sel1 sp (k - b) M))
    (hlo : k - b ≤ (sel1 sp (k - b) M).card + 6) (hhi : (sel1 sp (k - b) M).card ≤ k - b) :
    (∑ f ∈ Icc b (b + 6),
        if IsD1 sp (k - b) M (sel1 sp (k - b) M) ∧ (sel1 sp (k - b) M).card = k - f then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (k - (sel1 sp (k - b) M).card)]
  · rw [if_pos]
    exact ⟨hD, by omega⟩
  · intro f hf hne
    rw [Finset.mem_Icc] at hf
    rw [if_neg]
    rintro ⟨_, h⟩
    exact hne (by omega)
  · intro h
    exfalso
    apply h
    rw [Finset.mem_Icc]
    omega

open Classical in
/-- Case-2 indicator sum: under `IsD2 A B` with `|A| + |B| ∈ (k - b, k]`, exactly the term
`f = k - (|A| + |B|)`, `k1 = |A|` is `1`. -/
private lemma datum_sum_D2 {sp : Finset ι → Finset ι} {b k : ℕ} (M A B : Finset ι) (hk : 2 * b + 16 ≤ k)
    (hD : IsD2 sp (k - b) M A B) (hlo : k - b < A.card + B.card) (hhi : A.card + B.card ≤ k) :
    (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        if IsD2 sp (k - b) M A B ∧ A.card = k1 ∧ B.card = k - f - k1 then (1 : ℝ) else 0) = 1 := by
  have hD8 := hD
  unfold IsD2 at hD8
  obtain ⟨_, _, hA8, hB8⟩ := hD8
  rw [Finset.sum_eq_single (k - (A.card + B.card))]
  · rw [Finset.sum_eq_single A.card]
    · rw [if_pos]
      exact ⟨hD, rfl, by omega⟩
    · intro k1 _ hne
      rw [if_neg]
      rintro ⟨_, h1, _⟩
      exact hne h1.symm
    · intro h
      exfalso
      apply h
      rw [Finset.mem_Icc]
      omega
  · intro f hf hne
    apply Finset.sum_eq_zero
    intro k1 hk1
    rw [if_neg]
    rintro ⟨_, h1, h2⟩
    rw [Finset.mem_range] at hf
    rw [Finset.mem_Icc] at hk1
    exact hne (by omega)
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range]
    omega

open Classical in
theorem datum_unique {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {b k : ℕ} (hb : 8 ≤ b)
    (hk : kLeaf b ≤ k) (M : Finset ι) (hM : M.card = k) :
    (∑ f ∈ Icc b (b + 6),
        if IsD1 sp (k - b) M (sel1 sp (k - b) M) ∧ (sel1 sp (k - b) M).card = k - f then (1 : ℝ) else 0) +
      (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        if IsD2 sp (k - b) M (sp (coreSet sp (k - b) M)) (coreSet sp (k - b) M \ sp (coreSet sp (k - b) M)) ∧
            (sp (coreSet sp (k - b) M)).card = k1 ∧
            (coreSet sp (k - b) M \ sp (coreSet sp (k - b) M)).card = k - f - k1 then (1 : ℝ) else 0) = 1 := by
  have hk' : 2 * b + 16 ≤ k := hk
  have hθM : k - b < M.card := by omega
  have hθ1 : 1 ≤ k - b := by omega
  have hKgt : k - b < (coreSet sp (k - b) M).card := coreSet_card hsp hθM
  have hKst : Stops sp (k - b) (coreSet sp (k - b) M) := coreSet_stops hsp hθ1 hθM
  have hKle : (coreSet sp (k - b) M).card ≤ k := by
    have := Finset.card_le_card (coreSet_subset sp hsp (k - b) M)
    omega
  have hKK : 2 ≤ (coreSet sp (k - b) M).card := by omega
  have hsub : sp (coreSet sp (k - b) M) ⊆ coreSet sp (k - b) M := (hsp _ hKK).1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hS1 : ¬ (k - b) < (sp (coreSet sp (k - b) M)).card := hKst.1
  have hS2 : ¬ (k - b) < (coreSet sp (k - b) M \ sp (coreSet sp (k - b) M)).card := hKst.2
  set K := coreSet sp (k - b) M with hK
  by_cases hboth : 8 ≤ (sp K).card ∧ 8 ≤ (K \ sp K).card
  · -- Case 2: both parts have at least 8 letters.
    obtain ⟨hA, hC⟩ := hboth
    have hD2 : IsD2 sp (k - b) M (sp K) (K \ sp K) := by
      unfold IsD2
      exact ⟨rfl, rfl, hA, hC⟩
    have e2 := datum_sum_D2 M (sp K) (K \ sp K) hk' hD2 (by omega) (by omega)
    have e1 : (∑ f ∈ Icc b (b + 6),
        if IsD1 sp (k - b) M (sel1 sp (k - b) M) ∧ (sel1 sp (k - b) M).card = k - f then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      rw [if_neg]
      rintro ⟨⟨_, _, hor⟩, _⟩
      have hor' : (K \ sp K).card < 8 ∨ (sp K).card < 8 := hor
      omega
    rw [e1, e2, zero_add]
  · -- Case 1: one part has fewer than 8 letters, so the other is the only big child.
    have hor : (sp K).card < 8 ∨ (K \ sp K).card < 8 := by
      rcases Nat.lt_or_ge (sp K).card 8 with h | h
      · exact Or.inl h
      · right
        by_contra hc
        exact hboth ⟨h, by omega⟩
    have e2 : (∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        if IsD2 sp (k - b) M (sp K) (K \ sp K) ∧ (sp K).card = k1 ∧ (K \ sp K).card = k - f - k1 then (1 : ℝ) else 0)
        = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      apply Finset.sum_eq_zero
      intro k1 _
      rw [if_neg]
      rintro ⟨hD2, _, _⟩
      unfold IsD2 at hD2
      obtain ⟨_, _, h8a, h8c⟩ := hD2
      omega
    rw [e2, add_zero]
    by_cases hc : (K \ sp K).card < 8
    · have hs : sel1 sp (k - b) M = sp K := datum_sel1_fst hc
      have hD1 : IsD1 sp (k - b) M (sel1 sp (k - b) M) := by
        unfold IsD1
        refine ⟨rfl, ?_, Or.inl hc⟩
        rw [hs]
        omega
      rw [datum_sum_D1 M hk' hD1 (by rw [hs]; omega) (by rw [hs]; omega)]
    · have hc' : 8 ≤ (K \ sp K).card := by omega
      have ha : (sp K).card < 8 := by omega
      have hs : sel1 sp (k - b) M = K \ sp K := datum_sel1_snd hc
      have hD1 : IsD1 sp (k - b) M (sel1 sp (k - b) M) := by
        unfold IsD1
        refine ⟨rfl, ?_, Or.inr ha⟩
        rw [hs]
        omega
      rw [datum_sum_D1 M hk' hD1 (by rw [hs]; omega) (by rw [hs]; omega)]

end GwExponent.Algebra
