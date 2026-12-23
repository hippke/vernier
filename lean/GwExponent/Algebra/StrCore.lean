-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrDefs

/-!
# The iterated split `coreSet` (package `StrCore`)

SPLIT.md Lemma 2.1 (proof): along TREE's path `P_0` the letter set passes to the part of `Π(M)` with more than
`k - b` letters; it stops at `v_last`, where both parts have at most `k - b` letters.

Proof plan. `coreSet` is defined by well-founded recursion; unfold it with `rw [coreSet]` (equation lemma) and
discharge the `dif` conditions using the split rule (`(sp M).card < M.card` from `sp M ⊆ M`, `sp M ≠ M`:
`Finset.card_lt_card` of `ssubset`; `(M \ sp M).card < M.card` from `(sp M).Nonempty`: `Finset.card_sdiff`).
`coreSet_subset`, `coreSet_card`: strong induction on `M.card` (`Finset.strongInduction` or
`induction n using Nat.strong_induction_on` with `M.card = n`). `coreSet_stops`: induction as above; at the last step
both conditions fail; with `1 ≤ θ < |M|` we have `2 ≤ |M|`, so failure means `¬ θ < |sp M|` and `¬ θ < |M \ sp M|`.
`coreSet_eq_self_iff`: `→` if `θ < |sp K|` then `coreSet K = coreSet (sp K) ⊆ sp K ⊊ K`; similarly right; `←` unfold.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A split rule gives a proper subset `sp M ⊂ M` for `|M| ≥ 2`. -/
private theorem sp_ssubset {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {M : Finset ι} (h2 : 2 ≤ M.card) :
    sp M ⊂ M :=
  Finset.ssubset_iff_subset_ne.2 ⟨(hsp M h2).1, (hsp M h2).2.2⟩

/-- A split rule gives `|sp M| < |M|` for `|M| ≥ 2`. -/
private theorem sp_card_lt' {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {M : Finset ι} (h2 : 2 ≤ M.card) :
    (sp M).card < M.card :=
  Finset.card_lt_card (sp_ssubset hsp h2)

/-- The complementary part `M \ sp M` is a proper subset of `M` for `|M| ≥ 2`. -/
private theorem diff_ssubset {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {M : Finset ι} (h2 : 2 ≤ M.card) :
    M \ sp M ⊂ M :=
  Finset.sdiff_ssubset (hsp M h2).1 (hsp M h2).2.1

/-- The complementary part `M \ sp M` has fewer letters than `M` for `|M| ≥ 2`. -/
private theorem diff_card_lt' {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {M : Finset ι} (h2 : 2 ≤ M.card) :
    (M \ sp M).card < M.card :=
  Finset.card_lt_card (diff_ssubset hsp h2)

/-- Helper for `coreSet_subset`: the split rule makes the iterated split stay inside `M`. -/
private theorem coreSet_subset_split {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) (θ : ℕ) (M : Finset ι) :
    coreSet sp θ M ⊆ M := by
  induction M using Finset.strongInduction with
  | H M ih =>
    rw [coreSet]
    split_ifs with h1 h2
    · exact (ih _ (sp_ssubset hsp h1.1)).trans (hsp M h1.1).1
    · exact (ih _ (diff_ssubset hsp h2.1)).trans Finset.sdiff_subset
    · exact Finset.Subset.refl M

theorem coreSet_subset (sp : Finset ι → Finset ι) (hsp : IsSplitRule sp) (θ : ℕ) (M : Finset ι) :
    coreSet sp θ M ⊆ M := by
  exact coreSet_subset_split hsp θ M

theorem coreSet_left {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} {M : Finset ι}
    (h2 : 2 ≤ M.card) (hθ : θ < (sp M).card) : coreSet sp θ M = coreSet sp θ (sp M) := by
  have hc : 2 ≤ M.card ∧ θ < (sp M).card ∧ (sp M).card < M.card :=
    ⟨h2, hθ, sp_card_lt' hsp h2⟩
  rw [coreSet, dif_pos hc]

theorem coreSet_right {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} {M : Finset ι}
    (h2 : 2 ≤ M.card) (hθ : ¬ θ < (sp M).card) (hθ' : θ < (M \ sp M).card) :
    coreSet sp θ M = coreSet sp θ (M \ sp M) := by
  have hn : ¬ (2 ≤ M.card ∧ θ < (sp M).card ∧ (sp M).card < M.card) := fun h => hθ h.2.1
  have hc : 2 ≤ M.card ∧ θ < (M \ sp M).card ∧ (M \ sp M).card < M.card :=
    ⟨h2, hθ', diff_card_lt' hsp h2⟩
  rw [coreSet, dif_neg hn, dif_pos hc]

theorem coreSet_of_stops (sp : Finset ι → Finset ι) {θ : ℕ} {M : Finset ι} (h : Stops sp θ M) :
    coreSet sp θ M = M := by
  unfold Stops at h
  have hn1 : ¬ (2 ≤ M.card ∧ θ < (sp M).card ∧ (sp M).card < M.card) := fun hc => h.1 hc.2.1
  have hn2 : ¬ (2 ≤ M.card ∧ θ < (M \ sp M).card ∧ (M \ sp M).card < M.card) := fun hc => h.2 hc.2.1
  rw [coreSet, dif_neg hn1, dif_neg hn2]

/-- Helper for `coreSet_card`: strong induction on `M`; the iterated split keeps more than `θ` letters. -/
private theorem coreSet_card_aux {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) (θ : ℕ) (M : Finset ι) :
    θ < M.card → θ < (coreSet sp θ M).card := by
  induction M using Finset.strongInduction with
  | H M ih =>
    intro hM
    rw [coreSet]
    split_ifs with h1 h2
    · exact ih _ (sp_ssubset hsp h1.1) h1.2.1
    · exact ih _ (diff_ssubset hsp h2.1) h2.2.1
    · exact hM

theorem coreSet_card {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} {M : Finset ι}
    (hM : θ < M.card) : θ < (coreSet sp θ M).card := by
  exact coreSet_card_aux hsp θ M hM

/-- Helper for `coreSet_stops`: strong induction on `M`; the iterated split ends in a stopping set. -/
private theorem coreSet_stops_aux {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} (hθ : 1 ≤ θ)
    (M : Finset ι) : θ < M.card → Stops sp θ (coreSet sp θ M) := by
  induction M using Finset.strongInduction with
  | H M ih =>
    intro hM
    rw [coreSet]
    split_ifs with h1 h2
    · exact ih _ (sp_ssubset hsp h1.1) h1.2.1
    · exact ih _ (diff_ssubset hsp h2.1) h2.2.1
    · have h2c : 2 ≤ M.card := by omega
      unfold Stops
      constructor
      · intro hc
        exact h1 ⟨h2c, hc, sp_card_lt' hsp h2c⟩
      · intro hc
        exact h2 ⟨h2c, hc, diff_card_lt' hsp h2c⟩

theorem coreSet_stops {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} (hθ : 1 ≤ θ) {M : Finset ι}
    (hM : θ < M.card) : Stops sp θ (coreSet sp θ M) := by
  exact coreSet_stops_aux hsp hθ M hM

theorem coreSet_eq_self_iff {sp : Finset ι → Finset ι} (hsp : IsSplitRule sp) {θ : ℕ} {K : Finset ι}
    (h2 : 2 ≤ K.card) : coreSet sp θ K = K ↔ Stops sp θ K := by
  constructor
  · intro heq
    have hS1 : ¬ θ < (sp K).card := by
      intro hc
      have hsub : coreSet sp θ K ⊆ sp K := by
        rw [coreSet, dif_pos (⟨h2, hc, sp_card_lt' hsp h2⟩ : 2 ≤ K.card ∧ θ < (sp K).card ∧ (sp K).card < K.card)]
        exact coreSet_subset_split hsp θ (sp K)
      rw [heq] at hsub
      exact (hsp K h2).2.2 (Finset.Subset.antisymm (hsp K h2).1 hsub)
    have hS2 : ¬ θ < (K \ sp K).card := by
      intro hc
      have hn1 : ¬ (2 ≤ K.card ∧ θ < (sp K).card ∧ (sp K).card < K.card) := fun h => hS1 h.2.1
      have hsub : coreSet sp θ K ⊆ K \ sp K := by
        rw [coreSet, dif_neg hn1,
          dif_pos (⟨h2, hc, diff_card_lt' hsp h2⟩ : 2 ≤ K.card ∧ θ < (K \ sp K).card ∧ (K \ sp K).card < K.card)]
        exact coreSet_subset_split hsp θ (K \ sp K)
      rw [heq] at hsub
      obtain ⟨x, hx⟩ := (hsp K h2).2.1
      have hxK : x ∈ K := (hsp K h2).1 hx
      exact (Finset.mem_sdiff.mp (hsub hxK)).2 hx
    unfold Stops
    exact ⟨hS1, hS2⟩
  · intro hS
    unfold Stops at hS
    have hn1 : ¬ (2 ≤ K.card ∧ θ < (sp K).card ∧ (sp K).card < K.card) := fun hc => hS.1 hc.2.1
    have hn2 : ¬ (2 ≤ K.card ∧ θ < (K \ sp K).card ∧ (K \ sp K).card < K.card) := fun hc => hS.2 hc.2.1
    rw [coreSet, dif_neg hn1, dif_neg hn2]

end GwExponent.Algebra
