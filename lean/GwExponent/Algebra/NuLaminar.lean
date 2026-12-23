-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDefs

/-!
# Top cuts of one shape are almost never laminar (package `NuLaminar`, NORMN Prop 7)

Source: NORMN.md Prop 7: for `j/3 < k ≤ 2j/3`, a family of distinct cuts `(S | Sᶜ)` with `|S| = k` that is pairwise
non-crossing has at most 3 members.

Statement `nu_laminar`: `j < 3k`, `3k ≤ 2j`, `L` a finset of `k`-subsets of `Fin j`, pairwise distinct as cuts
(`S' ≠ S` and `S' ≠ Sᶜ`) and pairwise `NonCrossing`: `|L| ≤ 3`. Numerics (`nu_numerics/out_test_nu.txt`, `j ≤ 9`):
the maximum is 3, attained (e.g. `j = 6, k = 4`).

Proof plan. For distinct members `S ≠ S'` of size `k`: `S ⊆ S'` forces `S = S'` (`Finset.eq_of_subset_of_card_le`),
so `NonCrossing` reduces to `Disjoint S S' ∨ S ∪ S' = univ`.
Case A (some disjoint pair `S1, S2`): any third `S3` is disjoint from both (if `S3 ∪ S1 = univ` then
`S2 ⊆ S1ᶜ ⊆ S3`, so `S3 = S2`; symmetric), so `S1, S2, S3` pairwise disjoint and `3k ≤ j`
(`Finset.card_union_of_disjoint`, `Finset.card_le_univ`), contradiction; hence `|L| ≤ 2`.
Case B (all pairs cover): the complements are pairwise disjoint (`Finset.disjoint_compl` /
`Finset.compl_union`, `Finset.eq_univ_iff`), each of size `j - k` (`Finset.card_compl`), so
`|L| (j - k) ≤ j` (`Finset.card_biUnion` of pairwise disjoint sets, `Finset.card_le_univ`); with `3k ≤ 2j`,
`3(j-k) ≥ j`, and `j ≥ 1` (from `j < 3k`, `k ≤ j`... note `k ≤ j` follows from `3k ≤ 2j`): if `|L| ≥ 4` then
`4(j-k) ≤ j`, i.e. `3j ≤ 4k`, contradicting `3k ≤ 2j` unless `j = 0` (then `j < 3k` with `3k ≤ 0` is impossible).
To get `|L| ≤ 3` from `|L| ≥ 4` contradiction: pick a 4-element subset (`Finset.exists_subset_card_eq`). `omega` /
`nlinarith` for the arithmetic.
-/

open Finset

namespace GwExponent.Algebra

/-- Two distinct `k`-cuts that do not cross are disjoint or cover all rows (`S ⊆ S'` forces `S = S'` by card). -/
private lemma nu_cross_dich {j k : ℕ} {S S' : Finset (Fin j)} (hS : S.card = k) (hS' : S'.card = k)
    (hne : S ≠ S') (h : NonCrossing S S') : Disjoint S S' ∨ S ∪ S' = univ := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)) hne
  · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)).symm hne
  · exact Or.inr h

/-- If `A` and `B` are disjoint and `A ∪ C` covers everything, then `B ⊆ C`. -/
private lemma nu_sub_of_cover {j : ℕ} {A B C : Finset (Fin j)} (hd : Disjoint A B) (h : A ∪ C = univ) :
    B ⊆ C := by
  intro x hx
  have hx' : x ∈ A ∪ C := by
    rw [h]
    exact mem_univ x
  exact (mem_union.mp hx').resolve_left (fun ha => Finset.disjoint_left.mp hd ha hx)

/-- Three pairwise disjoint `k`-sets need `3k ≤ j`. -/
private lemma nu_three_disjoint {j k : ℕ} (hk1 : j < 3 * k) {A B C : Finset (Fin j)}
    (hA : A.card = k) (hB : B.card = k) (hC : C.card = k)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) : False := by
  have h1 : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have h2 : (A ∪ (B ∪ C)).card = 3 * k := by
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hBC]
    omega
  have h3 : (A ∪ (B ∪ C)).card ≤ j := by
    simpa using Finset.card_le_univ (A ∪ (B ∪ C))
  omega

theorem nu_laminar {j k : ℕ} (hk1 : j < 3 * k) (hk2 : 3 * k ≤ 2 * j) (L : Finset (Finset (Fin j)))
    (hcard : ∀ S ∈ L, S.card = k) (hdist : ∀ S ∈ L, ∀ S' ∈ L, S ≠ S' → S' ≠ Sᶜ)
    (hnc : ∀ S ∈ L, ∀ S' ∈ L, S ≠ S' → NonCrossing S S') : L.card ≤ 3 := by
  by_cases hA : ∃ S1 ∈ L, ∃ S2 ∈ L, S1 ≠ S2 ∧ Disjoint S1 S2
  · -- Case A: a disjoint pair exists, so no third member is possible
    obtain ⟨S1, h1, S2, h2, hne, hd⟩ := hA
    have hsub : L ⊆ {S1, S2} := by
      intro S3 h3
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      obtain ⟨hn1, hn2⟩ := hn
      have d13 : Disjoint S1 S3 := by
        rcases nu_cross_dich (hcard S1 h1) (hcard S3 h3) (Ne.symm hn1) (hnc S1 h1 S3 h3 (Ne.symm hn1))
          with d | d
        · exact d
        · exact (hn2 (Finset.eq_of_subset_of_card_le (nu_sub_of_cover hd d)
            ((hcard S3 h3).trans (hcard S2 h2).symm).le).symm).elim
      have d23 : Disjoint S2 S3 := by
        rcases nu_cross_dich (hcard S2 h2) (hcard S3 h3) (Ne.symm hn2) (hnc S2 h2 S3 h3 (Ne.symm hn2))
          with d | d
        · exact d
        · exact (hn1 (Finset.eq_of_subset_of_card_le (nu_sub_of_cover hd.symm d)
            ((hcard S3 h3).trans (hcard S1 h1).symm).le).symm).elim
      exact nu_three_disjoint hk1 (hcard S1 h1) (hcard S2 h2) (hcard S3 h3) hd d13 d23
    have := Finset.card_le_card hsub
    have h2' := (Finset.card_le_two : ({S1, S2} : Finset (Finset (Fin j))).card ≤ 2)
    omega
  · -- Case B: every two distinct members cover all rows; their complements are disjoint
    push_neg at hA
    have hcov : ∀ S ∈ L, ∀ S' ∈ L, S ≠ S' → S ∪ S' = univ := by
      intro S hS S' hS' hne
      rcases nu_cross_dich (hcard S hS) (hcard S' hS') hne (hnc S hS S' hS' hne) with d | d
      · exact absurd d (hA S hS S' hS' hne)
      · exact d
    by_contra hlt
    have h4 : 4 ≤ L.card := by omega
    have hdisjc : ∀ S ∈ L, ∀ S' ∈ L, S ≠ S' → Disjoint Sᶜ S'ᶜ := by
      intro S hS S' hS' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      have : x ∈ S ∪ S' := by
        rw [hcov S hS S' hS' hne]
        exact mem_univ x
      rcases mem_union.mp this with h | h
      · exact (mem_compl.mp hx) h
      · exact (mem_compl.mp hx') h
    have hcb : (L.biUnion fun S => Sᶜ).card = ∑ S ∈ L, (Sᶜ).card := by
      apply Finset.card_biUnion
      intro S hS S' hS' hne
      exact hdisjc S (Finset.mem_coe.mp hS) S' (Finset.mem_coe.mp hS') hne
    have hsum : ∑ S ∈ L, (Sᶜ).card = L.card * (j - k) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.card_compl, Fintype.card_fin, hcard S hS]
    have hle : (L.biUnion fun S => Sᶜ).card ≤ j := by
      simpa using Finset.card_le_univ (L.biUnion fun S => Sᶜ)
    have h7 : L.card * (j - k) ≤ j := by
      rw [← hsum, ← hcb]
      exact hle
    have h8 : 4 * (j - k) ≤ j := le_trans (Nat.mul_le_mul h4 le_rfl) h7
    omega

end GwExponent.Algebra
