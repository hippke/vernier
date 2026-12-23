-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs

/-!
# The standard weight of a pattern is compatible (package `SpYWtStd`)

Source: SPINE2.md sect. 2.2 ("the standard choice is w = 1 on the first e(B) positions of each block B ..., so that
w([D]) = deg(π, e)"). For `P ∈ patsFrom univ`: `PatWF P (wtStd P)` and `wsum (wtStd P) univ = patDeg P`; for any
well-formed configuration `wsum wt univ = patDeg P`.
Proof plan.
1. `patsN_spec` (induction on the fuel, as `patDeg_le` in SpXExpand): every `P ∈ patsN n s` lists nonempty pairwise
   disjoint blocks with union `s`, and `e ∈ admE |B|` (so `e ≤ |B|`): `Finset.mem_biUnion`, `mem_image`,
   `Finset.mem_powerset`, `Finset.disjoint_sdiff`.
2. `wsum (wtStd P) B = e`: by disjointness the `∃` in `wtStd` at `a ∈ B` refers to `(B, e)` only, so
   `wtStd P a = [#{a' ∈ B : a' < a} < e]`; the rank map `a ↦ #{a' ∈ B : a' < a}` is a bijection `B ≃ range |B|`
   (`Finset.orderIsoOfFin` / `Finset.card_filter_lt`-style), so the sum is `#(range |B| ∩ range e) = e`.
3. `wsum_univ_of_patWF`: `univ` is the disjoint union of the blocks (`Finset.sum_biUnion` with the pairwise
   disjointness, `List.sum_map`-to-`Finset.sum` via `List.toFinset` and `List.Nodup` from disjoint nonempty blocks).
-/

open Finset

namespace GwExponent.Algebra

variable {D : ℕ}

/-- Blocks of a pattern built by `patsN` are nonempty, admissible, contained in `s`, pairwise disjoint and cover `s`.
Induction on the fuel, as in `patDeg_le_card_aux`. -/
private theorem patsN_spec : ∀ (n : ℕ) {D : ℕ} (s : Finset (Fin D)) (P : List (Finset (Fin D) × ℕ)),
    P ∈ patsN n s → (∀ Be ∈ P, Be.1.Nonempty ∧ Be.1 ⊆ s ∧ Be.2 ∈ admE Be.1.card) ∧
      (P.map Prod.fst).Pairwise Disjoint ∧ ∀ a ∈ s, ∃ Be ∈ P, a ∈ Be.1
  | 0, D, s, P, hP => by
    simp only [patsN] at hP
    split_ifs at hP with hs
    · rw [Finset.mem_singleton] at hP
      subst hP
      subst hs
      simp
    · simp at hP
  | n + 1, D, s, P, hP => by
    by_cases h : s.Nonempty
    · rw [patsN, dif_pos h] at hP
      obtain ⟨B, hB, hP⟩ := Finset.mem_biUnion.1 hP
      obtain ⟨e, he, hP⟩ := Finset.mem_biUnion.1 hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
      have hBs : B ⊆ s := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1
      have hBne : B.Nonempty := ⟨s.min' h, (Finset.mem_filter.1 hB).2⟩
      obtain ⟨ih1, ih2, ih3⟩ := patsN_spec n (s \ B) Q hQ
      refine ⟨?_, ?_, ?_⟩
      · intro Be hBe
        rcases List.mem_cons.1 hBe with rfl | hBe
        · exact ⟨hBne, hBs, he⟩
        · obtain ⟨h1, h2, h3⟩ := ih1 Be hBe
          exact ⟨h1, h2.trans Finset.sdiff_subset, h3⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih2⟩
        intro X hX
        obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hX
        exact Disjoint.mono_right (ih1 Be hBe).2.1 Finset.disjoint_sdiff
      · intro a ha
        by_cases haB : a ∈ B
        · exact ⟨(B, e), by simp, haB⟩
        · obtain ⟨Be, hBe, hab⟩ := ih3 a (Finset.mem_sdiff.2 ⟨ha, haB⟩)
          exact ⟨Be, List.mem_cons_of_mem _ hBe, hab⟩
    · rw [patsN, dif_neg h] at hP
      rw [Finset.mem_singleton] at hP
      subst hP
      refine ⟨by simp, by simp, ?_⟩
      intro a ha
      exact absurd ⟨a, ha⟩ h

/-- The entries of a pattern with pairwise disjoint nonempty blocks have pairwise distinct blocks. -/
private theorem fst_nodup {P : List (Finset (Fin D) × ℕ)} (hne : ∀ Be ∈ P, Be.1.Nonempty)
    (hd : (P.map Prod.fst).Pairwise Disjoint) : (P.map Prod.fst).Nodup := by
  refine List.Pairwise.imp_of_mem (S := (· ≠ ·)) (fun {x y} hx _ hxy hEq => ?_) hd
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hx
  subst hEq
  obtain ⟨c, hc⟩ := hne Be hBe
  exact Finset.disjoint_left.1 hxy hc hc

/-- Two entries of a pattern whose blocks share a point are equal. -/
private theorem entry_eq_of_mem {P : List (Finset (Fin D) × ℕ)} (hd : (P.map Prod.fst).Pairwise Disjoint)
    (hnd : (P.map Prod.fst).Nodup) {Be Be' : Finset (Fin D) × ℕ} (hBe : Be ∈ P) (hBe' : Be' ∈ P)
    {a : Fin D} (ha : a ∈ Be.1) (ha' : a ∈ Be'.1) : Be = Be' := by
  by_contra hne
  have hne' : Be.1 ≠ Be'.1 := fun h => hne (List.inj_on_of_nodup_map hnd hBe hBe' h)
  have hdisj : Disjoint Be.1 Be'.1 :=
    hd.forall (List.mem_map_of_mem hBe) (List.mem_map_of_mem hBe') hne'
  exact Finset.disjoint_left.1 hdisj ha ha'

/-- Rank sum: the number of positions `a` of `B` with fewer than `e` elements of `B` below them is `min e |B|`. -/
private theorem sum_rank_lt (e : ℕ) (B : Finset (Fin D)) :
    ∑ a ∈ B, (if (B.filter (fun x => x < a)).card < e then 1 else 0) = min e B.card := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have haS : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hfilt : ∀ x ∈ s, ((insert a s).filter (fun y => y < x)).card = (s.filter (fun y => y < x)).card := by
      intro x hx
      rw [Finset.filter_insert, if_neg (not_lt.2 (hlt x hx).le)]
    have hfa : ((insert a s).filter (fun y => y < a)).card = s.card := by
      rw [Finset.filter_insert, if_neg (lt_irrefl a)]
      congr 1
      exact Finset.filter_true_of_mem (fun x hx => hlt x hx)
    have hsum : ∑ x ∈ s, (if ((insert a s).filter (fun y => y < x)).card < e then 1 else 0)
        = ∑ x ∈ s, (if (s.filter (fun y => y < x)).card < e then 1 else 0) :=
      Finset.sum_congr rfl (fun x hx => by rw [hfilt x hx])
    rw [Finset.sum_insert haS, hsum, hfa, ih, Finset.card_insert_of_notMem haS]
    split_ifs with h <;> omega

/-- The standard weight on a block `B` of `P` (entry `(B, e)`) is the rank indicator of `B`. -/
private theorem wtStd_eq_of_mem {P : List (Finset (Fin D) × ℕ)} (hd : (P.map Prod.fst).Pairwise Disjoint)
    (hnd : (P.map Prod.fst).Nodup) {Be : Finset (Fin D) × ℕ} (hBe : Be ∈ P) {a : Fin D} (ha : a ∈ Be.1) :
    wtStd P a = if (Be.1.filter (fun x => x < a)).card < Be.2 then 1 else 0 := by
  unfold wtStd
  by_cases h2 : (Be.1.filter (fun x => x < a)).card < Be.2
  · have h1 : ∃ Be' ∈ P, a ∈ Be'.1 ∧ (Be'.1.filter (fun x => x < a)).card < Be'.2 :=
      ⟨Be, hBe, ha, h2⟩
    rw [if_pos h1, if_pos h2]
  · have h1 : ¬ ∃ Be' ∈ P, a ∈ Be'.1 ∧ (Be'.1.filter (fun x => x < a)).card < Be'.2 := by
      rintro ⟨Be', hBe', ha', hlt⟩
      obtain rfl := entry_eq_of_mem hd hnd hBe hBe' ha ha'
      exact h2 hlt
    rw [if_neg h1, if_neg h2]

/-- The standard weight sums to `e` on each block `(B, e)` of a pattern of `patsFrom`. -/
private theorem wsum_wtStd_block {P : List (Finset (Fin D) × ℕ)} (hd : (P.map Prod.fst).Pairwise Disjoint)
    (hnd : (P.map Prod.fst).Nodup) {Be : Finset (Fin D) × ℕ} (hBe : Be ∈ P) (hadm : Be.2 ∈ admE Be.1.card) :
    wsum (wtStd P) Be.1 = Be.2 := by
  have hle : Be.2 ≤ Be.1.card := by
    simp only [admE, Finset.mem_filter, Finset.mem_range] at hadm
    obtain ⟨h1, -⟩ := hadm
    omega
  unfold wsum
  rw [Finset.sum_congr rfl (fun a ha => wtStd_eq_of_mem hd hnd hBe ha), sum_rank_lt]
  exact min_eq_left hle

/-- Every pattern of `patsFrom univ` has a standard weight that is `≤ 1`, which is a compatible weight. -/
theorem wtStd_le_one (P : List (Finset (Fin D) × ℕ)) (a : Fin D) : wtStd P a ≤ 1 := by
  unfold wtStd
  split_ifs <;> simp

theorem patWF_wtStd {P : List (Finset (Fin D) × ℕ)} (hP : P ∈ patsFrom (univ : Finset (Fin D))) :
    PatWF P (wtStd P) := by
  have hP' : P ∈ patsN (univ : Finset (Fin D)).card univ := hP
  obtain ⟨hs, hd, hcov⟩ := patsN_spec _ univ P hP'
  have hnd := fst_nodup (fun Be hBe => (hs Be hBe).1) hd
  exact ⟨fun Be hBe => (hs Be hBe).1, hd, fun a => hcov a (Finset.mem_univ a), fun a => wtStd_le_one P a,
    fun Be hBe => wsum_wtStd_block hd hnd hBe (hs Be hBe).2.2⟩

theorem wsum_univ_of_patWF {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ} (hP : PatWF P wt) :
    wsum wt univ = patDeg P := by
  obtain ⟨hne, hd, hcov, -, hsum⟩ := hP
  have hnd := fst_nodup hne hd
  have hdisj : Set.PairwiseDisjoint (↑(P.map Prod.fst).toFinset : Set (Finset (Fin D))) id := by
    intro x hx y hy hxy
    exact hd.forall (List.mem_toFinset.1 (Finset.mem_coe.1 hx)) (List.mem_toFinset.1 (Finset.mem_coe.1 hy)) hxy
  have hU : (univ : Finset (Fin D)) = (P.map Prod.fst).toFinset.biUnion id := by
    ext a
    constructor
    · intro _
      obtain ⟨Be, hBe, ha⟩ := hcov a
      exact Finset.mem_biUnion.2 ⟨Be.1, List.mem_toFinset.2 (List.mem_map_of_mem hBe), ha⟩
    · intro _
      exact Finset.mem_univ a
  have h1 : ∑ x ∈ (P.map Prod.fst).toFinset, ∑ i ∈ id x, wt i
      = ∑ x ∈ (P.map Prod.fst).toFinset, wsum wt x := rfl
  unfold wsum
  rw [hU, Finset.sum_biUnion hdisj, h1, List.sum_toFinset (wsum wt) hnd, List.map_map]
  unfold patDeg
  congr 1
  apply List.map_congr_left
  intro Be hBe
  exact hsum Be hBe

end GwExponent.Algebra
