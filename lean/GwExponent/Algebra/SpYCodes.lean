-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs
import GwExponent.Algebra.SpXWChainSum

/-!
# Local types lie in the explicit code set (package `SpYCodes`)

Source: SPINE2.md Lemma 2.6 (the type data: `D`, the chain shape `(|S_t|, w(S_t))`, per block the multisets of
`(size, weight)` of internal traces, internal blocks with `e ≥ 1` and bond pieces). For a well-formed configuration
with `D ≤ Dmax` and `c ∈ chainsW wt d`: `locType P wt c ∈ codeSet Dmax d`.
Proof plan. `(cblk univ c).length = d + 1` (`chainsW_weights`: `c.length = d`; `cblk` adds one entry); membership in
`listsIn A (d+1)` by induction on the list (`listsIn` unfolds, `Finset.mem_biUnion`, `mem_image`). Each entry:
`|X| ≤ D ≤ Dmax`, `w(X) ≤ |X|` (`wt ≤ 1`, `Finset.sum_le_card_nsmul`); the piece multiset is in `pieceMS Dmax`: its
cardinality `k` is the number of blocks meeting `X` (`≤ |X| ≤ Dmax`, pieces nonempty and disjoint), entries are in
`pieceTypes Dmax` (`1 ≤ |B ∩ X| ≤ Dmax`, `w(B ∩ X) ≤ |B ∩ X|`), so it is the image of an element of
`(pieceTypes Dmax).sym k` (`Finset.mem_sym_iff`); the total size is `∑ |B ∩ X| = |X| ≤ Dmax`
(`Finset.card_biUnion` over the disjoint pieces).
-/

open Finset

namespace GwExponent.Algebra

variable {D : ℕ}

/-- Membership in `listsIn A n`: the lists of length `n` with all entries in `A`. -/
private theorem mem_listsIn_iff {α : Type*} [DecidableEq α] (A : Finset α) :
    ∀ (n : ℕ) (l : List α), l ∈ listsIn A n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ A
  | 0, l => by
    rw [listsIn, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, -⟩
      exact List.length_eq_zero_iff.1 h
  | n + 1, [] => by
    simp [listsIn]
  | n + 1, a :: l => by
    rw [listsIn, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, hmem⟩
      obtain ⟨l', hl', he⟩ := Finset.mem_image.1 hmem
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨hlen, hall⟩ := (mem_listsIn_iff A n l').1 hl'
      refine ⟨by simp [hlen], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hall x hx
    · rintro ⟨hlen, hall⟩
      refine ⟨a, hall a List.mem_cons_self, Finset.mem_image.2 ⟨l, ?_, rfl⟩⟩
      refine (mem_listsIn_iff A n l).2 ⟨by simpa using hlen, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

/-- Train blocks of a chain: `cblk U c` has one more entry than `c`. -/
private theorem cblk_length_codes (U : Finset (Fin D)) :
    ∀ c : List (Finset (Fin D)), (cblk U c).length = c.length + 1
  | [] => by simp [cblk]
  | S :: c => by simp [cblk, cblk_length_codes S c]

/-- Weights are at most the sizes when `wt ≤ 1`. -/
private theorem wsum_le_card_codes (wt : Fin D → ℕ) (hw : ∀ a, wt a ≤ 1) (S : Finset (Fin D)) :
    wsum wt S ≤ S.card := by
  unfold wsum
  calc ∑ a ∈ S, wt a ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum (fun a _ => hw a)
    _ = S.card := by simp

/-- Disjoint blocks covering `X` have sizes of their traces on `X` summing to `|X|`. -/
private theorem sum_inter_card_codes {α : Type*} [DecidableEq α] (L : List (Finset α)) (X : Finset α)
    (hnd : L.Nodup) (hL : L.Pairwise Disjoint) (hcov : ∀ a ∈ X, ∃ B ∈ L, a ∈ B) :
    (L.map (fun B => (B ∩ X).card)).sum = X.card := by
  have hbu : L.toFinset.biUnion (fun B => B ∩ X) = X := by
    ext a
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_inter]
    constructor
    · rintro ⟨B, -, -, hX⟩
      exact hX
    · intro ha
      obtain ⟨B, hB, haB⟩ := hcov a ha
      exact ⟨B, hB, haB, ha⟩
  calc (L.map (fun B => (B ∩ X).card)).sum = ∑ B ∈ L.toFinset, (B ∩ X).card :=
        (List.sum_toFinset (fun B => (B ∩ X).card) hnd).symm
    _ = (L.toFinset.biUnion (fun B => B ∩ X)).card := by
        refine (Finset.card_biUnion ?_).symm
        intro B hB B' hB' hne
        simp only [Finset.mem_coe, List.mem_toFinset] at hB hB'
        have : Std.Symm (Disjoint : Finset α → Finset α → Prop) := ⟨fun _ _ h => h.symm⟩
        exact Disjoint.mono inf_le_left inf_le_left (List.Pairwise.forall hL hB hB' hne)
    _ = X.card := by rw [hbu]

/-- Piece types of the code alphabet: a piece has size `1 ≤ |B ∩ X| ≤ q` and weight `≤ |B ∩ X|`. -/
private theorem pieceTypes_mem_codes (q : ℕ) (x : Bool × ℕ × ℕ) (h1 : 1 ≤ x.2.1) (h2 : x.2.1 ≤ q)
    (h3 : x.2.2 ≤ x.2.1) : x ∈ pieceTypes q := by
  unfold pieceTypes
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨⟨Finset.mem_univ _, ⟨h1, h2⟩, by omega⟩, h3⟩

/-- A multiset of piece types with at most `q` pieces of total size at most `q` lies in `pieceMS q`. -/
private theorem mem_pieceMS_codes (q : ℕ) (M : Multiset (Bool × ℕ × ℕ))
    (hmem : ∀ x ∈ M, x ∈ pieceTypes q) (hcard : Multiset.card M ≤ q)
    (hsum : (M.map (fun x => x.2.1)).sum ≤ q) : M ∈ pieceMS q := by
  unfold pieceMS
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
    ⟨Multiset.card M, Finset.mem_range.2 (by omega), Finset.mem_image.2 ⟨⟨M, rfl⟩, ?_, rfl⟩⟩, hsum⟩
  refine Finset.mem_sym_iff.2 ?_
  intro x hx
  exact hmem x hx

/-- Alphabet entries: the type `(|X|, w(X), piece multiset)` of one train block of a well-formed pattern. -/
private theorem blkType_mem_alphabet {Dmax : ℕ} {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ}
    (hP : PatWF P wt) (X : Finset (Fin D)) (hX : X.card ≤ Dmax) :
    blkType P wt X ∈ (range (Dmax + 1) ×ˢ (range (Dmax + 1) ×ˢ pieceMS Dmax)) := by
  have hw : ∀ a, wt a ≤ 1 := hP.2.2.2.1
  have hne : ∀ B ∈ P.map Prod.fst, B.Nonempty := fun B hB => by
    obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hB
    exact hP.1 Be hBe
  have hnd : (P.map Prod.fst).Nodup :=
    List.Pairwise.imp_of_mem (fun {a b} ha _ hd heq => by
      obtain ⟨x, hx⟩ := hne a ha
      subst heq
      exact Finset.disjoint_left.1 hd hx hx) hP.2.1
  have hpw : ((P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty)).Pairwise Disjoint :=
    hP.2.1.sublist (List.filter_sublist)
  have hndF : ((P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty)).Nodup := hnd.filter _
  have hcov : ∀ a ∈ X, ∃ B ∈ (P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty), a ∈ B := by
    intro a ha
    obtain ⟨Be, hBe, haB⟩ := hP.2.2.1 a
    exact ⟨Be.1, List.mem_filter.2 ⟨List.mem_map_of_mem hBe, decide_eq_true ⟨a, Finset.mem_inter.2 ⟨haB, ha⟩⟩⟩,
      haB⟩
  have hsum : (((P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty)).map
      (fun B => (B ∩ X).card)).sum = X.card :=
    sum_inter_card_codes _ X hndF hpw hcov
  have hpos : ∀ i ∈ ((P.map Prod.fst).filter (fun B => decide (B ∩ X).Nonempty)).map
      (fun B => (B ∩ X).card), 1 ≤ i := by
    intro i hi
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hi
    have hB' : (B ∩ X).Nonempty := of_decide_eq_true (List.mem_filter.1 hB).2
    exact Finset.card_pos.2 hB'
  have hlen_le := List.length_le_sum_of_one_le _ hpos
  rw [List.length_map, hsum] at hlen_le
  have hwX : wsum wt X ≤ X.card := wsum_le_card_codes wt hw X
  unfold blkType
  simp only [Finset.mem_product, Finset.mem_range]
  refine ⟨by omega, by omega, mem_pieceMS_codes Dmax _ ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    have hB' : (B ∩ X).Nonempty := of_decide_eq_true (List.mem_filter.1 hB).2
    have hsub : (B ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    exact pieceTypes_mem_codes Dmax _ (Finset.card_pos.2 hB') (show (B ∩ X).card ≤ Dmax by omega)
      (wsum_le_card_codes wt hw _)
  · rw [Multiset.coe_card, List.length_map]
    omega
  · rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
    exact le_trans (le_of_eq (by rw [← hsum]; rfl)) hX

/-- SPINE2 Lemma 2.6: the local type of a configuration lies in the explicit code set. -/
theorem locType_mem_codeSet {Dmax d : ℕ} (hD : D ≤ Dmax) {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ}
    {c : List (Finset (Fin D))} (hP : PatWF P wt) (hc : c ∈ chainsW wt d) :
    locType P wt c ∈ codeSet Dmax d := by
  have hlen : c.length = d := (chainsW_weights wt hc).1
  have hlenL : (locType P wt c).length = d + 1 := by
    unfold locType
    rw [List.length_map, cblk_length_codes, hlen]
  unfold codeSet
  rw [mem_listsIn_iff]
  refine ⟨hlenL, ?_⟩
  intro x hx
  unfold locType at hx
  obtain ⟨X, -, rfl⟩ := List.mem_map.1 hx
  apply blkType_mem_alphabet hP X
  have h := Finset.card_le_univ X
  rw [Fintype.card_fin] at h
  omega

end GwExponent.Algebra
