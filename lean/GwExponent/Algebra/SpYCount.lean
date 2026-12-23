-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs

/-!
# Elementary count of local types (package `SpYCount`; replaces Meinardus' theorem in SPINE2 Lemma 2.6)

Source: SPINE2.md Lemma 2.6 (`ln Q(q) ≤ C_Q q^{2/3}` from Meinardus) and the SpX designer's elementary replacement
(the design report sect. 4 item 6). With a size cut `S ≥ 1`:
`#pieceMS q ≤ (q+1)^{2S(S+1)} · (2(q+1)²+1)^{⌊q/S⌋}`, hence `#codeSet Dmax d ≤ ((Dmax+1)² · that)^{d+1}`.
(`ln #pieceMS q = O(q^{2/3} ln q)` for `S ≈ q^{1/3}`: one extra `ln q` against Meinardus.)
Numerical test: `spy_numerics/test_spy.py` (1): exact counts for `q ≤ 12` (1, 5, 21, 73, 231, …) below the bound for
all `S ≤ 5`.

Proof plan.
1. `card_listsIn`: `(listsIn A d).card ≤ A.card ^ d` (induction, `card_biUnion_le`, `card_image_le`, as `card_lists` in
   SpineConj).
2. `card_pieceMS`: split a multiset `M ∈ pieceMS q` into its small part (types with size `≤ S`) and large part
   (`Multiset.filter`). Small types: `#{(b, s, v) : s ≤ S, v ≤ s} ≤ S² + 3S ≤ 2S(S+1)`; the small part is determined by
   its count function, each count `≤ q` (sizes `≥ 1`, total `≤ q`): injective into
   `smallTypes → Fin (q+1)` (`Multiset.count`, `Multiset.ext`), so `≤ (q+1)^{#small} ≤ (q+1)^{2S(S+1)}`.
   Large part: at most `⌊q/S⌋` elements (each size `> S`, total `≤ q`: `Multiset.card_nsmul_le_sum`-type bound), each in
   `pieceTypes q` (`#pieceTypes q ≤ 2q(q+1) ≤ 2(q+1)²`); a multiset of size `≤ K` over a set of size `N` is the image of a
   list of length exactly `K` over `N + 1` symbols (pad with a dummy; `Multiset.sort`, `List.length`), so
   `≤ (N+1)^K`. Multiply (`Finset.card_le_card_of_injOn` into the product, `Finset.card_product`).
3. `card_codeSet`: 1 and 2 with `card_product`, `card_range`.
-/

open Finset

namespace GwExponent.Algebra

/-- Lists of length `d` over `A` are at most `|A| ^ d` many (induction on `d`, as `card_lists`). -/
theorem card_listsIn {α : Type*} [DecidableEq α] (A : Finset α) (d : ℕ) : (listsIn A d).card ≤ A.card ^ d := by
  induction d with
  | zero => simp [listsIn]
  | succ d ih =>
    rw [listsIn, pow_succ']
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (fun a _ => (Finset.card_image_le.trans ih : _))).trans ?_
    simp

/-- A list of length `d` with entries in `A` lies in `listsIn A d`. -/
theorem mem_listsIn_of {α : Type*} [DecidableEq α] (A : Finset α) :
    ∀ (d : ℕ) (l : List α), l.length = d → (∀ x ∈ l, x ∈ A) → l ∈ listsIn A d
  | 0, [], _, _ => by simp [listsIn]
  | 0, _ :: _, h, _ => by simp at h
  | d + 1, [], h, _ => by simp at h
  | d + 1, a :: l, h, hA => by
    rw [listsIn, Finset.mem_biUnion]
    refine ⟨a, hA a (by simp), ?_⟩
    rw [Finset.mem_image]
    exact ⟨l, mem_listsIn_of A d l (by simpa using h) (fun x hx => hA x (by simp [hx])), rfl⟩

/-- Entries of a piece type: `1 ≤ size ≤ q`, `weight ≤ size`. -/
private theorem pieceTypes_bounds {q : ℕ} {x : Bool × ℕ × ℕ} (hx : x ∈ pieceTypes q) :
    1 ≤ x.2.1 ∧ x.2.1 ≤ q ∧ x.2.2 ≤ x.2.1 := by
  simp only [pieceTypes, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
    Finset.mem_univ, true_and] at hx
  omega

/-- `#pieceTypes q ≤ 2 q (q+1)`. -/
private theorem card_pieceTypes_le (q : ℕ) : (pieceTypes q).card ≤ 2 * (q * (q + 1)) := by
  unfold pieceTypes
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc,
    Finset.card_range, Nat.add_sub_cancel]

/-- Small piece types (size `≤ S`) number at most `2 S (S+1)`: they sit in `Bool × [1,S] × [0,S]`. -/
private theorem card_smallTypes_le (q S : ℕ) :
    ((pieceTypes q).filter (fun x => x.2.1 ≤ S)).card ≤ 2 * (S * (S + 1)) := by
  have hsub : (pieceTypes q).filter (fun x => x.2.1 ≤ S) ⊆ univ ×ˢ (Icc 1 S ×ˢ range (S + 1)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨a1, _, a3⟩ := pieceTypes_bounds h1
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Finset.mem_range, true_and]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc,
    Finset.card_range, Nat.add_sub_cancel]

/-- Every element of a multiset of pieces lies in `pieceTypes q`, and the total size is `≤ q`. -/
private theorem pieceMS_sub {q : ℕ} {M : Multiset (Bool × ℕ × ℕ)} (hM : M ∈ pieceMS q) :
    (∀ y ∈ M, y ∈ pieceTypes q) ∧ (M.map (fun x => x.2.1)).sum ≤ q := by
  unfold pieceMS at hM
  rw [Finset.mem_filter, Finset.mem_biUnion] at hM
  obtain ⟨⟨k, _, hk⟩, hsum⟩ := hM
  rw [Finset.mem_image] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  exact ⟨fun y hy => Finset.mem_sym_iff.mp ha y hy, hsum⟩

/-- A multiset of pieces of size `≥ 1` has at most as many elements as its total size. -/
private theorem card_le_sum_size {M : Multiset (Bool × ℕ × ℕ)} (h : ∀ y ∈ M, 1 ≤ y.2.1) :
    Multiset.card M ≤ (M.map (fun x => x.2.1)).sum := by
  have h1 : Multiset.card (M.map (fun x => x.2.1)) • 1 ≤ (M.map (fun x => x.2.1)).sum :=
    Multiset.card_nsmul_le_sum (fun a ha => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
      exact h y hy)
  simpa using h1

/-- Decoding of a pair (small counts, large list) into a multiset of pieces. -/
private def decodePM (S : ℕ) (Ts : Finset (Bool × ℕ × ℕ)) (p : (↥Ts → ℕ) × List (Bool × ℕ × ℕ)) :
    Multiset (Bool × ℕ × ℕ) :=
  (∑ x : Ts, Multiset.replicate (p.1 x) x.1) +
    ((p.2.filter (fun y => decide (S < y.2.1)) : List (Bool × ℕ × ℕ)) : Multiset (Bool × ℕ × ℕ))

theorem card_pieceMS (q S : ℕ) (hS : 1 ≤ S) :
    (pieceMS q).card ≤ (q + 1) ^ (2 * S * (S + 1)) * (2 * (q + 1) ^ 2 + 1) ^ (q / S) := by
  obtain ⟨Ts, hTs⟩ : ∃ T : Finset (Bool × ℕ × ℕ), T = (pieceTypes q).filter (fun x => x.2.1 ≤ S) :=
    ⟨_, rfl⟩
  have hTmem : ∀ x, x ∈ Ts ↔ x ∈ pieceTypes q ∧ x.2.1 ≤ S := fun x => by
    rw [hTs, Finset.mem_filter]
  have hTcard : Ts.card ≤ 2 * S * (S + 1) := by
    rw [hTs, mul_assoc]
    exact card_smallTypes_le q S
  -- the decoding map (small counts, large list) covers `pieceMS q`
  have hsub : pieceMS q ⊆ ((Fintype.piFinset fun _ : ↥Ts => range (q + 1)) ×ˢ
      listsIn (insert (false, 0, 0) (pieceTypes q)) (q / S)).image (decodePM S Ts) := by
    intro M hM
    obtain ⟨hMall, hMsum⟩ := pieceMS_sub hM
    obtain ⟨Lg, hLg⟩ : ∃ L : Multiset (Bool × ℕ × ℕ), L = M.filter (fun x => S < x.2.1) := ⟨_, rfl⟩
    have hLgmem : ∀ y ∈ Lg, S < y.2.1 ∧ y ∈ M := fun y hy => by
      rw [hLg, Multiset.mem_filter] at hy
      exact ⟨hy.2, hy.1⟩
    -- the large part has at most `q / S` elements (each of size `> S`)
    have hLgcard : Lg.card ≤ q / S := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : Multiset.card (Lg.map (fun x => x.2.1)) • S ≤ (Lg.map (fun x => x.2.1)).sum :=
        Multiset.card_nsmul_le_sum (fun a ha => by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
          exact (hLgmem y hy).1.le)
      have h2 : (Lg.map (fun x => x.2.1)).sum ≤ (M.map (fun x => x.2.1)).sum := by
        rw [hLg]
        conv_rhs => rw [← Multiset.filter_add_not (fun x => S < x.2.1) M]
        rw [Multiset.map_add, Multiset.sum_add]
        exact Nat.le_add_right _ _
      rw [Multiset.card_map, smul_eq_mul] at h1
      omega
    have hcardM : Multiset.card M ≤ q :=
      (card_le_sum_size (fun y hy => (pieceTypes_bounds (hMall y hy)).1)).trans hMsum
    have hcount : ∀ x : ↥Ts, M.count x.1 ∈ range (q + 1) := by
      intro x
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans hcardM)
    -- the large part, padded with a dummy letter to length `q / S`
    have hLlist : Lg.toList ++ List.replicate (q / S - Lg.card) (false, 0, 0) ∈
        listsIn (insert (false, 0, 0) (pieceTypes q)) (q / S) := by
      refine mem_listsIn_of _ _ _ ?_ ?_
      · simp only [List.length_append, Multiset.length_toList, List.length_replicate]
        omega
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact Finset.mem_insert_of_mem (hMall x (hLgmem x (Multiset.mem_toList.mp hx)).2)
        · rw [List.eq_of_mem_replicate hx]
          exact Finset.mem_insert_self _ _
    have hfilt : (Lg.toList ++ List.replicate (q / S - Lg.card) (false, 0, 0)).filter
        (fun y => decide (S < y.2.1)) = Lg.toList := by
      rw [List.filter_append]
      have h1 : Lg.toList.filter (fun y => decide (S < y.2.1)) = Lg.toList :=
        List.filter_eq_self.mpr (fun a ha => decide_eq_true (hLgmem a (Multiset.mem_toList.mp ha)).1)
      have h2 : (List.replicate (q / S - Lg.card) (false, 0, 0)).filter (fun y => decide (S < y.2.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        rw [List.eq_of_mem_replicate ha]
        simp
      rw [h1, h2, List.append_nil]
    -- the sum of the small part (counts of `M` on `Ts`)
    have hsumpart : ∀ y : Bool × ℕ × ℕ,
        Multiset.count y (∑ x : ↥Ts, Multiset.replicate (M.count x.1) x.1) = if y ∈ Ts then M.count y else 0 := by
      intro y
      rw [Multiset.count_sum']
      split_ifs with hy
      · rw [Finset.sum_eq_single ⟨y, hy⟩]
        · simp
        · intro x _ hx
          rw [Multiset.count_replicate, if_neg (fun h => hx (Subtype.ext h))]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · apply Finset.sum_eq_zero
        intro x _
        rw [Multiset.count_replicate, if_neg (fun h => hy (by rw [← h]; exact x.2))]
    have hdec : decodePM S Ts ((fun x : ↥Ts => M.count x.1),
        Lg.toList ++ List.replicate (q / S - Lg.card) (false, 0, 0)) = M := by
      unfold decodePM
      simp only [hfilt, Multiset.coe_toList]
      apply Multiset.ext.mpr
      intro y
      rw [Multiset.count_add, hsumpart, hLg, Multiset.count_filter]
      by_cases hy : S < y.2.1
      · have hT : y ∉ Ts := fun h => by
          have := (hTmem y).mp h
          omega
        rw [if_neg hT, if_pos hy, zero_add]
      · rw [if_neg hy, add_zero]
        by_cases hT : y ∈ Ts
        · rw [if_pos hT]
        · rw [if_neg hT]
          exact (Multiset.count_eq_zero.mpr
            (fun hm => hT ((hTmem y).mpr ⟨hMall y hm, by omega⟩))).symm
    refine Finset.mem_image.mpr ⟨((fun x : ↥Ts => M.count x.1),
      Lg.toList ++ List.replicate (q / S - Lg.card) (false, 0, 0)), ?_, hdec⟩
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun x => hcount x), hLlist⟩
  -- counting the domain
  have hD : ((Fintype.piFinset fun _ : ↥Ts => range (q + 1)) ×ˢ
      listsIn (insert (false, 0, 0) (pieceTypes q)) (q / S)).card ≤
      (q + 1) ^ (2 * S * (S + 1)) * (2 * (q + 1) ^ 2 + 1) ^ (q / S) := by
    have hpi : (Fintype.piFinset fun _ : ↥Ts => range (q + 1)).card = (q + 1) ^ Ts.card := by
      rw [Fintype.card_piFinset]
      simp [Finset.prod_const]
    have hA : (insert (false, 0, 0) (pieceTypes q)).card ≤ 2 * (q + 1) ^ 2 + 1 := by
      have h1 := Finset.card_insert_le (false, 0, 0) (pieceTypes q)
      have h2 := card_pieceTypes_le q
      have h3 : q * (q + 1) ≤ (q + 1) ^ 2 := by nlinarith
      omega
    rw [Finset.card_product, hpi]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hTcard)
      ((card_listsIn _ _).trans (Nat.pow_le_pow_left hA _))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hD)

theorem card_codeSet (Dmax d S : ℕ) (hS : 1 ≤ S) :
    (codeSet Dmax d).card ≤
      ((Dmax + 1) ^ 2 * ((Dmax + 1) ^ (2 * S * (S + 1)) * (2 * (Dmax + 1) ^ 2 + 1) ^ (Dmax / S))) ^ (d + 1) := by
  have h1 := card_listsIn (range (Dmax + 1) ×ˢ (range (Dmax + 1) ×ˢ pieceMS Dmax)) (d + 1)
  rw [Finset.card_product, Finset.card_product, Finset.card_range] at h1
  have hP := card_pieceMS Dmax S hS
  have h2 : (Dmax + 1) * ((Dmax + 1) * (pieceMS Dmax).card) ≤
      (Dmax + 1) ^ 2 * ((Dmax + 1) ^ (2 * S * (S + 1)) * (2 * (Dmax + 1) ^ 2 + 1) ^ (Dmax / S)) := by
    have e : (Dmax + 1) ^ 2 * ((Dmax + 1) ^ (2 * S * (S + 1)) * (2 * (Dmax + 1) ^ 2 + 1) ^ (Dmax / S)) =
        (Dmax + 1) * ((Dmax + 1) * ((Dmax + 1) ^ (2 * S * (S + 1)) * (2 * (Dmax + 1) ^ 2 + 1) ^ (Dmax / S))) := by
      ring
    rw [e]
    exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl hP)
  unfold codeSet
  exact h1.trans (Nat.pow_le_pow_left h2 (d + 1))

end GwExponent.Algebra
