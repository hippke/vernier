-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadSpan
import GwExponent.Algebra.RereadSwitchCount
import GwExponent.Algebra.RereadOBasic

/-!
# Epoch blocks of a hard-wired oblivious program (package `RereadEpochSw`)

Source: REREAD.md Thm 2 proof, Step 2: "M_c is oblivious, never probes C, and every j outside C has all its reads in
one epoch. Each epoch has at most q steps, so at most q distinct probes ...; the number of epochs is p ≤ T/q + 2."
Here this becomes a block partition for the switch-number bound (`RereadChirpSwitch`): block of `j` = its epoch
(read, non-crossing `j`), singletons otherwise (`epochBlk`).

Statements (`L = O.reads`, `C = crossSet L q U`, `1 ≤ q`, `U < q`).
* `epochBlk_card`: every block of `epochBlk L q U` has at most `q` coordinates.
* `hardwire_switches`: `switches (epochBlk L q U) (O.hardwire C c).reads + 2 ≤ L.length / q + 3`.

Proof plan.
* `epochBlk_card`: block `Sum.inl j` is `⊆ {j}`. Block `Sum.inr e`: members are `j ∈ L`, `j ∉ C`, with
  `min (epochOf (firstPos j)) len = e`. Since `firstPos j < len` and `(t + U)/q ≤ t` for `U < q`, `1 ≤ q`
  (`Nat.div_le_self`-type bound: `(t+U)/q < (t+q)/q = t/q + 1 ≤ t + 1`), the `min` is inactive. `j ↦ firstPos L j` is
  injective on members (`get_firstPos`) and maps into `{t ∈ range len : (t + U)/q = e}`, which lies in
  `Finset.Ico (e q - U) (e q - U + q)` (`Nat.div_eq_iff`-style bounds), of card `≤ q`. `Finset.card_le_card_of_injOn`.
* `hardwire_switches`: `reads_hardwire`: the list is `L.filter (· ∉ C)`. Let `f j = epochOf q U (firstPos L j)`.
  (i) For `a, b` in the filtered list, `f a = f b → epochBlk a = epochBlk b` (both are `Sum.inr (min (f ·) len)`:
  members of `L` not in `C`); so `switches_le_of_fiber`. (ii) `f` is non-decreasing along the filtered list: if `a`
  precedes `b`, positions `t_a < t_b` in `L` with `L[t_a] = a`, `L[t_b] = b` (`List.Pairwise` of the filtered list
  from `List.pairwise_filter` and a pairwise statement on `L` about positions, e.g. via `List.Sublist` and
  `List.getElem_of_mem`); `a ∉ C` gives `f a = epochOf (t_a)` (all reads of `a` are in one epoch: `firstPos ≤ t_a ≤
  lastPos` and `epochOf` of the two ends agree, `epochOf_mono` squeezes), same for `b`, and `epochOf_mono`.
  Simplest route: prove by induction on `L` a general statement for lists with a position-indexed label.
  (iii) Values: `f j ≤ (len - 1 + U)/q < len/q + 2` (`U ≤ q - 1`). `switches_mono_le` with `K = len/q + 2` gives
  `switches + 1 ≤ len/q + 2` for a nonempty filtered list; for the empty list `switches = 0`. Add 1.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The epoch of a position never exceeds the position itself (`U < q`, `1 ≤ q`). -/
private theorem epochOf_le_self {q U t : ℕ} (hq : 1 ≤ q) (hU : U < q) : epochOf q U t ≤ t := by
  unfold epochOf
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp; omega
  · have : t ≤ t * q := Nat.le_mul_of_pos_right t (by omega)
    have h2 : q - 1 ≥ 0 := Nat.zero_le _
    nlinarith

/-- A read position of a non-crossing coordinate lies in the epoch of its first read. -/
private theorem epochOf_firstPos_eq_of_not_cross {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι)
    (q U : ℕ) {a : ι} {i : ℕ} (hi : L[i]? = some a) (hna : a ∉ crossSet L q U) :
    epochOf q U (firstPos L a) = epochOf q U i := by
  have ha : a ∈ L := List.mem_of_getElem? hi
  have hsame : epochOf q U (firstPos L a) = epochOf q U (lastPos L a) := by
    by_contra h
    exact hna (by simp [crossSet, ha, h])
  have h1 := epochOf_mono q U (firstPos_le_of_get L hi)
  have h2 := epochOf_mono q U (le_lastPos_of_get L hi)
  omega

/-- The epoch of the first read of a coordinate read in `L` is below `len / q + 2`. -/
private theorem epoch_firstPos_lt {ι : Type*} [DecidableEq ι] (L : List ι) (q U : ℕ) (hq : 1 ≤ q)
    (hU : U < q) {a : ι} (ha : a ∈ L) : epochOf q U (firstPos L a) < L.length / q + 2 := by
  have hlt : firstPos L a < L.length := List.idxOf_lt_length_iff.2 ha
  have h3 : (firstPos L a + U) / q ≤ (L.length + q) / q := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ (by omega : 0 < q)] at h3
  unfold epochOf
  omega

/-- Pairwise monotonicity of a filtered list, from monotonicity of index pairs in the original list. -/
private theorem pairwise_filter_of_index {ι : Type*} (g : ι → ℕ) (q : ι → Bool) :
    ∀ (L : List ι), (∀ (i k : ℕ) (a b : ι), i < k → L[i]? = some a → L[k]? = some b →
      q a = true → q b = true → g a ≤ g b) →
      (L.filter q).Pairwise (fun a b => g a ≤ g b)
  | [], _ => by simp
  | x :: L, H => by
    have H' : ∀ (i k : ℕ) (a b : ι), i < k → L[i]? = some a → L[k]? = some b →
        q a = true → q b = true → g a ≤ g b := fun i k a b hik ha hb hqa hqb =>
      H (i + 1) (k + 1) a b (by omega) (by simpa using ha) (by simpa using hb) hqa hqb
    have IH := pairwise_filter_of_index g q L H'
    rw [List.filter_cons]
    split_ifs with hx
    · rw [List.pairwise_cons]
      refine ⟨?_, IH⟩
      intro b hb
      rw [List.mem_filter] at hb
      obtain ⟨hbL, hqb⟩ := hb
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hbL
      exact H 0 (k + 1) x b (by omega) (by simp) (by simpa using hk) hx hqb
    · exact IH

/-- Two occurrence positions of coordinates outside `C` are ordered by the epoch function. -/
private theorem epoch_mono_of_not_cross {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι) (q U : ℕ) :
    ∀ (i k : ℕ) (a b : ι), i < k → L[i]? = some a → L[k]? = some b →
      (decide (a ∉ crossSet L q U)) = true → (decide (b ∉ crossSet L q U)) = true →
      epochOf q U (firstPos L a) ≤ epochOf q U (firstPos L b) := by
  intro i k a b hik ha hb hna hnb
  rw [epochOf_firstPos_eq_of_not_cross L q U ha (of_decide_eq_true hna),
    epochOf_firstPos_eq_of_not_cross L q U hb (of_decide_eq_true hnb)]
  exact epochOf_mono q U (le_of_lt hik)

/-- Unpacking an epoch block: a block `inr e` comes from a read, non-crossing coordinate whose epoch is `e`. -/
private theorem epochBlk_eq_inr {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι) (q U : ℕ) {j : ι}
    {e : Fin (L.length + 1)} (h : epochBlk L q U j = Sum.inr e) :
    j ∈ L ∧ j ∉ crossSet L q U ∧ min (epochOf q U (firstPos L j)) L.length = e.val := by
  unfold epochBlk at h
  by_cases hc : j ∈ L ∧ j ∉ crossSet L q U
  · rw [if_pos hc] at h
    exact ⟨hc.1, hc.2, by simpa using congrArg Fin.val (Sum.inr_injective h)⟩
  · rw [if_neg hc] at h
    simp at h

theorem epochBlk_card {ι : Type*} [Fintype ι] [DecidableEq ι] (L : List ι) (q U : ℕ) (hq : 1 ≤ q)
    (hU : U < q) (b : ι ⊕ Fin (L.length + 1)) :
    (univ.filter (fun j => epochBlk L q U j = b)).card ≤ q := by
  rcases b with j0 | ⟨e, he⟩
  · -- singleton blocks
    have hsub : univ.filter (fun j => epochBlk L q U j = Sum.inl j0) ⊆ {j0} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      unfold epochBlk at hj
      by_cases hc : j ∈ L ∧ j ∉ crossSet L q U
      · rw [if_pos hc] at hj
        simp at hj
      · rw [if_neg hc] at hj
        exact Sum.inl_injective hj
    calc (univ.filter (fun j => epochBlk L q U j = Sum.inl j0)).card
        ≤ ({j0} : Finset ι).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton j0
      _ ≤ q := hq
  · -- an epoch block: its first positions lie in one window of length q
    -- T: the positions of epoch `e`; S: the coordinates of the block
    have hTcard : ((range L.length).filter (fun t => epochOf q U t = e)).card ≤ q := by
      have hsub : (range L.length).filter (fun t => epochOf q U t = e) ⊆
          Finset.Ico (e * q - U) (e * q - U + q) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have ht' : epochOf q U t = e := ht.2
        unfold epochOf at ht'
        have h1 := Nat.div_add_mod (t + U) q
        have h2 := Nat.mod_lt (t + U) (by omega : 0 < q)
        rw [ht', Nat.mul_comm] at h1
        rw [Finset.mem_Ico]
        constructor <;> omega
      calc ((range L.length).filter (fun t => epochOf q U t = e)).card
          ≤ (Finset.Ico (e * q - U) (e * q - U + q)).card := Finset.card_le_card hsub
        _ = q := by rw [Nat.card_Ico]; omega
    have hmap : (univ.filter (fun j => epochBlk L q U j = Sum.inr ⟨e, he⟩)).card ≤
        ((range L.length).filter (fun t => epochOf q U t = e)).card := by
      refine Finset.card_le_card_of_injOn (fun j => firstPos L j) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        obtain ⟨hjL, _, hval⟩ := epochBlk_eq_inr L q U hj.2
        have hlt : firstPos L j < L.length := List.idxOf_lt_length_iff.2 hjL
        have hle := epochOf_le_self hq hU (t := firstPos L j)
        have hEq : epochOf q U (firstPos L j) = e := by simp only at hval; omega
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, hEq⟩
      · intro j hj k hk hjk
        rw [Finset.mem_coe, Finset.mem_filter] at hj hk
        have hjL : j ∈ L := (epochBlk_eq_inr L q U hj.2).1
        have hkL : k ∈ L := (epochBlk_eq_inr L q U hk.2).1
        have hj' := get_firstPos L hjL
        have hk' := get_firstPos L hkL
        simp only at hjk
        rw [hjk] at hj'
        rw [hj'] at hk'
        exact Option.some_injective _ hk'
    calc (univ.filter (fun j => epochBlk L q U j = Sum.inr ⟨e, he⟩)).card
        ≤ ((range L.length).filter (fun t => epochOf q U t = e)).card := hmap
      _ ≤ q := hTcard

theorem hardwire_switches {ι St : Type*} [Fintype ι] [DecidableEq ι] (O : OMachine ι St) (q U : ℕ)
    (hq : 1 ≤ q) (hU : U < q) (c : ι → Bool) :
    switches (epochBlk O.reads q U) (O.hardwire (crossSet O.reads q U) c).reads + 2 ≤
      O.reads.length / q + 3 := by
  rw [OMachine.reads_hardwire]
  set L := O.reads with hLdef
  set R := L.filter (fun j => decide (j ∉ crossSet L q U)) with hRdef
  by_cases hne : R = []
  · rw [hne, switches_nil]
    have := Nat.zero_le (L.length / q)
    omega
  have hmem : ∀ a ∈ R, a ∈ L ∧ a ∉ crossSet L q U := by
    intro a ha
    rw [hRdef, List.mem_filter] at ha
    exact ⟨ha.1, of_decide_eq_true ha.2⟩
  have hmono : R.Pairwise (fun a b => epochOf q U (firstPos L a) ≤ epochOf q U (firstPos L b)) :=
    pairwise_filter_of_index (fun j => epochOf q U (firstPos L j)) (fun j => decide (j ∉ crossSet L q U)) L
      (fun i k a b hik ha hb hqa hqb => epoch_mono_of_not_cross L q U i k a b hik ha hb hqa hqb)
  have hfiber : ∀ a ∈ R, ∀ b ∈ R, epochOf q U (firstPos L a) = epochOf q U (firstPos L b) →
      epochBlk L q U a = epochBlk L q U b := by
    intro a ha b hb h
    obtain ⟨haL, hac⟩ := hmem a ha
    obtain ⟨hbL, hbc⟩ := hmem b hb
    unfold epochBlk
    rw [if_pos ⟨haL, hac⟩, if_pos ⟨hbL, hbc⟩]
    congr 1
    apply Fin.ext
    simp only
    rw [h]
  have hK : ∀ a ∈ R, epochOf q U (firstPos L a) < L.length / q + 2 := fun a ha =>
    epoch_firstPos_lt L q U hq hU (hmem a ha).1
  have h1 := switches_le_of_fiber (epochBlk L q U) (fun j => epochOf q U (firstPos L j)) R hfiber
  have h2 := switches_mono_le (fun j => epochOf q U (firstPos L j)) R (L.length / q + 2) hne hmono hK
  omega

end GwExponent.Algebra
