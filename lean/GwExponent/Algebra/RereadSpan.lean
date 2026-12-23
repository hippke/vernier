-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs

/-!
# Re-read spans and the random epoch offset (package `RereadSpan`)

Source: REREAD.md Thm 2 proof: "For an offset U in {0..q-1} put epoch boundaries at the times t ≡ U mod q. Let C_U be
the set of j whose reads lie in at least two epochs. j is in C_U only if a boundary lies in (min, max] of its read
times, an interval of w_j integers, so P_U(j ∈ C_U) ≤ w_j/q and E_U |C_U| ≤ W/q. Fix U with |C_U| ≤ W/q."

Statements (`L` the address list, positions = times; `epochOf q U t = (t + U)/q`).
* `firstPos_le_of_get`, `le_lastPos_of_get`: every position `t` with `L[t]? = some j` satisfies
  `firstPos L j ≤ t ≤ lastPos L j`; `get_firstPos`: `L[firstPos L j]? = some j` for `j ∈ L`.
* `epochOf_mono`: `t ≤ t' → epochOf q U t ≤ epochOf q U t'`.
* `card_cross_offsets_le`: for `f ≤ l`, at most `l - f` offsets `U < q` separate `f` and `l`.
* `sum_crossSet_le`: `∑_{U < q} |crossSet L q U| ≤ totalSpan L` (`1 ≤ q`).
* `exists_offset`: `∃ U < q, q · |crossSet L q U| ≤ totalSpan L`.

Proof plan.
* `firstPos_le_of_get`: `List.idxOf_le`-type facts: `List.idxOf_lt_length_iff`, `List.getElem_idxOf`, and
  `List.idxOf` is the least index (`List.idxOf_le_of_getElem`? if missing, induction on `L`).
  `le_lastPos_of_get`: `t` is in the filtered range, and `foldr max 0` dominates every member
  (`List.le_foldr_max`-style induction). `get_firstPos`: `List.getElem_idxOf`.
* `epochOf_mono`: `Nat.div_le_div_right`, `Nat.add_le_add_right`.
* `card_cross_offsets_le`: induction on `l` from `f`: the set for `(f, l+1)` is contained in the union of the set for
  `(f, l)` and `{U < q : (l + U)/q ≠ (l + 1 + U)/q}`; the latter has at most one element (`(l+1+U)/q ≠ (l+U)/q` iff
  `q ∣ l + 1 + U`, `Nat.succ_div`; two such `U < q` are congruent mod `q` hence equal). `Finset.card_union_le`.
* `sum_crossSet_le`: swap sums (`Finset.sum_comm` after writing `card` as `∑_j 1[j ∈ crossSet]`,
  `Finset.card_eq_sum_ones`, `Finset.sum_filter`); for each `j ∈ L` the inner count is `≤ lastPos - firstPos = span`
  (`card_cross_offsets_le` with `firstPos ≤ lastPos`, from `get_firstPos` and `le_lastPos_of_get`); for `j ∉ L` it is `0`.
* `exists_offset`: by contradiction, `q |C_U| > W` for all `U < q` sums to `q ∑ |C_U| > q W`, against
  `sum_crossSet_le` times `q` (or: the minimum is at most the average; `Finset.exists_le_of_sum_le`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [DecidableEq ι]

/-- The first index of `j` is at most every index `t` at which `j` occurs. -/
private theorem idxOf_le_of_getElem_q {κ : Type*} [DecidableEq κ] :
    ∀ (L : List κ) {j : κ} {t : ℕ}, L[t]? = some j → L.idxOf j ≤ t
  | [], _, _, h => by simp at h
  | a :: L, j, t, h => by
    cases t with
    | zero =>
      simp at h
      subst h
      simp
    | succ t =>
      simp only [List.getElem?_cons_succ] at h
      have ih := idxOf_le_of_getElem_q L h
      simp only [List.idxOf_cons]
      split <;> omega

/-- A member of a list of naturals is at most its `foldr max 0`. -/
private theorem le_foldr_max_q : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max_q l h) (le_max_right _ _)

/-- Two offsets `U, V < q` at which the epoch changes between `l` and `l + 1` are equal. -/
private theorem offset_step_card (q l : ℕ) :
    ((range q).filter (fun U => epochOf q U l ≠ epochOf q U (l + 1))).card ≤ 1 := by
  apply Finset.card_le_one.2
  have hdvd : ∀ V, (l + V) / q ≠ (l + 1 + V) / q → q ∣ l + 1 + V := by
    intro V hV
    have h1 : l + 1 + V = (l + V) + 1 := by omega
    rw [h1] at hV ⊢
    rw [Nat.succ_div] at hV
    by_contra hn
    simp [hn] at hV
  intro U hU U' hU'
  obtain ⟨hUr, hUe⟩ := Finset.mem_filter.1 hU
  obtain ⟨hU'r, hU'e⟩ := Finset.mem_filter.1 hU'
  have hm : U % q = U' % q :=
    Nat.ModEq.add_left_cancel' (l + 1)
      ((Nat.modEq_zero_iff_dvd.2 (hdvd U hUe)).trans (Nat.modEq_zero_iff_dvd.2 (hdvd U' hU'e)).symm)
  rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hUr), Nat.mod_eq_of_lt (Finset.mem_range.1 hU'r)] at hm

theorem firstPos_le_of_get (L : List ι) {j : ι} {t : ℕ} (ht : L[t]? = some j) : firstPos L j ≤ t := by
  exact idxOf_le_of_getElem_q L ht

theorem le_lastPos_of_get (L : List ι) {j : ι} {t : ℕ} (ht : L[t]? = some j) : t ≤ lastPos L j := by
  unfold lastPos
  apply le_foldr_max_q
  rw [List.mem_filter, List.mem_range]
  exact ⟨(List.getElem?_eq_some_iff.1 ht).1, by simpa using ht⟩

theorem get_firstPos (L : List ι) {j : ι} (hj : j ∈ L) : L[firstPos L j]? = some j := by
  exact List.getElem?_idxOf hj

theorem epochOf_mono (q U : ℕ) {t t' : ℕ} (h : t ≤ t') : epochOf q U t ≤ epochOf q U t' := by
  exact Nat.div_le_div_right (Nat.add_le_add_right h U)

theorem card_cross_offsets_le (q : ℕ) (hq : 1 ≤ q) {f l : ℕ} (hfl : f ≤ l) :
    ((range q).filter (fun U => epochOf q U f ≠ epochOf q U l)).card ≤ l - f := by
  induction l, hfl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have hsub : (range q).filter (fun U => epochOf q U f ≠ epochOf q U (l + 1)) ⊆
        (range q).filter (fun U => epochOf q U f ≠ epochOf q U l) ∪
          (range q).filter (fun U => epochOf q U l ≠ epochOf q U (l + 1)) := by
      intro U hU
      simp only [Finset.mem_filter, Finset.mem_union] at hU ⊢
      by_cases h : epochOf q U l = epochOf q U (l + 1)
      · exact Or.inl ⟨hU.1, fun e => hU.2 (e.trans h)⟩
      · exact Or.inr ⟨hU.1, h⟩
    calc ((range q).filter (fun U => epochOf q U f ≠ epochOf q U (l + 1))).card
        ≤ (((range q).filter (fun U => epochOf q U f ≠ epochOf q U l)) ∪
            ((range q).filter (fun U => epochOf q U l ≠ epochOf q U (l + 1)))).card :=
          Finset.card_le_card hsub
      _ ≤ ((range q).filter (fun U => epochOf q U f ≠ epochOf q U l)).card +
            ((range q).filter (fun U => epochOf q U l ≠ epochOf q U (l + 1))).card :=
          Finset.card_union_le _ _
      _ ≤ (l - f) + 1 := Nat.add_le_add ih (offset_step_card q l)
      _ = l + 1 - f := by omega

theorem sum_crossSet_le [Fintype ι] (L : List ι) (q : ℕ) (hq : 1 ≤ q) :
    ∑ U ∈ range q, (crossSet L q U).card ≤ totalSpan L := by
  unfold totalSpan
  calc ∑ U ∈ range q, (crossSet L q U).card
      = ∑ U ∈ range q, ∑ j : ι,
          (if j ∈ L ∧ epochOf q U (firstPos L j) ≠ epochOf q U (lastPos L j) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun U _ => ?_)
        rw [crossSet, Finset.card_filter]
    _ = ∑ j : ι, ∑ U ∈ range q,
          (if j ∈ L ∧ epochOf q U (firstPos L j) ≠ epochOf q U (lastPos L j) then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ j : ι, span L j := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [← Finset.card_filter]
        by_cases hj : j ∈ L
        · have hf : firstPos L j ≤ lastPos L j := le_lastPos_of_get L (get_firstPos L hj)
          rw [span, if_pos hj]
          refine le_trans (le_of_eq ?_) (card_cross_offsets_le q hq hf)
          exact congrArg Finset.card (Finset.filter_congr fun U _ => by simp [hj])
        · simp [span, hj]

theorem exists_offset [Fintype ι] (L : List ι) (q : ℕ) (hq : 1 ≤ q) :
    ∃ U, U < q ∧ q * (crossSet L q U).card ≤ totalSpan L := by
  obtain ⟨U, hU, h⟩ := Finset.exists_le_of_sum_le
    (f := fun U => q * (crossSet L q U).card) (g := fun _ => totalSpan L)
    ⟨0, Finset.mem_range.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)⟩ (by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left q (sum_crossSet_le L q hq))
  exact ⟨U, Finset.mem_range.1 hU, h⟩

end GwExponent.Algebra
