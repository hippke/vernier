-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Run blocks of a scan order (package `GaussRuns`)

Source: GE.md Thm 3.3 proof ("cut the coordinates, in scan order, into consecutive runs of ℓ coordinates:
`K ≤ 1 + N/ℓ` blocks"). Deviation: the runs cut the whole scan order (revealed coordinates included), so each block
has at most `ℓ` coordinates in total and hence at most `ℓ` non-revealed ones; the count `1 + N/ℓ` is the same.

Proof plan.
* `order_length_eq_card`: `List.Nodup.length_le_card`-free route: `order.toFinset = univ` (`hcov`),
  `List.toFinset_card_of_nodup`.
* `runBlk_card_le`: `List.idxOf` is injective on members of `order` (`List.idxOf_inj`), the image of the block-`b`
  coordinates lies in `Finset.Ico (b*ℓ) (b*ℓ + ℓ)` (`Nat.div_eq_iff`-type bounds `b ℓ ≤ i < b ℓ + ℓ`), card `ℓ`
  (`Finset.card_le_card_of_injOn`, `Nat.card_Ico`).
* `runBlk_switches`: for a `Nodup` list, `order.idxOf order[i] = i` (`List.Nodup.idxOf_getElem`); the adjacent pairs
  of `order.zip order.tail` are `(order[i], order[i+1])`, `i < len - 1`; the blocks differ only if `ℓ ∣ i + 1`
  (`Nat.succ_div`); so `switches ≤ #{i < len - 1 : ℓ ∣ i + 1} = (len - 1)/ℓ ≤ len/ℓ` (`Nat.card_multiples`-type count,
  `Nat.div_le_div_right`, `Nat.cast_div_le`). Induction on the list with an offset parameter is an alternative:
  generalise to `switches (fun j => (idxOf j + o)/ℓ)`.
-/

open Finset GwExponent.Streaming

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursion of `switches` at the head of a list with at least two entries. -/
private lemma switches_cons_cons_aux {α κ : Type*} [DecidableEq κ] (v : α → κ) (a b : α) (t : List α) :
    switches v (a :: b :: t) = (if v a = v b then 0 else 1) + switches v (b :: t) := by
  unfold switches
  by_cases h : v a = v b
  · simp [h]
  · simp [h, Nat.add_comm]

/-- Positions along a list: if the `i`-th entry has position `o + i`, the block counts telescope:
`switches + ⌊o/ℓ⌋ = ⌊(o + len - 1)/ℓ⌋` for a nonempty list. -/
private lemma switches_pos_aux {α : Type*} [DecidableEq α] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (F : α → ℕ) :
    ∀ (L : List α) (o : ℕ), (∀ i (h : i < L.length), F L[i] = o + i) → L ≠ [] →
      switches (fun j => F j / ℓ) L + o / ℓ = (o + L.length - 1) / ℓ
  | [], _, _, h => absurd rfl h
  | [a], o, hF, _ => by
      have ha : F a = o := by
        have h0 := hF 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        omega
      simp [switches]
  | a :: b :: t, o, hF, _ => by
      have ha : F a = o := by
        have h0 := hF 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        omega
      have hb : F b = o + 1 := by
        have h1 := hF 1 (by simp)
        rw [List.getElem_cons_succ, List.getElem_cons_zero] at h1
        omega
      have hIH := switches_pos_aux ℓ hℓ F (b :: t) (o + 1) (fun i h => by
        have h' := hF (i + 1) (by simp only [List.length_cons] at h ⊢; omega)
        rw [List.getElem_cons_succ] at h'
        omega) (by simp)
      have hlen : (o + (a :: b :: t).length - 1) / ℓ = (o + 1 + (b :: t).length - 1) / ℓ := by
        congr 1
        simp only [List.length_cons]
        omega
      rw [hlen, switches_cons_cons_aux]
      simp only [ha, hb]
      have hsucc : (o + 1) / ℓ = o / ℓ + (if ℓ ∣ o + 1 then 1 else 0) := Nat.succ_div
      split_ifs at hsucc ⊢ <;> omega

/-- Block switches depend only on which entries share a block. -/
private lemma switches_congr {α κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] (v : α → κ) (w : α → κ')
    (L : List α) (h : ∀ a b, v a = v b ↔ w a = w b) : switches v L = switches w L := by
  unfold switches
  exact congrArg List.length (List.filter_congr fun x _ => by simp [h])

theorem order_length_eq_card (order : List ι) (hnd : order.Nodup) (hcov : ∀ j, j ∈ order) :
    order.length = Fintype.card ι := by
  have h1 : order.toFinset = univ := by
    ext j
    simp [hcov j]
  rw [← List.toFinset_card_of_nodup hnd, h1, Finset.card_univ]

theorem runBlk_card_le (order : List ι) (hnd : order.Nodup) (hcov : ∀ j, j ∈ order) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (b : Fin (order.length + 1)) :
    (univ.filter (fun j => runBlk order ℓ j = b)).card ≤ ℓ := by
  have key : ∀ j, runBlk order ℓ j = b ↔ order.idxOf j / ℓ = b.val := fun j => by
    rw [Fin.ext_iff]
    exact Iff.rfl
  calc (univ.filter (fun j => runBlk order ℓ j = b)).card
      ≤ (Finset.Ico (b.val * ℓ) (b.val * ℓ + ℓ)).card := by
        apply Finset.card_le_card_of_injOn (fun j => order.idxOf j)
        · intro j hj
          have hj' : runBlk order ℓ j = b := by simpa using hj
          have hv : order.idxOf j / ℓ = b.val := (key j).1 hj'
          have hdiv := Nat.div_add_mod (order.idxOf j) ℓ
          have hmod := Nat.mod_lt (order.idxOf j) (show ℓ > 0 by omega)
          have hnn := Nat.zero_le (order.idxOf j % ℓ)
          rw [hv] at hdiv
          rw [Finset.mem_coe, Finset.mem_Ico]
          dsimp only
          constructor <;> nlinarith [mul_comm ℓ (b : ℕ)]
        · intro j hj k hk hjk
          exact (List.idxOf_inj (hcov j)).1 hjk
    _ = ℓ := by simp

theorem runBlk_switches (order : List ι) (hnd : order.Nodup) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (switches (runBlk order ℓ) order : ℝ) ≤ (order.length : ℝ) / ℓ := by
  by_cases hne : order = []
  · subst hne
    simp [switches]
  have hF : ∀ i (h : i < order.length), order.idxOf order[i] = 0 + i := fun i h => by
    rw [Nat.zero_add]
    exact hnd.idxOf_getElem i h
  have hcong : switches (runBlk order ℓ) order = switches (fun j => order.idxOf j / ℓ) order :=
    switches_congr _ _ order fun a b => by
      rw [Fin.ext_iff]
      exact Iff.rfl
  have hnat : switches (runBlk order ℓ) order ≤ order.length / ℓ := by
    rw [hcong]
    have key := switches_pos_aux ℓ hℓ (fun j => order.idxOf j) order 0 hF hne
    simp only [Nat.zero_div, add_zero, zero_add] at key
    rw [key]
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  calc (switches (runBlk order ℓ) order : ℝ) ≤ ((order.length / ℓ : ℕ) : ℝ) := by exact_mod_cast hnat
    _ ≤ (order.length : ℝ) / ℓ := Nat.cast_div_le

end GwExponent.Algebra
