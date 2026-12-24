-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs

/-!
# Sd: list sums versus `Finset` sums over `Fin l.length`, and rational casts (package)

Bridges the list-recursive sums of the checker (`sdSumN`, `sdSumZ`, `List.filter`) to the `Finset`
sums over `Fin L` in `S2CertAt`, and casts of the `mkRat` fields of `SdEdge.toEdgeQ`.

Proof plans:
* `sdSumN_eq`, `sdSumZ_eq`: induction on the list; `simp [sdSumN, List.map, List.sum_cons]`.
* `sdSumN_cast`: `sdSumN_eq` + `Nat.cast_list_sum`, `List.map_map`.
* `sd_sum_get`: induction on `l`; `Fin.sum_univ_succ`, `List.get_cons_zero`, `List.get_cons_succ`
  (or Mathlib's `List.sum_ofFn` with `List.ofFn_get` / `Fin.sum_univ_get`).
* `sd_sum_filter_get`: rewrite the filtered sum as `∑ k, if p (l.get k) then f (l.get k) else 0`
  (`Finset.sum_filter`), apply `sd_sum_get` to `fun x => if p x then f x else 0`, then
  `List.sum_map_ite`/induction: `((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum`
  (induction on `l`, `List.filter_cons`, split on `p x`).
* `sd_sum_getD_filter_ge` / `_le` / `_all`: with `hl : l.length = K`, `subst`; induction on `l` generalising
  `r` (or: `Finset.sum_filter` + `Fin.sum_univ_eq_sum_range` (`∑ i : Fin n, f i = ∑ i ∈ range n, f i`),
  `Finset.sum_range_succ`, `List.drop`/`List.take` with `List.getD_eq_getElem`, `List.sum_drop_add_sum_take`-type
  splitting `(l.map f).sum = (l.take r).sum + (l.drop r).sum` (`List.sum_take_add_sum_drop`)).
* `sd_suffix_split`: `Finset.sum_filter` on all three sums; pointwise: for each `l`, the indicator of
  `r ≤ b` minus that of `r + 1 ≤ a` is that of `a ≤ r ∧ r ≤ b` because `a l ≤ b l` (`split_ifs; omega`);
  `Finset.sum_sub_distrib`.
* `sdSufRhsB_eq`, `sdUmissB_eq`: induction on `bins`; `List.flatten_cons`, and the append lemma
  `sdSumZ f (l₁ ++ l₂) = sdSumZ f l₁ + sdSumZ f l₂` (induction on `l₁`; or via `sdSumZ_eq`, `List.map_append`,
  `List.sum_append`).
* `sd_mkRat_cast`: `Rat.mkRat_eq_div`, `Rat.cast_div`, `Rat.cast_intCast`, `Rat.cast_natCast`.
-/

open Finset



namespace GwPaper.Sg

theorem sdSumN_eq {α : Type} (f : α → ℕ) (l : List α) : sdSumN f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sdSumN, ih]

theorem sdSumZ_eq {α : Type} (f : α → ℤ) (l : List α) : sdSumZ f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sdSumZ, ih]

theorem sdSumN_cast {α : Type} (f : α → ℕ) (l : List α) :
    ((sdSumN f l : ℕ) : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  rw [sdSumN_eq, Nat.cast_list_sum, List.map_map]
  rfl

theorem sdSumZ_cast {α : Type} (f : α → ℤ) (l : List α) :
    ((sdSumZ f l : ℤ) : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  rw [sdSumZ_eq, Int.cast_list_sum, List.map_map]
  rfl

theorem sd_sum_get {α : Type} (l : List α) (f : α → ℝ) :
    ∑ k : Fin l.length, f (l.get k) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have e := Fin.sum_univ_succ (n := xs.length) (fun k => f ((x :: xs).get k))
    simp only [List.get_cons_zero] at e
    rw [List.map_cons, List.sum_cons, ← ih]
    exact e

private theorem sd_filter_map_eq {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x = true then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]

theorem sd_sum_filter_get {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin l.length => p (l.get k) = true), f (l.get k) =
      ((l.filter p).map f).sum := by
  rw [Finset.sum_filter, sd_filter_map_eq]
  exact sd_sum_get l (fun x => if p x = true then f x else 0)

private theorem sd_getD_fin (l : List ℕ) (j : Fin l.length) :
    ((l.getD j 0 : ℕ) : ℝ) = ((l.get j : ℕ) : ℝ) := by
  rw [List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]

theorem sd_sum_getD_all (l : List ℕ) (K : ℕ) (hl : l.length = K) :
    ∑ j : Fin K, ((l.getD j 0 : ℕ) : ℝ) = ((sdSumN id l : ℕ) : ℝ) := by
  subst hl
  have h := sd_sum_get l (fun x : ℕ => (x : ℝ))
  rw [sdSumN_cast id l]
  simp only [id]
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  exact sd_getD_fin l j

private theorem sd_aux_ge (l : List ℕ) (r : ℕ) :
    ∑ j ∈ range l.length, (if r ≤ j then ((l.getD j 0 : ℕ) : ℝ) else 0) =
      ((l.drop r).map (fun x : ℕ => (x : ℝ))).sum := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases r with
    | zero =>
      have h := ih 0
      simp only [Nat.zero_le, ↓reduceIte, List.drop_zero, List.getD_cons_succ, List.getD_cons_zero,
        le_refl, List.map_cons, List.sum_cons] at h ⊢
      rw [add_comm, h]
    | succ r' =>
      have h := ih r'
      have hz : ¬ (r' + 1 ≤ 0) := by omega
      have hs : ∀ j : ℕ, (r' + 1 ≤ j + 1) ↔ (r' ≤ j) := fun j => by omega
      rw [if_neg hz, add_zero, List.drop_succ_cons]
      simp only [hs, List.getD_cons_succ]
      exact h

private theorem sd_aux_le (l : List ℕ) (r : ℕ) :
    ∑ j ∈ range l.length, (if j ≤ r then ((l.getD j 0 : ℕ) : ℝ) else 0) =
      ((l.take (r + 1)).map (fun x : ℕ => (x : ℝ))).sum := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases r with
    | zero => simp
    | succ r' =>
      have h := ih r'
      have hs : ∀ j : ℕ, (j + 1 ≤ r' + 1) ↔ (j ≤ r') := fun j => by omega
      rw [if_pos (Nat.zero_le (r' + 1)), List.take_succ_cons, List.map_cons, List.sum_cons]
      simp only [hs, List.getD_cons_succ, List.getD_cons_zero]
      rw [h, add_comm]

theorem sd_sum_getD_filter_ge (l : List ℕ) (K : ℕ) (hl : l.length = K) (r : Fin K) :
    ∑ j ∈ univ.filter (fun j : Fin K => r ≤ j), ((l.getD j 0 : ℕ) : ℝ) =
      ((sdSumN id (l.drop r) : ℕ) : ℝ) := by
  subst hl
  rw [Finset.sum_filter]
  have h1 : ∑ j : Fin l.length, (if r ≤ j then ((l.getD j 0 : ℕ) : ℝ) else 0) =
      ∑ i ∈ range l.length, (if (r : ℕ) ≤ i then ((l.getD i 0 : ℕ) : ℝ) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if (r : ℕ) ≤ i then ((l.getD i 0 : ℕ) : ℝ) else 0) l.length]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [h1, sd_aux_ge l (r : ℕ), sdSumN_cast id (l.drop r)]
  rfl

theorem sd_sum_getD_filter_le (l : List ℕ) (K : ℕ) (hl : l.length = K) (r : Fin K) :
    ∑ j ∈ univ.filter (fun j : Fin K => j ≤ r), ((l.getD j 0 : ℕ) : ℝ) =
      ((sdSumN id (l.take ((r : ℕ) + 1)) : ℕ) : ℝ) := by
  subst hl
  rw [Finset.sum_filter]
  have h1 : ∑ j : Fin l.length, (if j ≤ r then ((l.getD j 0 : ℕ) : ℝ) else 0) =
      ∑ i ∈ range l.length, (if i ≤ (r : ℕ) then ((l.getD i 0 : ℕ) : ℝ) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i ≤ (r : ℕ) then ((l.getD i 0 : ℕ) : ℝ) else 0) l.length]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [h1, sd_aux_le l (r : ℕ), sdSumN_cast id (l.take ((r : ℕ) + 1))]
  rfl

theorem sd_suffix_split {L : ℕ} (a b : Fin L → ℕ) (f : Fin L → ℝ) (hab : ∀ l, a l ≤ b l) (r : ℕ) :
    ∑ l ∈ univ.filter (fun l => r ≤ b l), f l - ∑ l ∈ univ.filter (fun l => r + 1 ≤ a l), f l =
      ∑ l ∈ univ.filter (fun l => a l ≤ r ∧ r ≤ b l), f l := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have h := hab l
  split_ifs <;> first | (exfalso; omega) | simp

private theorem sdSumZ_append {α : Type} (f : α → ℤ) (l₁ l₂ : List α) :
    sdSumZ f (l₁ ++ l₂) = sdSumZ f l₁ + sdSumZ f l₂ := by
  rw [sdSumZ_eq, sdSumZ_eq, sdSumZ_eq, List.map_append, List.sum_append]

private theorem sdSumN_append {α : Type} (f : α → ℕ) (l₁ l₂ : List α) :
    sdSumN f (l₁ ++ l₂) = sdSumN f l₁ + sdSumN f l₂ := by
  rw [sdSumN_eq, sdSumN_eq, sdSumN_eq, List.map_append, List.sum_append]

theorem sdSufRhsB_eq (bins : List (List SdEdge)) (r : ℕ) :
    sdSufRhsB bins r = sdSufRhs bins.flatten r := by
  induction bins with
  | nil => simp [sdSufRhsB, sdSufRhs, sdSumZ]
  | cons bin rest ih =>
    rw [List.flatten_cons]
    unfold sdSufRhsB at ih ⊢
    unfold sdSufRhs at ih ⊢
    rw [sdSumZ, ih, sdSumZ_append]

theorem sdUmissB_eq (bins : List (List SdEdge)) :
    sdUmissB bins = sdSumN (fun e : SdEdge => e.wN * e.uN) bins.flatten := by
  induction bins with
  | nil => simp [sdUmissB, sdSumN]
  | cons bin rest ih =>
    rw [List.flatten_cons]
    unfold sdUmissB at ih ⊢
    rw [sdSumN, ih, sdSumN_append]

theorem sd_mkRat_cast (z : ℤ) (d : ℕ) (hd : 0 < d) : (((mkRat z d : ℚ)) : ℝ) = (z : ℝ) / d := by
  rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

end GwPaper.Sg
