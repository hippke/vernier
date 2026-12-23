-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.CircInterp

/-!
# Layout of the arithmetisation of a Boolean circuit (package `AdtBoolLayout`, for ADT Prop 2.3)

Source: `ADT.md` Prop 2.3. List facts about `inGates`, `arGate`, `arList` (definitions in `AdtDefs`)
and prefix stability of the Boolean evaluation `bPre`.

Statements.
* `inGates_length`: `2 |ι|` gates; `inGates_getElem_even/odd`: gate `2q` is `x_q + 1`, gate `2q + 1` is `gate 2q · 1/2`
  (`q` = index in the enumeration `Fintype.equivFin ι`).
* `arGate_length`: every block has 4 gates; `arList_length`: `4 |gs|`;
  `arList_getElem`: gate `4k' + r` of `arList k gs` is gate `r` of the block `arGate (k + k') gs[k']`.
* `bPre_length`, `bPre_getD_stable`: wire values do not change when later wires are added;
  `bPre_getD_succ`: wire `t` of `bPre (t+1)` is `bStep` of `gs[t]` on `bPre t`.

Proof plan.
* `inGates_length`: `List.length_flatMap`, every image has length 2, `List.length_finRange`, `Finset.sum_const` /
  `List.sum_replicate` (or induction on `n` with `List.finRange_succ`).
* `inGates_getElem_*`: induction on `q` with `List.flatMap` = `List.flatten ∘ map`; or prove the general formula
  `(L.flatMap (fun p => [a p, b p]))[2q] = a L[q]` for any list `L` by induction on `L` (cases `q = 0`, `q+1`:
  `List.cons_append`, `List.getElem_cons_succ`, index arithmetic `2(q+1) = 2q + 2`), then `List.getElem_finRange`.
* `arGate_length`: `cases g <;> rfl`. `arList_length`: induction on `gs`, `List.length_append`, `ring`/`omega`.
* `arList_getElem`: induction on `gs` generalising `k, k'`; `k' = 0`: `List.getElem_append_left` (r < 4);
  `k' + 1`: `List.getElem_append_right` with `4 (k'+1) + r - 4 = 4 k' + r`, `k + (k'+1) = (k+1) + k'`.
* `bPre_length`: induction (`List.length_append`). `bPre_getD_stable`: induction on `t' - t` (as
  `CircInterp.pre_getD_of_lt`): `List.getD_append`. `bPre_getD_succ`: `bPre`, `List.getD_append_right`,
  `List.getElem?_eq_getElem`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entries of a flat map that sends each element `p` to the pair `[a p, b p]`, at even and odd indices. -/
private theorem flatMap_pair_getElem? {α β : Type*} (a b : α → β) :
    ∀ (L : List α) (q : ℕ),
      (L.flatMap fun p => [a p, b p])[2 * q]? = L[q]?.map a ∧
      (L.flatMap fun p => [a p, b p])[2 * q + 1]? = L[q]?.map b := by
  intro L
  induction L with
  | nil => intro q; simp
  | cons x L ih =>
    intro q
    cases q with
    | zero => simp
    | succ q =>
      constructor
      · rw [List.flatMap_cons, show 2 * (q + 1) = 2 + 2 * q by omega,
          List.getElem?_append_right (by simp)]
        simpa using (ih q).1
      · rw [List.flatMap_cons, show 2 * (q + 1) + 1 = 2 + (2 * q + 1) by omega,
          List.getElem?_append_right (by simp)]
        simpa using (ih q).2

theorem inGates_length : (inGates : List (Gate ι)).length = 2 * Fintype.card ι := by
  unfold inGates
  rw [List.length_flatMap]
  simp [mul_comm]

theorem inGates_getElem_even (q : Fin (Fintype.card ι)) (h : 2 * q.val < (inGates : List (Gate ι)).length) :
    (inGates : List (Gate ι))[2 * q.val] = Gate.add (.var ((Fintype.equivFin ι).symm q)) (.const 1) := by
  have key := (flatMap_pair_getElem? (fun p : Fin (Fintype.card ι) =>
      Gate.add (.var ((Fintype.equivFin ι).symm p)) (.const 1))
    (fun p : Fin (Fintype.card ι) => Gate.mul (.gate (2 * p.val)) (.const (1 / 2)))
    (List.finRange (Fintype.card ι)) q.val).1
  have hget : (inGates : List (Gate ι))[2 * q.val]? =
      some (Gate.add (.var ((Fintype.equivFin ι).symm q)) (.const 1)) := by
    unfold inGates
    rw [key]
    simp
  rw [List.getElem?_eq_getElem h] at hget
  exact Option.some_injective _ hget

theorem inGates_getElem_odd (q : Fin (Fintype.card ι)) (h : 2 * q.val + 1 < (inGates : List (Gate ι)).length) :
    (inGates : List (Gate ι))[2 * q.val + 1] = Gate.mul (.gate (2 * q.val)) (.const (1 / 2)) := by
  have key := (flatMap_pair_getElem? (fun p : Fin (Fintype.card ι) =>
      Gate.add (.var ((Fintype.equivFin ι).symm p)) (.const 1))
    (fun p : Fin (Fintype.card ι) => Gate.mul (.gate (2 * p.val)) (.const (1 / 2)))
    (List.finRange (Fintype.card ι)) q.val).2
  have hget : (inGates : List (Gate ι))[2 * q.val + 1]? =
      some (Gate.mul (.gate (2 * q.val)) (.const (1 / 2))) := by
    unfold inGates
    rw [key]
    simp
  rw [List.getElem?_eq_getElem h] at hget
  exact Option.some_injective _ hget

theorem arGate_length (k : ℕ) (g : BGate ι) : (arGate k g).length = 4 := by
  cases g <;> rfl

/-- Two indices that agree give the same list entry (proof-irrelevant form of `congrArg`). -/
private theorem getElem_idx_eq {α : Type*} {L : List α} {i j : ℕ} (hij : i = j) (hi : i < L.length)
    (hj : j < L.length) : L[i] = L[j] := by
  subst hij
  rfl

/-- Entries of `arGate` agree when the base index and the Boolean gate agree (dependent-type helper). -/
private theorem arGate_getElem_congr {a b : ℕ} {g g' : BGate ι} (hab : a = b) (hgg : g = g') {r : ℕ}
    (h1 : r < (arGate a g).length) (h2 : r < (arGate b g').length) :
    (arGate a g)[r] = (arGate b g')[r] := by
  subst hab
  subst hgg
  rfl

theorem arList_length (k : ℕ) (gs : List (BGate ι)) : (arList k gs).length = 4 * gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    simp only [arList, List.length_append, arGate_length, ih, List.length_cons]
    ring

theorem arList_getElem (k : ℕ) (gs : List (BGate ι)) {k' r : ℕ} (hk : k' < gs.length) (hr : r < 4)
    (h : 4 * k' + r < (arList k gs).length) :
    (arList k gs)[4 * k' + r] = (arGate (k + k') gs[k'])[r]'(by rw [arGate_length]; exact hr) := by
  induction gs generalizing k k' with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons g gs ih =>
    cases k' with
    | zero =>
      simp only [arList, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact List.getElem_append_left (by rw [arGate_length]; exact hr)
    | succ k' =>
      have hk' : k' < gs.length := by simp only [List.length_cons] at hk; omega
      have h' : 4 * k' + r < (arList (k + 1) gs).length := by
        simp only [arList, List.length_append, arGate_length, List.length_cons] at h
        rw [arList_length]
        omega
      have ih' := ih (k + 1) hk' h'
      have e : 4 * (k' + 1) + r - (arGate k g).length = 4 * k' + r := by
        rw [arGate_length]
        omega
      simp only [arList]
      rw [List.getElem_append_right (by rw [arGate_length]; omega)]
      exact (getElem_idx_eq e _ _).trans (ih'.trans (arGate_getElem_congr (by omega) rfl _ _))

theorem bPre_length (x : ι → Bool) (gs : List (BGate ι)) (t : ℕ) : (bPre x gs t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [bPre, ih]

theorem bPre_getD_stable (x : ι → Bool) (gs : List (BGate ι)) {k t t' : ℕ} (hk : k < t) (ht : t ≤ t') :
    (bPre x gs t').getD k false = (bPre x gs t).getD k false := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simp only [bPre]
    rw [List.getD_append (bPre x gs n) _ false k (by rw [bPre_length]; omega)]
    exact ih

theorem bPre_getD_succ (x : ι → Bool) (gs : List (BGate ι)) {t : ℕ} (ht : t < gs.length) :
    (bPre x gs (t + 1)).getD t false = bStep x (bPre x gs t) gs[t] := by
  simp only [bPre]
  rw [List.getD_append_right (bPre x gs t) _ false t (by rw [bPre_length])]
  simp [bPre_length, List.getElem?_eq_getElem ht]

end GwExponent.Algebra
