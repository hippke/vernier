-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs

/-!
# Part Lc: basic facts on the ladder run (package `LcLadderBasic`)

Statements (ladder `L : Ladder d K V`, data `x`):
* `lc_eval_zero`: `L.lcEval 0 x = L.bank 0`.
* `lc_eval_succ`: the stage-`(k+1)` evaluated set is the union of the children of the undeclared stage-`k` survivors
  if `k + 1 ≤ K` and the run has not stopped, else empty.
* `lc_state_snd_iff`: `(L.lcState k x).2 ↔ ∃ j ≤ k, L.lcAlarmAt j (L.lcEval j x) x` (the alarm flag accumulates).
* `lc_alarm_iff`: `L.alarm x ↔ ∃ j ≤ K, L.lcAlarmAt j (L.lcEval j x) x`.
* `lc_eval_gt`: `K < k → L.lcEval k x = ∅`.
* `lc_eval_sub_bank`: under `L.CapRule`, `L.lcEval k x ⊆ L.bank k`.
* `lc_lcFin_val`: `k ≤ K → (lcFin K k : ℕ) = k`; `lc_bank_false`: `k ≤ K → L.lcBank (lcGi k v false) = L.gate k v`;
  `lc_bank_true`: `k ≤ K → L.egate k v = some g → L.lcBank (lcGi k v true) = g`.
* `lc_mem_evalGates`: `i ∈ L.lcEvalGates x ↔ i.2.1 ∈ L.lcEval i.1 x ∧ (i.2.2 = true → (L.egate i.1 i.2.1).isSome)`.

Proof plans.
* `lc_eval_zero`, `lc_eval_succ`: `rfl` (unfold `Ladder.lcEval`, `Ladder.lcState`; `simp only` if needed).
* `lc_state_snd_iff`: induction on `k`; `k = 0`: `(lcState 0 x).2 = lcAlarmAt 0 (bank 0) x` (`rfl`), and
  `j ≤ 0 ↔ j = 0`. Step: `(lcState (k+1) x).2 = (lcState k x).2 ∨ lcAlarmAt (k+1) (lcEval (k+1) x) x` (`rfl`);
  IH and `Nat.le_succ_iff` (`j ≤ k+1 ↔ j ≤ k ∨ j = k+1`).
* `lc_alarm_iff`: `lc_state_snd_iff` at `k = K` (`Ladder.alarm` is `(lcState K x).2`).
* `lc_eval_gt`: write `k = k' + 1` with `K < k' + 1`; `lc_eval_succ`, the condition `k'+1 ≤ K` fails (`if_neg`).
* `lc_eval_sub_bank`: case `k = 0`: `lc_eval_zero`. Case `k+1`: in the `if` branch, `Finset.biUnion_subset` and
  `hR.1 k p : L.ch k p ⊆ L.bank (k+1)`; else `Finset.empty_subset`.
* `lc_lcFin_val`: `lcFin`, `Nat.min_eq_left`. `lc_bank_false`, `lc_bank_true`: unfold `Ladder.lcBank`, `lcGi`; the
  `Fin` coercion `((lcFin K k : Fin (K+1)) : ℕ) = k` turns `L.gate (lcFin K k) v` into `L.gate k v`
  (`congrArg`, `lc_lcFin_val`); `Option.getD_some`.
* `lc_mem_evalGates`: `Finset.mem_filter`, `Finset.mem_univ`, `true_and`.
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_eval_zero (x : Sp d) : L.lcEval 0 x = L.bank 0 := by
  rfl

open Classical in
theorem lc_eval_succ (k : ℕ) (x : Sp d) :
    L.lcEval (k + 1) x =
      if k + 1 ≤ K ∧ ¬ (L.stopEarly = true ∧ (L.lcState k x).2) then
        (L.lcSurv k (L.lcEval k x) x \ L.lcDeclared k (L.lcEval k x) x).biUnion (L.ch k)
      else ∅ := by
  rfl

theorem lc_state_snd_iff (k : ℕ) (x : Sp d) :
    (L.lcState k x).2 ↔ ∃ j ≤ k, L.lcAlarmAt j (L.lcEval j x) x := by
  induction k with
  | zero =>
    constructor
    · intro h; exact ⟨0, le_refl _, h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; exact h
  | succ k ih =>
    show ((L.lcState k x).2 ∨ L.lcAlarmAt (k + 1) (L.lcEval (k + 1) x) x) ↔ _
    rw [ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k + 1, le_refl _, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.le_succ_iff.mp hj with hj | hj
      · exact Or.inl ⟨j, hj, h⟩
      · subst hj; exact Or.inr h

theorem lc_alarm_iff (x : Sp d) : L.alarm x ↔ ∃ j ≤ K, L.lcAlarmAt j (L.lcEval j x) x := by
  exact L.lc_state_snd_iff K x

theorem lc_eval_gt {k : ℕ} (hk : K < k) (x : Sp d) : L.lcEval k x = ∅ := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [L.lc_eval_succ]
  simp only [show ¬ (k' + 1 ≤ K ∧ ¬ (L.stopEarly = true ∧ (L.lcState k' x).2)) from fun h => by omega, ite_false]

theorem lc_eval_sub_bank (hR : L.CapRule) (k : ℕ) (x : Sp d) : L.lcEval k x ⊆ L.bank k := by
  cases k with
  | zero => rw [L.lc_eval_zero]
  | succ k =>
    rw [L.lc_eval_succ]
    split_ifs
    · exact Finset.biUnion_subset.mpr (fun p _ => hR.1 k p)
    · exact Finset.empty_subset _

theorem lc_lcFin_val {k : ℕ} (hk : k ≤ K) : ((lcFin K k : Fin (K + 1)) : ℕ) = k := by
  simp [lcFin, hk]

theorem lc_bank_false {k : ℕ} (hk : k ≤ K) (v : V) :
    L.lcBank (lcGi k v false) = L.gate k v := by
  have h : ((lcFin K k : Fin (K + 1)) : ℕ) = k := lc_lcFin_val hk
  simp only [lcBank, lcGi, Bool.false_eq_true, ite_false]
  rw [h]

theorem lc_bank_true {k : ℕ} (hk : k ≤ K) {v : V} {g : Gate d} (hg : L.egate k v = some g) :
    L.lcBank (lcGi k v true) = g := by
  simp only [lcBank, lcGi, ite_true]
  have h : ((lcFin K k : Fin (K + 1)) : ℕ) = k := lc_lcFin_val hk
  rw [h, hg]
  rfl

theorem lc_mem_evalGates (x : Sp d) (i : LcIdx K V) :
    i ∈ L.lcEvalGates x ↔ i.2.1 ∈ L.lcEval i.1 x ∧ (i.2.2 = true → (L.egate i.1 i.2.1).isSome) := by
  simp [lcEvalGates]

end Ladder

end GwPaper.Lc
