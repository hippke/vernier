-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderAlarm

/-!
# Part Lc: outside the alarm event the ladder evaluates every activated gate (package `LcLadderExh`)

Statements (under `L.CapRule`, at an input `x` where the alarm event `L.lcAlarmEv` does not hold):
* `lc_eval_of_chain`: for `k ≤ K`, if some ancestor chain of `v` at stage `k` passes at `x`, then
  `v ∈ L.lcEval k x`. (No declaration and no early stop happen, so every passing template is a parent.)
* `lc_ladder_exhaustive`: every gate `i` whose activation event `L.lcAct i` holds at `x` is evaluated.

Proof plans.
* `lc_eval_of_chain`: induction on `k`. `k = 0`: `lc_mem_anc_zero` gives `v ∈ L.bank 0 = L.lcEval 0 x`.
  Step `k + 1 ≤ K`: `lc_mem_anc_succ` gives `p ∈ L.bank k`, `v ∈ L.ch k p`, `cl = insert (lcGi k p false) cl'` with
  `cl'` passing (IH: `p ∈ L.lcEval k x`) and `(L.lcBank (lcGi k p false)).Pass 0 x`, i.e. `(L.gate k p).Pass 0 x`
  (`lc_bank_false`). So `p ∈ L.lcSurv k (L.lcEval k x) x`. Not declared: otherwise
  `(L.lcDeclared k _ x).Nonempty` and `lc_alarmAt_holds` (case declaration of `Ladder.lcAlarmAt`) contradicts `hno`.
  Not stopped: `(L.lcState k x).2` would give (`lc_state_snd_iff`) an alarm at some `j ≤ k ≤ K`, again
  `lc_alarmAt_holds`. Hence the `if` branch of `lc_eval_succ` and `Finset.mem_biUnion` give `v ∈ L.lcEval (k+1) x`.
* `lc_ladder_exhaustive`: write `i = (k', v, b)` with `k := (k' : ℕ) ≤ K` (`Fin.is_le`). The activation clause list is
  `∅` if `b = true ∧ egate = none` (then `PosEvent.Holds` is false: `Finset.not_mem_empty`), otherwise
  `L.lcAnc k v`; so a passing chain exists and `lc_eval_of_chain` gives `v ∈ L.lcEval k' x`; for `b = true`,
  `(L.egate k' v).isSome` from `egate ≠ none` (`Option.isSome_iff_ne_none`). Conclude with `lc_mem_evalGates`.
  Note `lcGi`-indices in `lcAnc` use `lcFin K j`; only the bank value matters (`lc_bank_false`).
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_eval_of_chain (hR : L.CapRule) (x : Sp d) (hno : ¬ L.lcAlarmEv.Holds L.lcBank 0 x)
    {k : ℕ} (hk : k ≤ K) {v : V}
    (hch : ∃ cl ∈ L.lcAnc k v, ∀ i ∈ cl, (L.lcBank i).Pass 0 x) : v ∈ L.lcEval k x := by
  classical
  induction k generalizing v with
  | zero =>
    obtain ⟨cl, hcl, _⟩ := hch
    have h0 := ((L.lc_mem_anc_zero v cl).1 hcl).1
    rw [L.lc_eval_zero]; exact h0
  | succ k ih =>
    obtain ⟨cl, hcl, hpass⟩ := hch
    obtain ⟨p, hp, hv, cl', hcl', rfl⟩ := (L.lc_mem_anc_succ k v cl).1 hcl
    have hkK : k ≤ K := by omega
    have hpE : p ∈ L.lcEval k x :=
      ih hkK ⟨cl', hcl', fun i hi => hpass i (Finset.mem_insert_of_mem hi)⟩
    have hp0 : (L.lcBank (lcGi k p false)).Pass 0 x := hpass _ (Finset.mem_insert_self _ _)
    rw [L.lc_bank_false hkK] at hp0
    have hS : p ∈ L.lcSurv k (L.lcEval k x) x := by
      unfold Ladder.lcSurv
      exact Finset.mem_filter.2 ⟨hpE, hp0⟩
    have hnd : p ∉ L.lcDeclared k (L.lcEval k x) x := by
      intro hd
      exact hno (L.lc_alarmAt_holds hR x hkK (Or.inl ⟨p, hd⟩))
    have hns : ¬ (L.stopEarly = true ∧ (L.lcState k x).2) := by
      rintro ⟨_, hs⟩
      obtain ⟨j, hj, hA⟩ := (L.lc_state_snd_iff k x).1 hs
      exact hno (L.lc_alarmAt_holds hR x (by omega) hA)
    rw [L.lc_eval_succ, if_pos ⟨hk, hns⟩]
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_sdiff.2 ⟨hS, hnd⟩, hv⟩

theorem lc_ladder_exhaustive (hR : L.CapRule) (x : Sp d) (hno : ¬ L.lcAlarmEv.Holds L.lcBank 0 x)
    (i : LcIdx K V) (hi : (L.lcAct i).Holds L.lcBank 0 x) : i ∈ L.lcEvalGates x := by
  classical
  obtain ⟨k', v, b⟩ := i
  obtain ⟨cl, hcl, hpass⟩ := hi
  have hk : (k' : ℕ) ≤ K := Nat.lt_succ_iff.1 k'.is_lt
  have hcl' : cl ∈ L.lcAnc (k' : ℕ) v ∧ ¬ (b = true ∧ L.egate (k' : ℕ) v = none) := by
    unfold Ladder.lcAct at hcl
    split_ifs at hcl with h
    · simp at hcl
    · exact ⟨hcl, h⟩
  have hev : v ∈ L.lcEval (k' : ℕ) x := L.lc_eval_of_chain hR x hno hk ⟨cl, hcl'.1, hpass⟩
  rw [L.lc_mem_evalGates]
  refine ⟨hev, fun hb => ?_⟩
  subst hb
  rw [Option.isSome_iff_ne_none]
  intro hn
  exact hcl'.2 ⟨rfl, hn⟩

end Ladder

end GwPaper.Lc
