-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderExh
import GwPaper.LcStaged

/-!
# Part Lc: the ladder is a positive-activation search (package `LcLadderSearch`)

Statements (under `L.CapRule`):
* `lc_ladder_staged`: there is a `StagedSearch` with bank `L.lcBank`, activation `L.lcAct`, alarm event
  `L.lcAlarmEv`, stage `i ↦ i.1`, evaluated set `L.lcEvalGates` and alarm `L.alarm`.
* `lc_ladder_search`: there is a `GwExponent.Search T` (the paper's model, used by `exponent_twelve`) with bank
  `L.lcBank`, activation `L.lcAct`, alarm event `L.lcAlarmEv`, alarm `↔ L.alarm`, and cost
  `T.cost x = #(L.lcEvalGates x)` (number of stage and early-alarm tests evaluated).

Proof plans.
* `lc_ladder_staged`: build the structure with `stage i := (i.1 : ℕ)`, `E := L.lcEvalGates`, `alarm := L.alarm`.
  `witness`: for `i = (k, v, b) ∈ L.lcEvalGates x` (`lc_mem_evalGates`: `v ∈ L.lcEval k x`, and `b = true →
  egate isSome`), the clause list of `L.lcAct i` is `L.lcAnc k v` (the `if` in `Ladder.lcAct` is false:
  `Option.isSome_iff_ne_none`); `lc_ladder_witness` (with `(k : ℕ) ≤ K`, `Fin.is_le`) gives the clause with stage
  `< k`. `alarm_witness`: `lc_ladder_alarm_witness`. `exhaustive`: `lc_ladder_exhaustive`.
* `lc_ladder_search`: `lc_staged_search` applied to the staged search of `lc_ladder_staged`; rewrite the equalities.
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_ladder_staged (hR : L.CapRule) :
    ∃ S : StagedSearch d (LcIdx K V), S.bank = L.lcBank ∧ S.act = L.lcAct ∧ S.alarmEv = L.lcAlarmEv ∧
      S.E = L.lcEvalGates ∧ (∀ x, S.alarm x ↔ L.alarm x) := by
  refine ⟨{ bank := L.lcBank, act := L.lcAct, alarmEv := L.lcAlarmEv, stage := fun i => (i.1 : ℕ),
            E := L.lcEvalGates, alarm := L.alarm, witness := ?_, alarm_witness := ?_,
            exhaustive := ?_ }, rfl, rfl, rfl, rfl, fun x => Iff.rfl⟩
  · intro x i hi
    obtain ⟨k, v, b⟩ := i
    have hi' := (L.lc_mem_evalGates x (k, v, b)).1 hi
    obtain ⟨hv, hb⟩ := hi'
    have hk : (k : ℕ) ≤ K := Nat.lt_succ_iff.1 k.is_lt
    obtain ⟨cl, hcl, hcl2⟩ := L.lc_ladder_witness hR x hk hv
    refine ⟨cl, ?_, fun j hj => ?_⟩
    · have hne : ¬ (b = true ∧ L.egate (k : ℕ) v = none) := by
        rintro ⟨h1, h2⟩
        have := hb h1
        rw [h2] at this
        simp at this
      unfold Ladder.lcAct
      simp only [hne, ite_false]
      exact hcl
    · exact hcl2 j hj
  · intro x hx
    exact L.lc_ladder_alarm_witness hR x ((fun h => h) hx)
  · intro x hx i hi
    exact L.lc_ladder_exhaustive hR x hx i hi

theorem lc_ladder_search (hR : L.CapRule) :
    ∃ T : Search d (LcIdx K V), T.bank = L.lcBank ∧ T.act = L.lcAct ∧ T.alarmEv = L.lcAlarmEv ∧
      (∀ x, T.alarm x ↔ L.alarm x) ∧ ∀ x, T.cost x = (L.lcEvalGates x).card := by
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := L.lc_ladder_staged hR
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := lc_staged_search S
  refine ⟨T, t1.trans h1, t2.trans h2, t3.trans h3, fun x => (t4 x).trans (h5 x), fun x => ?_⟩
  rw [t5, h4]

end Ladder

end GwPaper.Lc
