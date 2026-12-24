-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcLadderDecl

/-!
# Part Lc: every alarm of the ladder is witnessed by a clause of the alarm event (package `LcLadderAlarm`)

Statements (under `L.CapRule`):
* `lc_alarmAt_witness`: an alarm raised at a stage `j ≤ K` (declaration, early alarm, or final survivor) gives a
  clause of `L.lcAlarmEv` whose gates pass at `x` and are evaluated.
* `lc_ladder_alarm_witness`: the same for `L.alarm x`.
* `lc_alarmAt_holds`: an alarm raised at a stage `j ≤ K` implies `L.lcAlarmEv.Holds L.lcBank 0 x`.

Proof plans.
* `lc_alarmAt_witness`: unfold `Ladder.lcAlarmAt`; three cases.
  (a) declaration: `lc_decl_witness`; the clause lies in `(Finset.range (K+1)).biUnion L.lcDeclCl`
  (`Finset.mem_range`, `j < K + 1`), part of `L.lcAlarmEv.clauses` (`Finset.mem_union`).
  (b) early alarm `v ∈ L.lcEval j x`, `L.egate j v = some g`, `g.Pass 0 x`: `lc_ladder_witness` gives `cl`;
  `insert (lcGi j v true) cl ∈ L.lcEFull j v` (`Option.isSome_some`, `if_pos`, `Finset.mem_image`), `v ∈ L.bank j`
  (`lc_eval_sub_bank`); the new gate passes by `lc_bank_true` and is evaluated by `lc_mem_evalGates`
  (`Option.isSome`, `lc_lcFin_val`).
  (c) `j = K`, `v ∈ L.lcSurv K (L.lcEval K x) x`: the full chain `insert (lcGi K v false) cl` lies in
  `(L.bank K).biUnion (L.lcFull K)`; `lc_bank_false`, `lc_mem_evalGates`.
* `lc_ladder_alarm_witness`: `lc_alarm_iff` and `lc_alarmAt_witness`.
* `lc_alarmAt_holds`: from `lc_alarmAt_witness` drop the evaluation part (`PosEvent.Holds`).
-/

open GwExponent

namespace GwPaper.Lc

namespace Ladder

variable {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)

theorem lc_alarmAt_witness (hR : L.CapRule) (x : Sp d) {j : ℕ} (hj : j ≤ K)
    (h : L.lcAlarmAt j (L.lcEval j x) x) :
    ∃ cl ∈ L.lcAlarmEv.clauses, ∀ i ∈ cl, (L.lcBank i).Pass 0 x ∧ i ∈ L.lcEvalGates x := by
  classical
  have hjmem : ((lcFin K j : Fin (K + 1)) : ℕ) = j := lc_lcFin_val hj
  have hjlt : j < K + 1 := by omega
  -- the gate `lcGi j v b` is evaluated when `v` is evaluated
  have hev : ∀ v, v ∈ L.lcEval j x → lcGi (K := K) j v false ∈ L.lcEvalGates x := by
    intro v hv
    rw [L.lc_mem_evalGates]
    refine ⟨?_, fun h => by simp [lcGi] at h⟩
    show v ∈ L.lcEval ((lcFin K j : Fin (K + 1)) : ℕ) x
    rw [hjmem]; exact hv
  unfold Ladder.lcAlarmAt at h
  rcases h with hD | ⟨v, hv, g, hg, hp⟩ | ⟨hjK, hS⟩
  · obtain ⟨cl, hcl, h⟩ := L.lc_decl_witness hR x hj hD
    refine ⟨cl, ?_, h⟩
    simp only [Ladder.lcAlarmEv, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    exact Or.inr ⟨j, hjlt, hcl⟩
  · obtain ⟨cl, hcl, hall⟩ := L.lc_ladder_witness hR x hj hv
    have hmem : insert (lcGi j v true) cl ∈ L.lcEFull j v := by
      unfold Ladder.lcEFull
      have hs : (L.egate j v).isSome = true := by rw [hg]; rfl
      simp only [hs, ite_true]
      exact Finset.mem_image.2 ⟨cl, hcl, rfl⟩
    refine ⟨insert (lcGi j v true) cl, ?_, ?_⟩
    · simp only [Ladder.lcAlarmEv, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inl (Or.inr ⟨j, hjlt, v, L.lc_eval_sub_bank hR j x hv, hmem⟩)
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · refine ⟨?_, ?_⟩
        · rw [L.lc_bank_true hj hg]; exact hp
        · rw [L.lc_mem_evalGates]
          refine ⟨?_, fun _ => by
            show (L.egate ((lcFin K j : Fin (K + 1)) : ℕ) v).isSome = true
            rw [hjmem, hg]; rfl⟩
          show v ∈ L.lcEval ((lcFin K j : Fin (K + 1)) : ℕ) x
          rw [hjmem]; exact hv
      · exact ⟨(hall i hi).1, (hall i hi).2.1⟩
  · subst hjK
    obtain ⟨v, hv⟩ := hS
    have hv' : v ∈ L.lcEval j x ∧ (L.gate j v).Pass 0 x := by
      simpa [Ladder.lcSurv, Finset.mem_filter] using hv
    obtain ⟨cl, hcl, hall⟩ := L.lc_ladder_witness hR x hj hv'.1
    have hmem : insert (lcGi j v false) cl ∈ L.lcFull j v :=
      Finset.mem_image.2 ⟨cl, hcl, rfl⟩
    refine ⟨insert (lcGi j v false) cl, ?_, ?_⟩
    · simp only [Ladder.lcAlarmEv, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inl (Or.inl ⟨v, L.lc_eval_sub_bank hR j x hv'.1, hmem⟩)
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨by rw [L.lc_bank_false hj]; exact hv'.2, hev v hv'.1⟩
      · exact ⟨(hall i hi).1, (hall i hi).2.1⟩

theorem lc_ladder_alarm_witness (hR : L.CapRule) (x : Sp d) (h : L.alarm x) :
    ∃ cl ∈ L.lcAlarmEv.clauses, ∀ i ∈ cl, (L.lcBank i).Pass 0 x ∧ i ∈ L.lcEvalGates x := by
  obtain ⟨j, hj, h⟩ := (L.lc_alarm_iff x).1 h
  exact L.lc_alarmAt_witness hR x hj h

theorem lc_alarmAt_holds (hR : L.CapRule) (x : Sp d) {j : ℕ} (hj : j ≤ K)
    (h : L.lcAlarmAt j (L.lcEval j x) x) : L.lcAlarmEv.Holds L.lcBank 0 x := by
  obtain ⟨cl, hcl, h⟩ := L.lc_alarmAt_witness hR x hj h
  exact ⟨cl, hcl, fun i hi => (h i hi).1⟩

end Ladder

end GwPaper.Lc
