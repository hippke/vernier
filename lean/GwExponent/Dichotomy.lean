-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# First strong gate: the deterministic dichotomy

Fix noise `x` and signal `s`. Call gate `i` *weak* if its response is
`≤ θ`. Suppose (`hcouple`) every weak gate's score rises by at most `δ` from `x` to `x + s`. If the
search alarms on `x + s` then either all gates in the alarm witness are weak — then `x` lies in the
`δ`-relaxed alarm event — or some gate of the run is strong. In the latter case take the *first*
strong gate in the run order (`List.findIdx` / induction): its activation witness consists of
earlier, hence weak, passing gates, so `x` lies in its `δ`-relaxed activation event. Pure
combinatorics, no probability.
-/

namespace GwExponent

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dichotomy (S : Search d ι) (x s : Sp d) (θ δ : ℝ)
    (hcouple : ∀ i, response (S.bank i) s ≤ θ →
      (S.bank i).score (x + s) ≤ (S.bank i).score x + δ)
    (halarm : S.alarm (x + s)) :
    x ∈ S.alarmEv.set S.bank δ ∨
      ∃ i, θ < response (S.bank i) s ∧ x ∈ (S.act i).set S.bank δ := by
  classical
  obtain ⟨c, hc, hall⟩ := S.alarm_witness (x + s) halarm
  by_cases hweak : ∀ j ∈ c, response (S.bank j) s ≤ θ
  · left
    refine ⟨c, hc, fun j hj => ?_⟩
    obtain ⟨hpass, -⟩ := hall j hj
    have hc' := hcouple j (hweak j hj)
    unfold Gate.Pass at hpass ⊢
    linarith
  · right
    push Not at hweak
    obtain ⟨j0, hj0c, hj0⟩ := hweak
    obtain ⟨n0, hn0, hget0⟩ := List.getElem_of_mem (hall j0 hj0c).2
    have hex : ∃ k, ∃ j, (S.run (x + s))[k]? = some j ∧ θ < response (S.bank j) s :=
      ⟨n0, j0, by rw [List.getElem?_eq_getElem hn0, hget0], hj0⟩
    obtain ⟨jk, hjk, hstr⟩ := Nat.find_spec hex
    have hmin : ∀ k' < Nat.find hex, ∀ j', (S.run (x + s))[k']? = some j' →
        response (S.bank j') s ≤ θ := by
      intro k' hk' j' hj'
      by_contra hcon
      push Not at hcon
      exact Nat.find_min hex hk' ⟨j', hj', hcon⟩
    obtain ⟨hklt, hLk⟩ := List.getElem?_eq_some_iff.mp hjk
    have hget : (S.run (x + s)).get ⟨Nat.find hex, hklt⟩ = jk := by
      simpa [List.get_eq_getElem] using hLk
    obtain ⟨c', hc', hw⟩ := S.witness (x + s) (Nat.find hex) hklt
    rw [hget] at hc'
    refine ⟨jk, hstr, c', hc', fun j hj => ?_⟩
    obtain ⟨hpass, k', hk'lt, hk'get⟩ := hw j hj
    have hwk : response (S.bank j) s ≤ θ := hmin k' hk'lt j hk'get
    have hc2 := hcouple j hwk
    unfold Gate.Pass at hpass ⊢
    linarith

end GwExponent
