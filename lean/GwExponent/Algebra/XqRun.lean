-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs

/-!
# Part Xq: the unconditional gates of a positive-activation search (package `XqRun`)

Source: `TREESHARED.md` sect. 4-5 (COMPOSE Thm 2.1 with a fail-assumed list `J0`),
specialised to the activation discipline of `GwExponent.Search`. Deterministic, per input:
* `xq_alarm_uncond`: if the alarm event has no empty clause, an alarm at `y` forces some UNCONDITIONAL gate
  (empty activation clause) to pass at `y`. (The first passing gate of the run has a witness clause of earlier
  evaluated passing gates, which must be empty.)
* `xq_uncond_le_cost`: outside the alarm event every unconditional gate is evaluated, so `#uncond ≤ cost`.
The unconditional gates play the role of COMPOSE's fail-assumed list `J0`.

Proof plan.
* `xq_alarm_uncond`: `S.alarm_witness y h` gives `c ∈ alarmEv.clauses` with all `j ∈ c` passing and in `run y`;
  `c ≠ ∅` (since `∅ ∉ clauses`), pick `j ∈ c` (`Finset.nonempty_iff_ne_empty`), so the predicate
  `P k := ∃ hk : k < (run y).length, ((run y).get ⟨k, hk⟩) passes` holds for the index of `j`
  (`List.mem_iff_get`). Let `k0 := Nat.find`. `S.witness y k0 hk0` gives `c' ∈ act(run[k0]).clauses` whose members
  pass and sit at indices `k' < k0` (`List.getElem?_eq_some_iff`), contradicting `Nat.find_min` unless `c' = ∅`
  (`Finset.eq_empty_iff_forall_notMem`). Hence `∅ ∈ act(run[k0]).clauses`, i.e. `run[k0] ∈ S.uncond`
  (`Finset.mem_filter`), and it passes.
* `xq_uncond_le_cost`: for `i ∈ uncond`, `(act i).xqHolds S.bank 0 x` with the empty clause (vacuous `∀`), so
  `i ∈ run x` (`S.exhaustive`); `uncond ⊆ (run x).toFinset`; `Finset.card_le_card`,
  `List.toFinset_card_of_nodup (S.run_nodup x)`; `cost = length`.
-/

open Finset

namespace GwExponent.Algebra

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem xq_alarm_uncond (S : XqSearch d ι) (hne : ∅ ∉ S.alarmEv.clauses) {y : Sp d} (h : S.alarm y) :
    ∃ i ∈ S.uncond, (S.bank i).Pass 0 y := by
  classical
  obtain ⟨c, hc, hall⟩ := S.alarm_witness y h
  have hcne : c.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hne hc
  obtain ⟨j, hj⟩ := hcne
  obtain ⟨hjp, hjrun⟩ := hall j hj
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hjrun
  -- the first index of the run whose gate passes
  let P : ℕ → Prop := fun k => ∃ hk : k < (S.run y).length, (S.bank ((S.run y).get ⟨k, hk⟩)).Pass 0 y
  have hP : ∃ k, P k := ⟨n.val, n.isLt, by rw [show (⟨n.val, n.isLt⟩ : Fin _) = n from rfl, hn]; exact hjp⟩
  obtain ⟨hk0, hpass0⟩ := Nat.find_spec hP
  obtain ⟨c', hc', hall'⟩ := S.witness y (Nat.find hP) hk0
  have hc'e : c' = ∅ := by
    by_contra hne'
    obtain ⟨j', hj'⟩ := Finset.ne_empty_iff_nonempty.mp hne'
    obtain ⟨_, k', hk'lt, hk'get⟩ := hall' j' hj'
    obtain ⟨hk'len, hk'eq⟩ := List.getElem?_eq_some_iff.mp hk'get
    have hPk' : P k' := by
      refine ⟨hk'len, ?_⟩
      have : (S.run y).get ⟨k', hk'len⟩ = j' := hk'eq
      rw [this]; exact (hall' j' hj').1
    exact Nat.find_min hP hk'lt hPk'
  subst hc'e
  refine ⟨(S.run y).get ⟨Nat.find hP, hk0⟩, ?_, hpass0⟩
  simp only [XqSearch.uncond, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hc'

theorem xq_uncond_le_cost (S : XqSearch d ι) {x : Sp d} (h : ¬ S.alarmEv.xqHolds S.bank 0 x) :
    S.uncond.card ≤ S.cost x := by
  classical
  have hsub : S.uncond ⊆ (S.run x).toFinset := by
    intro i hi
    simp only [XqSearch.uncond, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [List.mem_toFinset]
    exact S.exhaustive x h i ⟨∅, hi, by simp⟩
  calc S.uncond.card ≤ (S.run x).toFinset.card := Finset.card_le_card hsub
    _ = (S.run x).length := List.toFinset_card_of_nodup (S.run_nodup x)
    _ = S.cost x := rfl

end GwExponent.Algebra
