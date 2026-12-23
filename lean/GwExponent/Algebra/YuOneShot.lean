-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuOneShot`: structure of the exhaustive one-shot search

Source: THEOREM.md sect. 8 ("one-gate witnesses"), model sect. 1.

Statements (for any finite bank `bank : ι → Gate d`, `S = yuOneShot bank`):
* `yu_oneShot_bank`: `S.bank = bank`.
* `yu_oneShot_cost`: `S.cost x = card ι` for every input `x`.
* `yu_oneShot_act`: every activation event is the constant-true event `{∅}`.
* `yu_oneShot_alarm_clauses`: every clause of the alarm event has exactly one gate.
* `yu_oneShot_alarm_card`: the alarm event has `card ι` clauses.
* `yu_oneShot_alarm_iff`: `S.alarm x ↔ S.alarmEv.Holds S.bank 0 x` (the alarm is exactly the alarm event).
* `yu_oneShot_class`: `S` is in `yuClass S a c D` as soon as `card ι ≤ D^a`, `1 ≤ D^a`, `1 ≤ (log D)^c`.

Proof plan.
* `bank`, `act`: `rfl`.
* `cost`: `unfold Search.cost yuOneShot`; `Finset.length_toList`, `Finset.card_univ`.
* `alarm_clauses`: `Finset.mem_image` gives `cl = {i}`; `Finset.card_singleton`.
* `alarm_card`: `Finset.card_image_of_injective` with `Finset.singleton_injective`, `Finset.card_univ`.
* `alarm_iff`: `→`: from `⟨i, hi⟩` take the clause `{i}` (`Finset.mem_image_of_mem`), membership `Finset.mem_singleton`.
  `←`: a clause `c ∈ image` is `{i}`; `i ∈ {i}` gives `(bank i).Pass 0 x`.
* `class`: unfold `yuClass`; act clause count `card {∅} = 1 ≤ D^a`, width `card ∅ = 0 ≤ 1 ≤ (log D)^c`; alarm clause
  count by `alarm_card` and `hcard`; width `1 ≤ (log D)^c` by `alarm_clauses`. Casts with `Nat.cast_one`, `Nat.cast_zero`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-shot search evaluates the bank it was built from. -/
theorem yu_oneShot_bank (bank : ι → Gate d) : (yuOneShot bank).bank = bank := by
  rfl

/-- Every input costs exactly one evaluation per gate. -/
theorem yu_oneShot_cost (bank : ι → Gate d) (x : Sp d) : (yuOneShot bank).cost x = Fintype.card ι := by
  unfold Search.cost yuOneShot
  simp only [Finset.length_toList, Finset.card_univ]

/-- Every gate is activated by the empty clause only (constant-true activation). -/
theorem yu_oneShot_act (bank : ι → Gate d) (i : ι) : ((yuOneShot bank).act i).clauses = {∅} := by
  rfl

/-- The alarm event consists of singleton clauses only. -/
theorem yu_oneShot_alarm_clauses (bank : ι → Gate d) :
    ∀ cl ∈ (yuOneShot bank).alarmEv.clauses, cl.card = 1 := by
  intro cl hcl
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hcl
  exact Finset.card_singleton i

/-- The alarm event has one clause per gate. -/
theorem yu_oneShot_alarm_card (bank : ι → Gate d) :
    (yuOneShot bank).alarmEv.clauses.card = Fintype.card ι := by
  unfold yuOneShot
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- The alarm of the one-shot search is exactly its alarm event. -/
theorem yu_oneShot_alarm_iff (bank : ι → Gate d) (x : Sp d) :
    (yuOneShot bank).alarm x ↔ (yuOneShot bank).alarmEv.Holds (yuOneShot bank).bank 0 x := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨{i}, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun j hj => ?_⟩
    rw [Finset.mem_singleton] at hj
    subst hj
    exact hi
  · rintro ⟨c, hc, hall⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨i, hall i (Finset.mem_singleton_self i)⟩

/-- The one-shot search lies in the class `yuClass _ a c D` as soon as the gate count and the parameters fit. -/
theorem yu_oneShot_class (bank : ι → Gate d) {a c D : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ D ^ a)
    (h1 : 1 ≤ D ^ a) (hl : 1 ≤ Real.log D ^ c) : yuClass (yuOneShot bank) a c D := by
  have hc0 : (0 : ℝ) ≤ Real.log D ^ c := by linarith
  have hcount : ((yuOneShot bank).alarmEv.clauses.card : ℝ) = (Fintype.card ι : ℝ) := by
    rw [yu_oneShot_alarm_card]
  refine ⟨hcard, fun i => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [yu_oneShot_act, Finset.card_singleton]
    push_cast
    exact h1
  · intro cl hcl
    rw [yu_oneShot_act, Finset.mem_singleton] at hcl
    subst hcl
    simp only [Finset.card_empty, Nat.cast_zero]
    exact hc0
  · rw [hcount]
    exact hcard
  · intro cl hcl
    have h := yu_oneShot_alarm_clauses bank cl hcl
    rw [h, Nat.cast_one]
    exact hl

end GwExponent.Algebra
