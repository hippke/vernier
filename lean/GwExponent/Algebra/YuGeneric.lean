-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuPower
import GwExponent.Algebra.YuNullTail

/-!
# Part Yu, package `YuGeneric`: generic upper bound (headline `yu_upper_generic`)

Source: THEOREM.md sect. 8, abstracted from the GW family: any finite bank of normalised PSD gates that "covers" a
signal family (every signal of the family has some gate with response at least `yuReq α π N`) gives, with
thresholds `yuThr α N`, an exhaustive search in the class of `exponent_twelve` (one-gate witnesses, constant-true
activations) with null alarm probability `≤ α`, detection probability `≥ π` for every covered signal, and cost equal
to the number of gates on every input.

Statement.
* `yu_upper_generic` (headline, generic version).

Proof plan.
* `S = yuOneShot bank`. `S.bank = bank`: `yu_oneShot_bank`. Structural conjuncts: `yu_oneShot_act`,
  `yu_oneShot_alarm_clauses`, `yu_oneShot_alarm_card`, `yu_oneShot_alarm_iff`, `yu_oneShot_cost`.
* Null: `t₀ = max 1 (log (2N/α))`, `yuThr α N = 4 t₀ + 1` (`rfl`/`unfold yuThr`); `yu_oneShot_null bank (le_max_left ..)`;
  then `ENNReal.ofReal_le_ofReal (yu_null_arith hα hN0 (Nat.cast_nonneg _) hN)`.
* Power: for `l ∈ L` take `i` from `hcov`, apply `yu_oneShot_power bank hπ0 hπ hb (s l) i`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem yu_upper_generic {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (bank : ι → Gate d)
    {N α π : ℝ} (hN0 : 0 < N) (hN : (Fintype.card ι : ℝ) ≤ N) (hα : 0 < α) (hπ0 : 0 ≤ π) (hπ : π < 1)
    (hb : ∀ i, (bank i).b = yuThr α N) {Λ : Type*} (L : Set Λ) (s : Λ → Sp d)
    (hcov : ∀ l ∈ L, ∃ i, yuReq α π N ≤ response (bank i) (s l)) :
    ∃ S : Search d ι, S.bank = bank ∧ (∀ i, (S.act i).clauses = {∅}) ∧
      (∀ cl ∈ S.alarmEv.clauses, cl.card = 1) ∧ S.alarmEv.clauses.card = Fintype.card ι ∧
      (∀ x, S.alarm x ↔ S.alarmEv.Holds S.bank 0 x) ∧ (∀ x, S.cost x = Fintype.card ι) ∧
      γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α ∧
      ∀ l ∈ L, ENNReal.ofReal π ≤ γ d {x | S.alarm (x + s l)} := by
  refine ⟨yuOneShot bank, yu_oneShot_bank bank, yu_oneShot_act bank, yu_oneShot_alarm_clauses bank,
    yu_oneShot_alarm_card bank, yu_oneShot_alarm_iff bank, yu_oneShot_cost bank, ?_, ?_⟩
  · -- null: the union bound over the gates, with threshold `t₀ = max 1 (log (2N/α))`
    have ht0 : (1 : ℝ) ≤ max 1 (Real.log (2 * N / α)) := le_max_left _ _
    have hb' : ∀ i, (bank i).b = 4 * max 1 (Real.log (2 * N / α)) + 1 := fun i => hb i
    refine (yu_oneShot_null bank ht0 hb').trans ?_
    exact ENNReal.ofReal_le_ofReal (yu_null_arith hα hN0 (Nat.cast_nonneg _) hN)
  · -- power: every covered signal is detected by its witnessing gate
    intro l hl
    obtain ⟨i, hi⟩ := hcov l hl
    exact yu_oneShot_power bank hπ0 hπ hb (s l) i hi

end GwExponent.Algebra
