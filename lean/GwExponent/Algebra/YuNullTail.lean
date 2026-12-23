-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuOneShot
import GwExponent.Stability.Tails

/-!
# Part Yu, package `YuNullTail`: false-alarm probability of the one-shot search

Source: THEOREM.md sect. 8 ("a union bound over O(T^6) ... power tests"). Ingredient: `score_tail`
(Stability/Tails.lean): `γ{4t < |F(x)|} ≤ 2 e^{-t}` for every gate and `t ≥ 1`.

Statement.
* `yu_oneShot_null`: if every gate of the bank has threshold `4 t₀ + 1` with `t₀ ≥ 1`, the alarm event of
  `yuOneShot bank` has null probability at most `card ι · 2 e^{-t₀}`.

Proof plan.
* Inclusion: `(yuOneShot bank).alarmEv.set _ 0 ⊆ ⋃ i, {x | 4 t₀ < |(bank i).score x|}`: a point of the alarm event
  has a clause `{i}` (`Finset.mem_image`) with `(bank i).Pass 0 x`, i.e. `4t₀ + 1 - 0 ≤ score`, hence
  `4 t₀ < score ≤ |score|` (`le_abs_self`). Unfold `PosEvent.set`, `PosEvent.Holds`, `Gate.Pass`, `yuOneShot`.
* `measure_mono`, `measure_iUnion_fintype_le`, then `score_tail (bank i) ht` termwise (`Finset.sum_le_sum`),
  `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`; convert `card • ofReal c = ofReal (card * c)`
  (`ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem yu_oneShot_null (bank : ι → Gate d) {t₀ : ℝ} (ht : 1 ≤ t₀) (hb : ∀ i, (bank i).b = 4 * t₀ + 1) :
    γ d ((yuOneShot bank).alarmEv.set (yuOneShot bank).bank 0) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-t₀))) := by
  /- Inclusion: a point of the alarm event has a singleton clause `{i}` whose gate passes at level 0, so
  `4 t₀ + 1 ≤ score`, hence `4 t₀ < |score i|`. -/
  have hsub : (yuOneShot bank).alarmEv.set (yuOneShot bank).bank 0 ⊆
      ⋃ i : ι, {x | 4 * t₀ < |(bank i).score x|} := by
    intro x hx
    obtain ⟨c, hc, hall⟩ := hx
    change c ∈ Finset.univ.image (fun i => ({i} : Finset ι)) at hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
    have hi : (bank i).Pass 0 x := hall i (Finset.mem_singleton_self i)
    unfold Gate.Pass at hi
    rw [hb i] at hi
    have h1 : 4 * t₀ < (bank i).score x := by linarith
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨i, lt_of_lt_of_le h1 (le_abs_self _)⟩
  calc γ d ((yuOneShot bank).alarmEv.set (yuOneShot bank).bank 0)
      ≤ γ d (⋃ i : ι, {x | 4 * t₀ < |(bank i).score x|}) := measure_mono hsub
    _ ≤ ∑ i : ι, γ d {x | 4 * t₀ < |(bank i).score x|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-t₀)) :=
        Finset.sum_le_sum fun i _ => score_tail (bank i) ht
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-t₀))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

end GwExponent.Algebra
