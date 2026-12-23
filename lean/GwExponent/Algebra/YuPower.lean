-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuOneShot
import GwExponent.Algebra.YuThr
import GwExponent.Algebra.YuSignalTail

/-!
# Part Yu, package `YuPower`: detection probability of the one-shot search

Source: THEOREM.md sect. 8. If the bank has thresholds `yuThr α N` and some gate `i` has response
`ν = response (bank i) y ≥ yuReq α π N` on the signal `y`, the one-shot search raises the alarm on `x + y` with
probability at least `π` (`x` standard Gaussian).

Statement.
* `yu_oneShot_power`.

Proof plan.
* `t₁ = max 1 (log (4/(1-π)))` (`le_max_left` gives `1 ≤ t₁`). From `yu_req_ge`: `2 (yuThr α N + 4 t₁) ≤ ν` and
  `32 log(2/(1-π)) ≤ ν`; rewrite `yuThr α N = (bank i).b` by `hb i`.
* `yu_gate_miss (bank i) y` gives `γ Pᶜ ≤ ofReal (2e^{-t₁} + e^{-ν/32}) ≤ ofReal (1 - π)` with `yu_miss_arith1`,
  `yu_miss_arith2` (`ENNReal.ofReal_le_ofReal`, `add_le_add`, `add_halves`), where `P = {x | (bank i).Pass 0 (x + y)}`
  and `Pᶜ = {x | ¬ ...}` (`Set.compl_setOf`).
* `P` is measurable: `measurableSet_le measurable_const ((continuous_score _).comp (continuous_add_right y)).measurable`.
* `γ P = 1 - γ Pᶜ` (`prob_compl_eq_one_sub` applied to `Pᶜ`, `compl_compl`, or `measure_compl` + `measure_univ`), so
  `ofReal π = 1 - ofReal (1 - π) ≤ 1 - γ Pᶜ = γ P` (`ENNReal.ofReal_sub`, `ENNReal.ofReal_one`, `tsub_le_tsub_left`).
* `P ⊆ {x | (yuOneShot bank).alarm (x + y)}`: the alarm is `∃ i, (bank i).Pass 0 _` (unfold `yuOneShot`);
  `measure_mono`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem yu_oneShot_power (bank : ι → Gate d) {N α π : ℝ} (hπ0 : 0 ≤ π) (hπ : π < 1)
    (hb : ∀ i, (bank i).b = yuThr α N) (y : Sp d) (i : ι) (hi : yuReq α π N ≤ response (bank i) y) :
    ENNReal.ofReal π ≤ γ d {x | (yuOneShot bank).alarm (x + y)} := by
  obtain ⟨h1, h2, -⟩ := yu_req_ge (α := α) (N := N) hπ0 hπ
  set t₁ : ℝ := max 1 (Real.log (4 / (1 - π))) with ht₁
  have hmiss := yu_gate_miss (bank i) y (le_max_left _ _)
    (by rw [hb i]; linarith)
  have hsum : 2 * Real.exp (-t₁) + Real.exp (-response (bank i) y / 32) ≤ 1 - π := by
    have a1 := yu_miss_arith1 hπ0 hπ
    have a2 := yu_miss_arith2 (ν := response (bank i) y) hπ0 hπ (by linarith)
    linarith
  have hcompl : γ d {x | ¬ (bank i).Pass 0 (x + y)} ≤ ENNReal.ofReal (1 - π) :=
    hmiss.trans (ENNReal.ofReal_le_ofReal hsum)
  have hmeas : MeasurableSet {x : Sp d | (bank i).Pass 0 (x + y)} := by
    have hc : Continuous fun x : Sp d => (bank i).score (x + y) := by
      unfold Gate.score GwExponent.qf
      fun_prop
    exact measurableSet_le measurable_const hc.measurable
  have hc : {x : Sp d | ¬ (bank i).Pass 0 (x + y)} = {x : Sp d | (bank i).Pass 0 (x + y)}ᶜ := rfl
  rw [hc, prob_compl_eq_one_sub hmeas] at hcompl
  have hP : ENNReal.ofReal π ≤ γ d {x | (bank i).Pass 0 (x + y)} := by
    have h1' : 1 ≤ ENNReal.ofReal (1 - π) + γ d {x | (bank i).Pass 0 (x + y)} := by
      rw [add_comm]; exact tsub_le_iff_left.1 hcompl
    have hπeq : ENNReal.ofReal π = 1 - ENNReal.ofReal (1 - π) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    rw [hπeq]
    exact tsub_le_iff_left.2 h1'
  exact hP.trans (measure_mono fun x hx => ⟨i, hx⟩)

end GwExponent.Algebra
