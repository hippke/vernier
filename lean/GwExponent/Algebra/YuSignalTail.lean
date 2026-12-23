-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs
import GwExponent.Coupling
import GwExponent.Stability.Tails

/-!
# Part Yu, package `YuSignalTail`: a strong gate misses rarely

Source: THEOREM.md sect. 8 ("the signal noncentrality is at least a positive multiple of T/D²... choosing C large
gives the required power"), made explicit. Ingredients: `score_add` (`F(x+s) = F(x) + ν + 2⟪As, x⟫`),
`norm_mulVecE_sq_le_response` (`‖As‖² ≤ ν`), `gauss_linear_tail`, `score_tail`; the proof is the one of
`weak_shift_tail` (Coupling.lean) with the sign reversed.

Statement.
* `yu_gate_miss`: for a gate `g`, a signal `s` with `ν = response g s ≥ 2 (g.b + 4 t₁)`, `t₁ ≥ 1`:
  `γ{x | ¬ g.Pass 0 (x + s)} ≤ 2 e^{-t₁} + e^{-ν/32}`.

Proof plan.
* `ν > 0` (from `g.b ≥ 0`, `t₁ ≥ 1`).
* Inclusion `{¬ Pass} ⊆ {4 t₁ < |F x|} ∪ {ν/4 ≤ ⟪-(A s), x⟫}`: if `|F x| ≤ 4t₁` and `⟪-(As), x⟫ < ν/4` then
  `F(x+s) = F x + ν + 2⟪As,x⟫ > -4t₁ + ν - ν/2 ≥ g.b` (`score_add`, `inner_neg_left`, `abs_le`, `linarith`), so `Pass`.
* `measure_mono`, `measure_union_le`; first term `score_tail g ht`; second: if `A s = 0` the set is empty
  (`inner_zero_left`, `ν/4 > 0`); else `gauss_linear_tail (-(mulVecE g.A s)) (ν/4 > 0)`, `norm_neg`, and
  `(ν/4)²/(2‖As‖²) ≥ (ν/4)²/(2ν) = ν/32` (`div_le_div_of_nonneg_left`, `norm_mulVecE_sq_le_response`), `Real.exp_le_exp`.
* Combine with `ENNReal.ofReal_add` (both terms nonnegative).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {d : ℕ}

theorem yu_gate_miss (g : Gate d) (s : Sp d) {t₁ : ℝ} (ht : 1 ≤ t₁)
    (hν : 2 * (g.b + 4 * t₁) ≤ response g s) :
    γ d {x | ¬ g.Pass 0 (x + s)} ≤
      ENNReal.ofReal (2 * Real.exp (-t₁) + Real.exp (-response g s / 32)) := by
  have hb := g.b_nonneg
  set ν := response g s with hνdef
  have hνpos : 0 < ν := by linarith
  have hsub : {x | ¬ g.Pass 0 (x + s)} ⊆
      {x | 4 * t₁ < |g.score x|} ∪ {z | ν / 4 ≤ inner ℝ (-(mulVecE g.A s)) z} := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hcon hx
    obtain ⟨h1, h2⟩ := hcon
    apply hx
    have h := score_add g x s
    rw [inner_neg_left] at h2
    have h3 := (abs_le.mp h1).1
    unfold Gate.Pass
    simp only [sub_zero]
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hA := score_tail g ht
  have hB : γ d {z | ν / 4 ≤ inner ℝ (-(mulVecE g.A s)) z} ≤
      ENNReal.ofReal (Real.exp (-ν / 32)) := by
    by_cases hq : mulVecE g.A s = 0
    · have hempty : {z : Sp d | ν / 4 ≤ inner ℝ (-(mulVecE g.A s)) z} = ∅ := by
        ext z
        simp only [hq, neg_zero, inner_zero_left, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_le]
        linarith
      rw [hempty, measure_empty]
      exact zero_le
    · have hqpos : 0 < ‖mulVecE g.A s‖ := norm_pos_iff.mpr hq
      have hqν : ‖mulVecE g.A s‖ ^ 2 ≤ ν := norm_mulVecE_sq_le_response g s
      refine (gauss_linear_tail (-(mulVecE g.A s)) (by positivity : (0 : ℝ) < ν / 4)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [norm_neg]
      have h1 : (ν / 4) ^ 2 / (2 * ν) = ν / 32 := by
        field_simp
        ring
      have h2 : (ν / 4) ^ 2 / (2 * ν) ≤ (ν / 4) ^ 2 / (2 * ‖mulVecE g.A s‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h3 : -(ν / 4) ^ 2 / (2 * ‖mulVecE g.A s‖ ^ 2) =
          -((ν / 4) ^ 2 / (2 * ‖mulVecE g.A s‖ ^ 2)) := neg_div _ _
      have h4 : -ν / 32 = -(ν / 32) := neg_div _ _
      rw [h3, h4]
      linarith
  calc _ ≤ ENNReal.ofReal (2 * Real.exp (-t₁)) + ENNReal.ofReal (Real.exp (-ν / 32)) :=
        add_le_add hA hB
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

end GwExponent.Algebra
