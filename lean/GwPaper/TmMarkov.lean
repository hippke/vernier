-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: Markov bound for the signal tail

P_sig(lr ≥ l) = ∫ lr 1{lr ≥ l} dν ≤ ∫ lr^(1+s) dν / l^s  for `s ≥ 0`, `l > 0`.

Proof plan. Pointwise `lr · 1{l ≤ lr} ≤ lr^(1+s) / l^s` (on `{l ≤ lr}`: `l^s ≤ lr^s`,
`Real.rpow_le_rpow`; `lr^(1+s) = lr · lr^s`, `Real.rpow_add'`/`Real.rpow_one_add'`; off the set the left side is 0
and the right side ≥ 0). Then `integral_mono_of_nonneg` (left side measurable and nonnegative) and
`integral_div`.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

theorem sigTail_le_moment (ν : Measure X) (lr : X → ℝ≥0) (hlr : Measurable lr) (s l : ℝ) (hs : 0 ≤ s)
    (hl : 0 < l) (hint : Integrable (fun x => (lr x : ℝ) ^ (1 + s)) ν) :
    sigTail ν lr l ≤ (∫ x, (lr x : ℝ) ^ (1 + s) ∂ν) / l ^ s := by
  have hpt : ∀ x, (lr x : ℝ) * (if l ≤ (lr x : ℝ) then (1 : ℝ) else 0)
      ≤ (lr x : ℝ) ^ (1 + s) / l ^ s := by
    intro x
    have hnn : (0 : ℝ) ≤ (lr x : ℝ) := NNReal.coe_nonneg _
    have hrhs : 0 ≤ (lr x : ℝ) ^ (1 + s) / l ^ s := by
      apply div_nonneg (Real.rpow_nonneg hnn _) (Real.rpow_nonneg hl.le _)
    split_ifs with h
    · rw [mul_one, le_div_iff₀ (Real.rpow_pos_of_pos hl s)]
      have h1 : (lr x : ℝ) ^ (1 + s) = (lr x : ℝ) * (lr x : ℝ) ^ s := by
        rw [Real.rpow_add' hnn (by linarith : (0 : ℝ) < 1 + s).ne', Real.rpow_one]
      have h2 : l ^ s ≤ (lr x : ℝ) ^ s := Real.rpow_le_rpow hl.le h hs
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 hnn
    · rw [mul_zero]
      exact hrhs
  have hmono : ∫ x, (lr x : ℝ) * (if l ≤ (lr x : ℝ) then (1 : ℝ) else 0) ∂ν
      ≤ ∫ x, (lr x : ℝ) ^ (1 + s) / l ^ s ∂ν := by
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall fun x => ?_
      show (0 : ℝ) ≤ (lr x : ℝ) * (if l ≤ (lr x : ℝ) then (1 : ℝ) else 0)
      have hnn : (0 : ℝ) ≤ (lr x : ℝ) := NNReal.coe_nonneg _
      split_ifs
      · exact mul_nonneg hnn zero_le_one
      · rw [mul_zero]
    · exact hint.div_const _
    · exact Filter.Eventually.of_forall hpt
  rw [integral_div] at hmono
  exact hmono

end GwPaper.Tm
