-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Lemmas

/-!
# The strong fraction of a gate (Markov on the sixth moment)

`μ{λ : ν(λ) > δ³} ≤ E[ν⁶] / δ¹⁸` (Markov, `mul_meas_ge_le_lintegral₀`), with
`ν = response g (s λ) ≥ 0` measurable because `s` is measurable and `response` is continuous.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ}

theorem strong_fraction_le {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (g : Gate d)
    (s : Λ → Sp d) (hs : Measurable s) {δ : ℝ} (hδ : 0 < δ) :
    μ {l | δ ^ 3 < response g (s l)} ≤
      (∫⁻ l, ENNReal.ofReal (response g (s l) ^ 6) ∂μ) / ENNReal.ofReal (δ ^ 18) := by
  have hν : Measurable fun l => response g (s l) := (continuous_response g).measurable.comp hs
  have hf : Measurable fun l => ENNReal.ofReal (response g (s l) ^ 6) :=
    ENNReal.measurable_ofReal.comp (hν.pow_const 6)
  have hε0 : ENNReal.ofReal (δ ^ 18) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hδ 18)).ne'
  have hεtop : ENNReal.ofReal (δ ^ 18) ≠ ∞ := ENNReal.ofReal_ne_top
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div hf.aemeasurable hε0 hεtop)
  intro l hl
  simp only [Set.mem_ofPred_eq] at hl ⊢
  refine ENNReal.ofReal_le_ofReal ?_
  have hl' : δ ^ 3 ≤ response g (s l) := hl.le
  have h6 : (δ ^ 3) ^ 6 ≤ response g (s l) ^ 6 := by gcongr
  calc δ ^ 18 = (δ ^ 3) ^ 6 := by ring
    _ ≤ response g (s l) ^ 6 := h6

end GwExponent
