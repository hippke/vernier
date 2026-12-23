-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Markov's inequality for an even moment in `lintegral` form (package `XrMarkov`)

Source: CROSSCORR.md sect. 2, Step 4 (counting by a moment bound); the footprint hypotheses of the existing headline
theorems are stated as `∫⁻ ofReal (response ^ 6) ≤ ofReal C` (`GwExponent/Theorems.lean`), so the same form is used.

`xr_markov`: for a measurable `f : Θ → ℝ`, `τ > 0`, `k : ℕ`, and `∫⁻ ofReal (f^{2k}) dμ ≤ ofReal F`:
`μ {τ < f} ≤ ofReal (F / τ^{2k})`.

Proof plan. On `{τ < f}`: `τ^{2k} ≤ f^{2k}` (`pow_le_pow_left`, `τ > 0`). `mul_meas_ge_le_lintegral₀`
(AEMeasurable of `fun θ => ofReal (f θ ^ (2k))` from `hf`) with `ε = ofReal (τ^{2k})` and `{τ < f} ⊆
{ofReal(τ^{2k}) ≤ ofReal(f^{2k})}` (`measure_mono`); divide (`ENNReal.le_div_iff_mul_le`, `ENNReal.ofReal_div_of_pos`,
`τ^{2k} > 0`). If `F < 0` then `ofReal F = 0` and both sides are `0` (same argument).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem xr_markov {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (f : Θ → ℝ) (hf : Measurable f)
    (k : ℕ) {F τ : ℝ} (hτ : 0 < τ)
    (hF : ∫⁻ θ, ENNReal.ofReal (f θ ^ (2 * k)) ∂μ ≤ ENNReal.ofReal F) :
    μ {θ | τ < f θ} ≤ ENNReal.ofReal (F / τ ^ (2 * k)) := by
  have hc : 0 < τ ^ (2 * k) := pow_pos hτ _
  have hε0 : ENNReal.ofReal (τ ^ (2 * k)) ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hεtop : ENNReal.ofReal (τ ^ (2 * k)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfa : AEMeasurable (fun θ => ENNReal.ofReal (f θ ^ (2 * k))) μ :=
    (ENNReal.measurable_ofReal.comp (hf.pow_const _)).aemeasurable
  have hsub : {θ | τ < f θ} ⊆ {θ | ENNReal.ofReal (τ ^ (2 * k)) ≤ ENNReal.ofReal (f θ ^ (2 * k))} := by
    intro θ hθ
    change τ < f θ at hθ
    change ENNReal.ofReal (τ ^ (2 * k)) ≤ ENNReal.ofReal (f θ ^ (2 * k))
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ hτ.le hθ.le _
  have key : ENNReal.ofReal (τ ^ (2 * k)) * μ {θ | τ < f θ} ≤ ENNReal.ofReal F := by
    calc ENNReal.ofReal (τ ^ (2 * k)) * μ {θ | τ < f θ}
        ≤ ENNReal.ofReal (τ ^ (2 * k)) *
            μ {θ | ENNReal.ofReal (τ ^ (2 * k)) ≤ ENNReal.ofReal (f θ ^ (2 * k))} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) (zero_le)
      _ ≤ ∫⁻ θ, ENNReal.ofReal (f θ ^ (2 * k)) ∂μ := mul_meas_ge_le_lintegral₀ hfa _
      _ ≤ ENNReal.ofReal F := hF
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl hε0) (Or.inl hεtop), mul_comm]
  exact key

end GwExponent.Algebra
