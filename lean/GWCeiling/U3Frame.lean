-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.SubSpanCeiling
import GWCeiling.U3Core

/-!
# Theorem F (step F4): the capped second-moment bound with a proven variance bound in place of the
independent-cell variance (frame floor). See `U3Core.lean` for F2, F3, Theorem D and Theorem G.
-/

noncomputable section

open MeasureTheory

namespace GWCeiling

/-! ### Theorem F, step F4: capped bound with a proven variance bound -/

theorem frame_capped_bound
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hlevel : ∫ x, φ x ∂P₀ ≤ α)
    {W : ℝ} (hW : (∫ x, g x ^ 2 ∂P₀) - (∫ x, g x ∂P₀) ^ 2 ≤ W) :
    ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) ≤
      (1 - ∫ x, g x ∂P₀) + α * (∫ x, g x ∂P₀) + varCoeff α * Real.sqrt W := by
  refine (integral_test_le_truncated_cov_any hf_meas hf_nonneg hf_intble hf_int hg_meas hg_nonneg
    hg_le hg_sq hφ hα_nonneg hlevel).trans ?_
  have := Real.sqrt_le_sqrt hW
  have hv := varCoeff_nonneg α
  nlinarith [mul_le_mul_of_nonneg_left this hv]

end GWCeiling
