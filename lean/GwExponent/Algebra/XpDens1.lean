-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: one-dimensional Gaussian likelihood ratio (package `XpDens1`)

Source: `CROSSCORR.md` sect. 2 Step 2 / `TREESHARED.md` Lemma TIL proof (likelihood ratio of `N(m,1)` against `N(0,1)`).

* `xp_gaussianReal_shift_eq`: `N(m,1) = N(0,1).withDensity (y ↦ exp(m y - m²/2))`.
  Plan: `gaussianReal_of_var_ne_zero` on both sides (`one_ne_zero`), `withDensity_mul` (reversed) to merge the two
  densities, then `congr` and pointwise: `gaussianPDF 0 1 y * ofReal (exp (m y - m²/2)) = gaussianPDF m 1 y`
  (`gaussianPDF` is `ENNReal.ofReal ∘ gaussianPDFReal`; `ENNReal.ofReal_mul` with `gaussianPDFReal_nonneg`;
  `gaussianPDFReal` unfolds to `(√(2π))⁻¹ * exp(-(y-μ)²/2)`; `← Real.exp_add`; `ring_nf` on the exponent:
  `-y²/2 + (m y - m²/2) = -(y-m)²/2`). Measurability: `measurable_gaussianPDF`, `by fun_prop`.
* `xp_lintegral_exp_lin`: `∫⁻ ofReal(exp(m y - m²/2)) dN(0,1) = 1`: evaluate the previous identity at `univ`
  (`withDensity_apply _ MeasurableSet.univ`, `Measure.restrict_univ`, `measure_univ`).
* `xp_integrable_exp_lin`: integrability: `lintegral` finite (previous lemma) and nonnegativity
  (`integrable_of_lintegral_nnnorm...`: use `Integrable` via `hasFiniteIntegral_iff_ofReal` with
  `Real.exp_pos`), measurability `by fun_prop`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- Pointwise identity of densities: `N(0,1)` density times the likelihood ratio is the `N(m,1)` density. -/
private lemma xp_pdf_mul (m y : ℝ) :
    gaussianPDF 0 1 y * ENNReal.ofReal (Real.exp (m * y - m ^ 2 / 2)) = gaussianPDF m 1 y := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem xp_gaussianReal_shift_eq (m : ℝ) :
    gaussianReal m 1 =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (m * y - m ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  ext y
  exact (xp_pdf_mul m y).symm

theorem xp_lintegral_exp_lin (m : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (m * y - m ^ 2 / 2)) ∂(gaussianReal 0 1) = 1 := by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) (xp_gaussianReal_shift_eq m)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

theorem xp_integrable_exp_lin (m : ℝ) :
    Integrable (fun y => Real.exp (m * y - m ^ 2 / 2)) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)]
  rw [xp_lintegral_exp_lin m]
  exact ENNReal.one_lt_top

end GwExponent.Algebra
