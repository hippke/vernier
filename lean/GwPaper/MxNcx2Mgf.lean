-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ1.Noncentral
import GwPaper.MxChi2Mgf

/-!
# MxNcx2Mgf — moment generating function of the non-central χ²₄

**Statement.** For `θ < 1/2` and `λ ≥ 0`, `x ↦ exp(θ x)` is integrable for `GwQ1.ncx2 λ` and
`∫ exp(θ x) d(ncx2 λ) = (1 - 2θ)^{-2} exp(λ θ / (1 - 2θ))`.
(`ncx2 0 = chi2 1` gives the central `χ²₄` MGF `(1-2θ)^{-2}`.)

**Proof plan.** `ncx2 λ = Measure.sum (j ↦ ofReal(w_j) • chi2 (j+1))`, `w_j = poisW (λ/2) j`. Let `r = (1-2θ)⁻¹ > 0`.
* Work with lintegrals of the nonnegative function `f x = ofReal (exp (θ x))`:
  `lintegral_sum_measure`, `lintegral_smul_measure`; for each `j`,
  `∫⁻ f d(chi2 (j+1)) = ofReal (r^(j+2))` from `MxChi2Mgf` (`ofReal_integral_eq_lintegral_ofReal` with
  `mx_integrable_exp_chi2`, positivity).
* `Σ' j, ofReal(w_j) * ofReal(r^(j+2)) = ofReal (Σ' j, w_j r^(j+2))` (`ENNReal.ofReal_mul`,
  `ENNReal.ofReal_tsum_of_nonneg`, summability from the exponential series).
* `Σ' j, e^{-λ/2} (λ/2)^j / j! · r^(j+2) = r² e^{-λ/2} e^{λ r / 2}` (`NormedSpace.expSeries_div_hasSum_exp`
  with `x = λ r / 2`, `Real.exp_eq_exp_ℝ`, `HasSum.mul_left`, `mul_pow`), and
  `-λ/2 + λ r/2 = λ θ /(1 - 2θ)` (`field_simp`, `ring`), `r² = ((1-2θ)^2)⁻¹`.
* The lintegral is finite, hence integrability (`integrable_of_lintegral_nnnorm...`/`Integrable` via
  `hasFiniteIntegral_iff_ofReal` + `aestronglyMeasurable` of a continuous function), and the integral equals the
  `toReal` of the lintegral (`integral_eq_lintegral_of_nonneg_ae`).


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory Real Set
open scoped NNReal

private lemma mxn_lint_chi2 (k : ℕ) {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(GwQ1.chi2 k) =
      ENNReal.ofReal (((1 - 2 * θ) ^ (k + 1))⁻¹) := by
  rw [← mx_integral_exp_chi2 k hθ, ofReal_integral_eq_lintegral_ofReal
    (mx_integrable_exp_chi2 k hθ) (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]

private lemma mxn_hasSum (lam : ℝ≥0) {θ : ℝ} (hθ : θ < 1 / 2) :
    HasSum (fun j : ℕ => GwQ1.poisW ((lam : ℝ) / 2) j * ((1 - 2 * θ) ^ (j + 1 + 1))⁻¹)
      (((1 - 2 * θ) ^ 2)⁻¹ * Real.exp ((lam : ℝ) * θ / (1 - 2 * θ))) := by
  have hpos : 0 < 1 - 2 * θ := by linarith
  set r : ℝ := (1 - 2 * θ)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr hpos
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ((lam : ℝ) / 2 * r)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := (h.mul_left (Real.exp (-((lam : ℝ) / 2)) * r ^ 2))
  convert h2 using 1
  · funext j
    simp only [GwQ1.poisW, hr, inv_pow, mul_pow]
    field_simp
    ring
  · rw [mul_comm _ (r ^ 2), mul_assoc, ← Real.exp_add, hr]
    have : -((lam : ℝ) / 2) + (lam : ℝ) / 2 * (1 - 2 * θ)⁻¹ = (lam : ℝ) * θ / (1 - 2 * θ) := by
      field_simp; ring
    rw [this, inv_pow]

private lemma mxn_lint (lam : ℝ≥0) {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(GwQ1.ncx2 lam) =
      ENNReal.ofReal (((1 - 2 * θ) ^ 2)⁻¹ * Real.exp ((lam : ℝ) * θ / (1 - 2 * θ))) := by
  have hμ : 0 ≤ (lam : ℝ) / 2 := by positivity
  have hS := mxn_hasSum lam hθ
  have hnn : ∀ j : ℕ, 0 ≤ GwQ1.poisW ((lam : ℝ) / 2) j * ((1 - 2 * θ) ^ (j + 1 + 1))⁻¹ := by
    intro j
    have hpos : 0 < 1 - 2 * θ := by linarith
    exact mul_nonneg (GwQ1.poisW_nonneg hμ j) (by positivity)
  rw [GwQ1.ncx2, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, mxn_lint_chi2 _ hθ]
  rw [← hS.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hS.summable]
  refine tsum_congr fun j => ?_
  rw [smul_eq_mul, ENNReal.ofReal_mul (GwQ1.poisW_nonneg hμ j)]

theorem mx_integrable_exp_ncx2 (lam : ℝ≥0) {θ : ℝ} (hθ : θ < 1 / 2) :
    Integrable (fun x => Real.exp (θ * x)) (GwQ1.ncx2 lam) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
    mxn_lint lam hθ]
  exact ENNReal.ofReal_lt_top

/-- **MGF of the non-central `χ²₄(λ)`.** -/
theorem mx_integral_exp_ncx2 (lam : ℝ≥0) {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫ x, Real.exp (θ * x) ∂(GwQ1.ncx2 lam) =
      ((1 - 2 * θ) ^ 2)⁻¹ * Real.exp ((lam : ℝ) * θ / (1 - 2 * θ)) := by
  have hpos : 0 < 1 - 2 * θ := by linarith
  have h := ofReal_integral_eq_lintegral_ofReal (mx_integrable_exp_ncx2 lam hθ)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
  rw [mxn_lint lam hθ] at h
  have hnn : 0 ≤ ((1 - 2 * θ) ^ 2)⁻¹ * Real.exp ((lam : ℝ) * θ / (1 - 2 * θ)) := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (Real.exp_pos _).le) hnn).1 h

end GwPaper.Mx
