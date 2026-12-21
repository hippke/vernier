-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ4.CharFun

/-!
# The law of `‖Z + m‖²` for a standard Gaussian vector `Z` in `ℝ⁴` is `ncx2 ‖m‖²`

Per coordinate, with `w = 1 - 2 t i`,
`E exp(i t (X + a)²) = gFac t · exp((a²/2)(w⁻¹ - 1))`, `X ~ N(0,1)`
(`integral_cexp_quadratic`, the Gaussian integral with complex coefficients), where
`gFac t = (2π)^{-1/2} (π/(1/2 - i t))^{1/2}`. Over four independent coordinates the product is
`gFac t ^ 4 · exp((Σ a_k²/2)(w⁻¹ - 1)) = (w²)⁻¹ exp((λ/2)(w⁻¹ - 1))` (the fourth power removes the
square-root branch), which is `charFun (ncx2 λ) t`; characteristic functions determine the law.
-/

open MeasureTheory Real Set Filter Topology Complex ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwQ1

/-- The Gaussian factor `(2π)^{-1/2} (π / (1/2 - i t))^{1/2}`. -/
def gFac (t : ℝ) : ℂ :=
  (((√(2 * π) : ℝ) : ℂ))⁻¹ * ((π : ℂ) / (1 / 2 - (t : ℂ) * I)) ^ (1 / 2 : ℂ)

lemma exp_ident (a z : ℂ) (h1 : 1 - 2 * z ≠ 0) :
    a ^ 2 * z - (2 * a * z) ^ 2 / (4 * (-1 / 2 + z)) = a ^ 2 / 2 * ((1 - 2 * z)⁻¹ - 1) := by
  rw [show 4 * (-1 / 2 + z) = -2 * (1 - 2 * z) by ring]
  have hinv := inv_mul_cancel₀ h1
  rw [div_eq_mul_inv, mul_inv]
  linear_combination (-(a ^ 2) * (z + 1 / 2)) * hinv

/-- **One coordinate**: `E exp(i t (X + a)²)` for `X ~ N(0,1)`. -/
theorem integral_gaussian_sq_shift (a t : ℝ) :
    ∫ x, cexp ((t : ℂ) * (((x + a) ^ 2 : ℝ) : ℂ) * I) ∂(gaussianReal 0 1) =
      gFac t * cexp ((a : ℂ) ^ 2 / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x • cexp ((t : ℂ) * (((x + a) ^ 2 : ℝ) : ℂ) * I) =
      (((√(2 * π) : ℝ) : ℂ))⁻¹ * cexp ((-1 / 2 + (t : ℂ) * I) * (x : ℂ) ^ 2 +
        (2 * (a : ℂ) * ((t : ℂ) * I)) * x + (a : ℂ) ^ 2 * ((t : ℂ) * I)) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Complex.real_smul]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  have hb : (-1 / 2 + (t : ℂ) * I).re < 0 := by simp; norm_num
  rw [integral_const_mul, integral_cexp_quadratic hb]
  have hneg : -(-1 / 2 + (t : ℂ) * I) = 1 / 2 - (t : ℂ) * I := by ring
  have hw : 1 - 2 * ((t : ℂ) * I) ≠ 0 := by
    have := w_ne_zero t; rwa [← mul_assoc]
  rw [hneg, exp_ident (a : ℂ) ((t : ℂ) * I) hw, gFac, ← mul_assoc 2 (t : ℂ) I]
  ring

lemma gFac_pow_four (t : ℝ) : gFac t ^ 4 = ((1 - 2 * (t : ℂ) * I) ^ 2)⁻¹ := by
  have hs : (((√(2 * π) : ℝ) : ℂ)) ^ 2 = 2 * (π : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hc : (((π : ℂ) / (1 / 2 - (t : ℂ) * I)) ^ (1 / 2 : ℂ)) ^ 2 = (π : ℂ) / (1 / 2 - (t : ℂ) * I) := by
    have := Complex.cpow_ofNat_inv_pow ((π : ℂ) / (1 / 2 - (t : ℂ) * I)) 2
    rwa [← one_div] at this
  have h4 : gFac t ^ 4 = (((((√(2 * π) : ℝ) : ℂ)) ^ 2)⁻¹) ^ 2 *
      ((((π : ℂ) / (1 / 2 - (t : ℂ) * I)) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by
    unfold gFac; ring
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : 1 - 2 * (t : ℂ) * I ≠ 0 := w_ne_zero t
  have hv : 1 / 2 - (t : ℂ) * I ≠ 0 := by
    intro h; apply hw; linear_combination 2 * h
  rw [h4, hs, hc]
  field_simp

/-- Characteristic function of `Σ_k (X_k + a_k)²` for four independent standard Gaussians. -/
theorem charFun_sumsq (a : Fin 4 → ℝ) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin 4 => gaussianReal 0 1).map
      (fun x => ∑ k, (x k + a k) ^ 2)) t =
      ((1 - 2 * (t : ℂ) * I) ^ 2)⁻¹ *
        cexp (((∑ k, a k ^ 2 : ℝ) : ℂ) / 2 * ((1 - 2 * (t : ℂ) * I)⁻¹ - 1)) := by
  have hmeas : Measurable fun x : Fin 4 → ℝ => ∑ k, (x k + a k) ^ 2 := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hprod : ∀ x : Fin 4 → ℝ, cexp ((t : ℂ) * ((∑ k, (x k + a k) ^ 2 : ℝ) : ℂ) * I) =
      ∏ k, cexp ((t : ℂ) * (((x k + a k) ^ 2 : ℝ) : ℂ) * I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (fun k (y : ℝ) => cexp ((t : ℂ) * (((y + a k) ^ 2 : ℝ) : ℂ) * I))]
  simp_rw [integral_gaussian_sq_shift]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    gFac_pow_four, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.sum_div, Finset.sum_mul]

/-- **(a), coordinate form.** For `X = (X_1,…,X_4)` with independent `N(0,1)` coordinates and
`a ∈ ℝ⁴` with `Σ a_k² = λ`, the law of `Σ_k (X_k + a_k)²` is `ncx2 λ`. -/
theorem law_sumsq_eq_ncx2 (a : Fin 4 → ℝ) (lam : ℝ≥0) (hlam : ∑ k, a k ^ 2 = lam) :
    (Measure.pi fun _ : Fin 4 => gaussianReal 0 1).map (fun x => ∑ k, (x k + a k) ^ 2) =
      ncx2 lam := by
  have hmeas : Measurable fun x : Fin 4 → ℝ => ∑ k, (x k + a k) ^ 2 := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_sumsq, charFun_ncx2, hlam]

/-- **(a).** For `Z ~ stdGaussian (EuclideanSpace ℝ (Fin 4))` and `m` with `‖m‖² = λ`, the law of
`‖Z + m‖²` is `ncx2 λ` (the Poisson(λ/2) mixture of `chi2 (j+1)`). -/
theorem law_norm_sq_add_eq_ncx2 (m : EuclideanSpace ℝ (Fin 4)) (lam : ℝ≥0)
    (hm : ‖m‖ ^ 2 = lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (fun z => ‖z + m‖ ^ 2) = ncx2 lam := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun z : EuclideanSpace ℝ (Fin 4) => ‖z + m‖ ^ 2) ∘ (WithLp.toLp 2)) =
      fun x : Fin 4 → ℝ => ∑ k, (x k + m k) ^ 2 := by
    funext x
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [hfun]
  exact law_sumsq_eq_ncx2 (fun k => m k) lam (by rw [← hm, EuclideanSpace.real_norm_sq_eq])

/-- The central case: `‖Z‖²` has law `chi2 1` (chi-square with 4 degrees of freedom). -/
theorem law_norm_sq_eq_chi2 :
    (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (fun z => ‖z‖ ^ 2) = chi2 1 := by
  have := law_norm_sq_add_eq_ncx2 0 0 (by simp)
  simp only [add_zero] at this
  rw [this, ncx2_zero]

end GwQ1
