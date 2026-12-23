-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs
import GwExponent.Stability.ConvexSep

/-!
# Part Xq: the one-dimensional noncentral moment generating function (package `XqMgf1`)

Source: `CROSSCORR.md` Thm CC Step 1: for `Z ∼ N(0,1)`, `c < 1/2`,
  `E exp(c ((Z + m)² - 1)) = e^{-c} (1 - 2c)^{-1/2} exp(c m² / (1 - 2c))`.

Proof plan.
* `xq_mgf1_integrable`: as `ConvexSep.gauss1_exp_sq_int` (same file layout): unfold `gaussianReal` (variance `1 ≠ 0`),
  `integrable_withDensity_iff`, rewrite the product with the density as
  `(√(2π))⁻¹ * exp(c m²/(1-2c) - c) * exp(-b (z - z0)²)`, `b = (1 - 2c)/2 > 0`, `z0 = 2 c m / (1 - 2c)`
  (completing the square, checked by `field_simp; ring` after `Real.exp_add`), then
  `((integrable_exp_neg_mul_sq hb).comp_sub_right z0).const_mul _`.
* `xq_mgf1`: `integral_gaussianReal_eq_integral_smul one_ne_zero`, `gaussianPDFReal` with mean 0 and variance 1 is
  `(√(2π))⁻¹ exp(-z²/2)`; the same completing-the-square identity under the integral (`integral_congr_ae`,
  `integral_const_mul`), then `integral_sub_right_eq_self (fun z => exp (-b * z^2)) z0` and
  `integral_gaussian b = √(π / b)`; finally `(√(2π))⁻¹ * √(π / b) = 1/√(1 - 2c)` (`Real.sqrt_div`, `Real.sqrt_mul`,
  `b = (1-2c)/2`) and `exp(c m²/(1-2c) - c) = exp(-c) * exp(c m²/(1-2c))`.
  Identity: `c((z+m)² - 1) - z²/2 = -((1-2c)/2) (z - 2cm/(1-2c))² + c m²/(1-2c) - c`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- Completing the square: the tilted exponential times the Gaussian density is a shifted Gaussian. -/
private lemma xq_mgf1_key {c : ℝ} (hc : c < 1 / 2) (m z : ℝ) :
    Real.exp (c * ((z + m) ^ 2 - 1)) * (gaussianPDF 0 1 z).toReal =
      (√(2 * Real.pi))⁻¹ * Real.exp (c * m ^ 2 / (1 - 2 * c) - c) *
        Real.exp (-((1 - 2 * c) / 2) * (z - 2 * c * m / (1 - 2 * c)) ^ 2) := by
  have h1 : (1 - 2 * c) ≠ 0 := by linarith
  have hnn : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg _ _ _
  unfold gaussianPDF
  rw [ENNReal.toReal_ofReal hnn]
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have : Real.exp (c * ((z + m) ^ 2 - 1)) * Real.exp (-z ^ 2 / 2) =
      Real.exp (c * m ^ 2 / (1 - 2 * c) - c) *
        Real.exp (-((1 - 2 * c) / 2) * (z - 2 * c * m / (1 - 2 * c)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hw : ∀ x : ℝ, x / (1 - 2 * c) * (1 - 2 * c) = x := fun x => div_mul_cancel₀ x h1
    have e1 := hw (2 * c * m)
    have e2 := hw (c * m ^ 2)
    generalize 2 * c * m / (1 - 2 * c) = w at *
    generalize c * m ^ 2 / (1 - 2 * c) = q at *
    have hwq : w * m = 2 * q := by
      have : (w * m - 2 * q) * (1 - 2 * c) = 0 := by linear_combination m * e1 - 2 * e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h h1
    linear_combination (w / 2 - z) * e1 - e2 + c * hwq
  calc _ = (√(2 * Real.pi))⁻¹ * (Real.exp (c * ((z + m) ^ 2 - 1)) * Real.exp (-z ^ 2 / 2)) := by ring
    _ = _ := by rw [this]; ring

theorem xq_mgf1_integrable {c : ℝ} (hc : c < 1 / 2) (m : ℝ) :
    Integrable (fun z : ℝ => Real.exp (c * ((z + m) ^ 2 - 1))) (gaussianReal 0 1) := by
  simp only [gaussianReal, one_ne_zero, ↓reduceIte]
  rw [integrable_withDensity_iff (f := gaussianPDF 0 1) (by fun_prop)
    (Filter.Eventually.of_forall fun y => gaussianPDF_lt_top)]
  simp_rw [xq_mgf1_key hc m]
  have hb : 0 < (1 - 2 * c) / 2 := by linarith
  have h2 : Integrable (fun z : ℝ => Real.exp (-((1 - 2 * c) / 2) * (z - 2 * c * m / (1 - 2 * c)) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right (2 * c * m / (1 - 2 * c))
  exact h2.const_mul ((√(2 * Real.pi))⁻¹ * Real.exp (c * m ^ 2 / (1 - 2 * c) - c))

theorem xq_mgf1 {c : ℝ} (hc : c < 1 / 2) (m : ℝ) :
    ∫ z, Real.exp (c * ((z + m) ^ 2 - 1)) ∂(gaussianReal 0 1) =
      Real.exp (-c) / Real.sqrt (1 - 2 * c) * Real.exp (c * m ^ 2 / (1 - 2 * c)) := by
  have hb : 0 < (1 - 2 * c) / 2 := by linarith
  have h1 : 0 < 1 - 2 * c := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  have hfun : ∀ z : ℝ, gaussianPDFReal 0 1 z * Real.exp (c * ((z + m) ^ 2 - 1)) =
      (√(2 * Real.pi))⁻¹ * Real.exp (c * m ^ 2 / (1 - 2 * c) - c) *
        Real.exp (-((1 - 2 * c) / 2) * (z - 2 * c * m / (1 - 2 * c)) ^ 2) := by
    intro z
    have := xq_mgf1_key hc m z
    unfold gaussianPDF at this
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] at this
    rw [mul_comm]; exact this
  simp_rw [hfun]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z => Real.exp (-((1 - 2 * c) / 2) * z ^ 2))
      (2 * c * m / (1 - 2 * c)),
    integral_gaussian]
  have hs : (√(2 * Real.pi))⁻¹ * √(Real.pi / ((1 - 2 * c) / 2)) = 1 / √(1 - 2 * c) := by
    have : Real.pi / ((1 - 2 * c) / 2) = (2 * Real.pi) / (1 - 2 * c) := by field_simp
    rw [this, Real.sqrt_div (by positivity)]
    have : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have : 0 < √(1 - 2 * c) := Real.sqrt_pos.2 h1
    field_simp
  rw [Real.exp_sub, Real.exp_neg]
  calc _ = ((√(2 * Real.pi))⁻¹ * √(Real.pi / ((1 - 2 * c) / 2))) *
        Real.exp (c * m ^ 2 / (1 - 2 * c)) * (Real.exp c)⁻¹ := by ring
    _ = _ := by rw [hs]; ring

end GwExponent.Algebra
