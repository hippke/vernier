-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# One-dimensional Gaussian exponential-quadratic integral (package `XrGauss1`)

Source: CROSSCORR.md sect. 2, Step 1 (`E e^{t a (y² - 1)}` for `y ~ N(m,1)`); here the basic integral
`E exp(c g² + β g) = (1 - 2c)^{-1/2} exp(β²/(2(1 - 2c)))` for `c < 1/2`, `g ~ N(0,1)`.

* `xr_gauss_quad_integrable`, `xr_gauss_quad`.

Proof plan. `integral_gaussianReal_eq_integral_smul` (`v = 1 ≠ 0`), `gaussianPDFReal` with `μ = 0`, `v = 1`:
integrand `(√(2π))⁻¹ exp(-(1-2c)/2 · x² + β x)`. Complete the square: `-(b) x² + β x = -b (x - β/(2b))² + β²/(4b)`,
`b = (1-2c)/2 > 0`; translate (`integral_sub_right_eq_self`), `integral_gaussian` (`∫ exp(-b x²) = √(π/b)`);
`(√(2π))⁻¹ √(π/b) = (1-2c)^{-1/2} = exp(-½ log(1-2c))` (`Real.sqrt_eq_rpow`, `Real.rpow_def_of_pos`, as in
`Stability/QuadMGF.lean`, lemma `gauss_mgf1`, which is the case `β = 0`). Integrability: `integrable_withDensity_iff`
as in `ConvexSep.gauss1_exp_sq_int`, reducing to `integrable_exp_neg_mul_sq`-type after translation, or
`(integrable_cexp_quadratic' ...)` with `Complex.ofReal` and `Integrable.re`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- Completing the square: `exp(c z² + β z)` weighted by the standard normal density. -/
private lemma xr_gauss_quad_density {c : ℝ} (hc : c < 1 / 2) (β z : ℝ) :
    gaussianPDFReal 0 1 z • Real.exp (c * z ^ 2 + β * z) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 / (2 * (1 - 2 * c))) *
        Real.exp (-((1 - 2 * c) / 2) * (z - β / (1 - 2 * c)) ^ 2) := by
  have hy : 0 < 1 - 2 * c := by linarith
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  · field_simp
    ring

theorem xr_gauss_quad_integrable {c : ℝ} (hc : c < 1 / 2) (β : ℝ) :
    Integrable (fun z : ℝ => Real.exp (c * z ^ 2 + β * z)) (gaussianReal 0 1) := by
  have hy : 0 < 1 - 2 * c := by linarith
  simp only [gaussianReal, one_ne_zero, ↓reduceIte]
  rw [integrable_withDensity_iff (f := gaussianPDF 0 1) (by fun_prop)
    (Filter.Eventually.of_forall fun y => gaussianPDF_lt_top)]
  have key : ∀ z : ℝ, Real.exp (c * z ^ 2 + β * z) * (gaussianPDF 0 1 z).toReal =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 / (2 * (1 - 2 * c))) *
        Real.exp (-((1 - 2 * c) / 2) * (z - β / (1 - 2 * c)) ^ 2) := by
    intro z
    have hnn : 0 ≤ gaussianPDFReal 0 1 z := gaussianPDFReal_nonneg _ _ _
    rw [← xr_gauss_quad_density hc β z, smul_eq_mul, mul_comm]
    unfold gaussianPDF
    rw [ENNReal.toReal_ofReal hnn]
  simp_rw [key]
  exact ((integrable_exp_neg_mul_sq (by linarith : 0 < (1 - 2 * c) / 2)).comp_sub_right
    (β / (1 - 2 * c))).const_mul _

theorem xr_gauss_quad {c : ℝ} (hc : c < 1 / 2) (β : ℝ) :
    ∫ z, Real.exp (c * z ^ 2 + β * z) ∂(gaussianReal 0 1) =
      Real.exp (β ^ 2 / (2 * (1 - 2 * c)) - Real.log (1 - 2 * c) / 2) := by
  have hy : 0 < 1 - 2 * c := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp_rw [xr_gauss_quad_density hc β]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun z : ℝ => Real.exp (-((1 - 2 * c) / 2) * z ^ 2)) (β / (1 - 2 * c)), integral_gaussian]
  have hexp : Real.exp (-(Real.log (1 - 2 * c) / 2)) = Real.sqrt (1 / (1 - 2 * c)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [Real.log_div one_ne_zero hy.ne', Real.log_one]
    ring
  have hs : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 - 2 * c) / 2)) =
      Real.exp (-(Real.log (1 - 2 * c) / 2)) := by
    rw [hexp, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hsplit : Real.exp (β ^ 2 / (2 * (1 - 2 * c)) - Real.log (1 - 2 * c) / 2) =
      Real.exp (β ^ 2 / (2 * (1 - 2 * c))) * Real.exp (-(Real.log (1 - 2 * c) / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit, ← hs]
  ring

end GwExponent.Algebra
