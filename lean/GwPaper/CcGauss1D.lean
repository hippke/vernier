-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcGauss1D: one-dimensional Gaussian quadratic-exponential integral (package)

For reals `a, s, v` with `1 + a s² > 0` and `W ~ N(0,1)`:
* `cc_gauss1d_integrable`: `w ↦ exp(-a (v + s w)²/2)` is integrable under `gaussianReal 0 1`;
* `cc_gauss1d`: `E exp(-a (v + s W)²/2) = exp(-a v²/(2(1 + a s²))) / √(1 + a s²)`.
(`a` may be negative; only `1 + a s² > 0` is needed.) Checked numerically.

## Proof plan
1. `integral_gaussianReal_eq_integral_smul` (variance `1 ≠ 0`): `E φ(W) = ∫ gaussianPDFReal 0 1 w • φ(w) dw`;
   `gaussianPDFReal 0 1 w = (√(2π))⁻¹ exp(-w²/2)` (`gaussianPDFReal_def`, simp).
2. The integrand is `(√(2π))⁻¹ exp(B w² + C w + D)` with `B = -(1 + a s²)/2 < 0`, `C = -a s v`, `D = -a v²/2`
   (`Real.exp_add`, `ring_nf` on the exponent).
3. Complex route: `integral_cexp_quadratic (hb : B.re < 0) C D`: `∫ cexp(B x² + C x + D) = (π/(-B))^{1/2} cexp(D - C²/(4B))`;
   take real parts / use `Complex.ofReal_exp` and `integral_ofReal` (`integral_re`), and `Complex.ofReal_cpow` for
   `(π/(-B))^{1/2} = √(2π/(1 + a s²))` (`Real.sqrt_eq_rpow`). Algebra: `D - C²/(4B) = -a v²/(2(1 + a s²))`
   (`field_simp; ring`), `(√(2π))⁻¹ √(2π/(1+as²)) = 1/√(1+as²)` (`Real.sqrt_div`, `Real.sqrt_mul`).
   Alternatively real route: substitute `w ↦ w - a s v/(1 + a s²)` (`integral_add_right_eq_self`) and
   `integral_gaussian` (`∫ exp(-b x²) = √(π/b)`).
4. Integrability: `integrable_cexp_quadratic'` (complex) or `integrable_exp_neg_mul_sq` after the shift, then
   `Integrable.const_mul`; transfer to `gaussianReal` with `integrable_gaussianReal_iff`/`gaussianReal_absolutelyContinuous`
   and `integrable_withDensity_iff` (the gaussian law is `volume.withDensity (gaussianPDF 0 1)`, `gaussianReal_of_var_ne_zero`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- pdf times integrand as a shifted Gaussian. -/
private lemma ccg1_key (a s v : ℝ) (h : 0 < 1 + a * s ^ 2) (w : ℝ) :
    gaussianPDFReal 0 1 w * Real.exp (-a * (v + s * w) ^ 2 / 2) =
      ((Real.sqrt (2 * π))⁻¹ * Real.exp (-a * v ^ 2 / (2 * (1 + a * s ^ 2)))) *
        Real.exp (-((1 + a * s ^ 2) / 2) * (w - (-a * s * v / (1 + a * s ^ 2))) ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma ccg1_integrable_pdf (a s v : ℝ) (h : 0 < 1 + a * s ^ 2) :
    Integrable (fun w : ℝ => gaussianPDFReal 0 1 w * Real.exp (-a * (v + s * w) ^ 2 / 2)) := by
  simp_rw [ccg1_key a s v h]
  refine Integrable.const_mul ?_ _
  have := (integrable_exp_neg_mul_sq (b := (1 + a * s ^ 2) / 2) (by positivity))
  have h2 := this.comp_sub_right (-a * s * v / (1 + a * s ^ 2))
  convert h2 using 2 with w

theorem cc_gauss1d_integrable (a s v : ℝ) (h : 0 < 1 + a * s ^ 2) :
    Integrable (fun w : ℝ => Real.exp (-a * (v + s * w) ^ 2 / 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine (ccg1_integrable_pdf a s v h).congr (ae_of_all _ fun w => ?_)
  simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 w)]

theorem cc_gauss1d (a s v : ℝ) (h : 0 < 1 + a * s ^ 2) :
    ∫ w, Real.exp (-a * (v + s * w) ^ 2 / 2) ∂(gaussianReal 0 1) =
      Real.exp (-a * v ^ 2 / (2 * (1 + a * s ^ 2))) / Real.sqrt (1 + a * s ^ 2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp_rw [smul_eq_mul, ccg1_key a s v h]
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (fun w : ℝ => Real.exp (-((1 + a * s ^ 2) / 2) * w ^ 2))
    (-a * s * v / (1 + a * s ^ 2))]
  rw [integral_gaussian]
  have e : π / ((1 + a * s ^ 2) / 2) = (2 * π) / (1 + a * s ^ 2) := by field_simp
  rw [e, Real.sqrt_div (by positivity)]
  have h1 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (1 + a * s ^ 2) := Real.sqrt_pos.2 h
  field_simp

end GwPaper.Cr
