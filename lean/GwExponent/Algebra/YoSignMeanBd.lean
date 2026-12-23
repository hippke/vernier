-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoSignMeanInt

/-!
# The sign mean is linear up to a cubic error (package `YoSignMeanBd`, part Yo)

Statements.
* for `c ≥ 0`: `2c/√(2π) - c³/(3√(2π)) ≤ ∫_{-c}^{c} φ ≤ 2c/√(2π)`;
* for every `x`: `|gSignMean(√(π/2) x) - x| ≤ (π/12) |x|³`.
Source: ONE_BIT.md sect. "Converse": "The sign mean is `2Φ(√(π/2) μ) - 1 = μ + O(|μ|³)`"; the constant `π/12` is the
exact cubic Taylor coefficient (numerically the ratio approaches 1 as `x → 0`, `yo_numerics/check1.py`).

Proof plan.
* `φ(t) = (√(2π))⁻¹ exp(-t²/2)` (`gaussianPDFReal`, `NNReal.coe_one`, `mul_one`, `sub_zero`); on `[-c, c]`:
  `1 - t²/2 ≤ exp(-t²/2) ≤ 1` (`Real.add_one_le_exp`, `Real.exp_le_one_iff`).
  `intervalIntegral.integral_mono_on` (both sides continuous: `fun_prop`), `intervalIntegral.integral_const`,
  `integral_pow` (`∫_{-c}^{c} t² = 2c³/3`), `intervalIntegral.integral_sub`, `intervalIntegral.integral_const_mul`.
* Cubic bound: case `x ≥ 0`, `c = √(π/2) x ≥ 0`: `yo_gSignMean_eq_integral`; `2c/√(2π) = x` and
  `c³/(3√(2π)) = π x³/12` (`Real.sqrt_mul_self`, `Real.sq_sqrt`, `Real.sqrt_div`, write `√(2π) = 2 √(π/2)`:
  `Real.sqrt_eq_iff`, `ring_nf`); so `x - πx³/12 ≤ gSignMean(c) ≤ x`, `abs_le`.
  Case `x < 0`: `yo_gSignMean_neg` and the case `-x > 0` (`mul_neg`, `abs_neg`, `Odd.pow_neg`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The standard Gaussian density as `(√(2π))⁻¹ exp(-t²/2)`. -/
private lemma yo_pdf_eq (t : ℝ) :
    gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
  simp [gaussianPDFReal]
  left; ring

theorem yo_pdf_interval_bounds {c : ℝ} (hc : 0 ≤ c) :
    2 * c / Real.sqrt (2 * Real.pi) - c ^ 3 / (3 * Real.sqrt (2 * Real.pi)) ≤
        ∫ t in (-c)..c, gaussianPDFReal 0 1 t ∧
      ∫ t in (-c)..c, gaussianPDFReal 0 1 t ≤ 2 * c / Real.sqrt (2 * Real.pi) := by
  set s := Real.sqrt (2 * Real.pi) with hs
  have hcc : -c ≤ c := by linarith
  have hpdf : (fun t => gaussianPDFReal 0 1 t) = fun t => s⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    funext t; exact yo_pdf_eq t
  have hcont : Continuous (fun t : ℝ => s⁻¹ * Real.exp (-(t ^ 2 / 2))) := by fun_prop
  have hlo : Continuous (fun t : ℝ => s⁻¹ * (1 - t ^ 2 / 2)) := by fun_prop
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hup_int : ∫ t in (-c)..c, s⁻¹ * (1 : ℝ) = 2 * c / s := by
    simp; field_simp; ring
  have hlo_int : ∫ t in (-c)..c, s⁻¹ * (1 - t ^ 2 / 2) =
      2 * c / s - c ^ 3 / (3 * s) := by
    have h1 : ∫ t in (-c)..c, s⁻¹ * (1 - t ^ 2 / 2) =
        s⁻¹ * ((∫ t in (-c)..c, (1 : ℝ)) - (∫ t in (-c)..c, t ^ 2) / 2) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_div]
    rw [h1, integral_pow]
    simp
    field_simp
    ring
  rw [hpdf]
  constructor
  · rw [← hlo_int]
    apply intervalIntegral.integral_mono_on hcc
      (hlo.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    intro t _
    have := Real.add_one_le_exp (-(t ^ 2 / 2))
    have : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2 / 2)) := by linarith
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hs0.le)
  · rw [← hup_int]
    apply intervalIntegral.integral_mono_on hcc
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro t _
    have : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hs0.le)

/-- Nonnegative case of the cubic bound. -/
private lemma yo_cubic_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |gSignMean (Real.sqrt (Real.pi / 2) * x) - x| ≤ Real.pi / 12 * |x| ^ 3 := by
  set r := Real.sqrt (Real.pi / 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (2 * Real.pi) = 2 * r := by
    rw [hr, show 2 * Real.pi = 4 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc : 0 ≤ r * x := mul_nonneg hr0 hx
  obtain ⟨h1, h2⟩ := yo_pdf_interval_bounds hc
  rw [← yo_gSignMean_eq_integral hc, hs] at h1 h2
  have e1 : 2 * (r * x) / (2 * r) = x := by field_simp
  have e2 : (r * x) ^ 3 / (3 * (2 * r)) = Real.pi / 6 * x ^ 3 / 2 := by
    have : (r * x) ^ 3 = r ^ 2 * r * x ^ 3 := by ring
    rw [this, hrsq]; field_simp; ring
  rw [e1, e2] at h1
  rw [e1] at h2
  rw [abs_of_nonneg hx, abs_le]
  constructor <;> nlinarith [pow_nonneg hx 3, Real.pi_pos]

theorem yo_gSignMean_cubic (x : ℝ) :
    |gSignMean (Real.sqrt (Real.pi / 2) * x) - x| ≤ Real.pi / 12 * |x| ^ 3 := by
  rcases le_or_gt 0 x with hx | hx
  · exact yo_cubic_nonneg hx
  · have h := yo_cubic_nonneg (x := -x) (by linarith)
    rw [mul_neg, yo_gSignMean_neg, abs_neg] at h
    rw [← abs_neg]
    convert h using 2; ring

end GwExponent.Algebra
