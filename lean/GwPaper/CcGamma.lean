-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcGamma: Gamma(2) integrals (package)

Statements (`w(x) = x e^{-x}` on `(0, ∞)`):
* `cc_integrableOn_pow_exp_w`: `x^k e^{c x} w(x)` is integrable on `(0, ∞)` for every `c < 1`.
* `cc_integral_pow_w`: `∫_0^∞ x^k w(x) dx = (k+1)!`.
* `cc_integral_exp_w`: `∫_0^∞ e^{t x} w(x) dx = 1/(1-t)²` for `t < 1`.
* `ccGam2` is a probability measure; integrals and integrability against `ccGam2` are the weighted integrals on `Ioi 0`.

Source: elementary; used by CcLagBasic, CcLagOrth, CcRadial.

## Proof plan
1. `cc_integrableOn_pow_exp_w`: rewrite the integrand on `Ioi 0` as `x^(k+1) * exp(-(1-c) x)`; Mathlib
   `integrableOn_rpow_mul_exp_neg_mul_rpow` or `Real.GammaIntegral_convergent` after the substitution `y = (1-c) x`;
   simplest: `integrableOn_Ioi_rpow_mul_exp_neg_mul` style lemma — search `exp_neg_mul` + `rpow` in
   `Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean` (`integral_rpow_mul_exp_neg_mul_Ioi` sits there, and its
   proof contains the integrability statement). Convert `x ^ (k+1 : ℕ)` to `x ^ ((k+2 : ℝ) - 1)` with `Real.rpow_natCast`
   on `Ioi 0` (`IntegrableOn.congr_fun` with `EqOn` on `Ioi 0`).
2. `cc_integral_pow_w`: `integral_rpow_mul_exp_neg_mul_Ioi (a := k+2) (r := 1)` gives `Γ(k+2)`; `Real.Gamma_nat_eq_factorial`.
   Use `setIntegral_congr_fun measurableSet_Ioi` to pass from `x^k * (x * exp(-x))` to `x^((k+2)-1) * exp(-(1*x))`.
3. `cc_integral_exp_w`: same lemma with `a = 2`, `r = 1 - t`: `(1/(1-t))^2 * Γ(2) = 1/(1-t)^2` (`Real.Gamma_two`).
4. `cc_gam2_isProb`: `isProbabilityMeasure_iff`, `withDensity_apply _ MeasurableSet.univ`, `Measure.restrict_univ`,
   `ofReal_integral_eq_lintegral_ofReal` + step 2 with `k = 0`.
5. `cc_integral_gam2`: `ccGam2 = withDensity (fun x => ((⟨x * exp(-x) ⊔ 0, _⟩ : ℝ≥0) : ℝ≥0∞))` — easiest via
   `integral_withDensity_eq_integral_toReal_smul₀` (density `ENNReal.ofReal (x * exp (-x))`, a.e. finite), then
   `ENNReal.toReal_ofReal` on `Ioi 0` (nonnegative there) and `setIntegral_congr_fun`.
6. `cc_integrable_gam2_iff`: `integrable_withDensity_iff_integrable_smul₀` (or `integrable_withDensity_iff`) and the same
   pointwise identification on `Ioi 0`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Euler-type integral: `x^(a-1) e^{-r x}` is integrable on `(0, ∞)` for `a, r > 0`. -/
theorem cc_int_rpow_exp (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(r * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := r)
    (by linarith) one_pos hr
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

theorem cc_integrableOn_pow_exp_w (k : ℕ) {c : ℝ} (hc : c < 1) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.exp (c * x) * (x * Real.exp (-x))) (Ioi 0) := by
  have h := cc_int_rpow_exp ((k : ℝ) + 2) (1 - c) (by positivity) (by linarith)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx' : (0 : ℝ) < x := hx
  dsimp only
  rw [show (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [show -((1 - c) * x) = c * x + -x by ring, Real.exp_add]
  ring

theorem cc_integral_pow_w (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * (x * Real.exp (-x)) = ((k + 1).factorial : ℝ) := by
  have h1 : ∫ x in Ioi (0 : ℝ), x ^ k * (x * Real.exp (-x))
      = ∫ x in Ioi (0 : ℝ), x ^ ((k : ℝ) + 2 - 1) * Real.exp (-((1 : ℝ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    show x ^ k * (x * Real.exp (-x)) = x ^ ((k : ℝ) + 2 - 1) * Real.exp (-((1 : ℝ) * x))
    rw [show (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simp only [one_mul]
    ring
  have hG : Real.Gamma ((k : ℝ) + 2) = ((k + 1).factorial : ℝ) := by
    rw [show (k : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [h1, integral_rpow_mul_exp_neg_mul_Ioi (by positivity) one_pos, hG]
  simp

theorem cc_integral_exp_w {t : ℝ} (ht : t < 1) :
    ∫ x in Ioi (0 : ℝ), Real.exp (t * x) * (x * Real.exp (-x)) = 1 / (1 - t) ^ 2 := by
  have h1 : ∫ x in Ioi (0 : ℝ), Real.exp (t * x) * (x * Real.exp (-x))
      = ∫ x in Ioi (0 : ℝ), x ^ ((2 : ℝ) - 1) * Real.exp (-((1 - t) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    show Real.exp (t * x) * (x * Real.exp (-x)) = x ^ ((2 : ℝ) - 1) * Real.exp (-((1 - t) * x))
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show -((1 - t) * x) = t * x + -x by ring, Real.exp_add]
    ring
  rw [h1, integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by linarith : (0 : ℝ) < 1 - t),
    Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow]

theorem cc_gam2_isProb : IsProbabilityMeasure ccGam2 := by
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
    have h := cc_integrableOn_pow_exp_w 0 (c := 0) (by norm_num)
    simpa using h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ => x * Real.exp (-x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (le_of_lt (show (0 : ℝ) < x from hx)) (Real.exp_pos _).le
  have hval : ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
    have h := cc_integral_pow_w 0
    simpa using h
  constructor
  unfold ccGam2
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]
  simp

theorem cc_integral_gam2 (F : ℝ → ℝ) :
    ∫ x, F x ∂ccGam2 = ∫ x in Ioi (0 : ℝ), F x * x * Real.exp (-x) := by
  unfold ccGam2
  have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (x * Real.exp (-x)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : (0 : ℝ) < x := hx
  show (ENNReal.ofReal (x * Real.exp (-x))).toReal • F x = F x * x * Real.exp (-x)
  rw [ENNReal.toReal_ofReal (mul_nonneg hx'.le (Real.exp_pos _).le), smul_eq_mul]
  ring

theorem cc_integrable_gam2_iff (F : ℝ → ℝ) :
    Integrable F ccGam2 ↔ IntegrableOn (fun x => F x * x * Real.exp (-x)) (Ioi 0) := by
  unfold ccGam2
  have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (x * Real.exp (-x)) := by fun_prop
  rw [integrable_withDensity_iff hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  unfold IntegrableOn
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : (0 : ℝ) < x := hx
  show F x * (ENNReal.ofReal (x * Real.exp (-x))).toReal = F x * x * Real.exp (-x)
  rw [ENNReal.toReal_ofReal (mul_nonneg hx'.le (Real.exp_pos _).le)]
  ring

end GwPaper.Cr
