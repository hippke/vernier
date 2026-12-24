-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvGaussCdf

/-!
# Nv: the normal density and the Mills-ratio tail bound

`φ x = exp(-x²/2)/√(2π)`, `φ` is antitone on `[0, ∞)`, and `1 - Φ(z) ≤ φ(z)/z` for `z > 0`.

Proof plan.
* `gaussPdf_eq`: `gaussianPDFReal_def`/unfold: `(√(2π·1))⁻¹ * exp(-(x-0)²/(2·1))`; `NNReal.coe_one`,
  `sub_zero`, `mul_one`, `neg_div`; `div_eq_inv_mul`, `mul_comm`.
* `gaussPdf_antitoneOn`: by `gaussPdf_eq`, `exp(-x²/2)` is antitone on `Ici 0` (`Real.exp_le_exp`,
  `pow_le_pow_left₀`), divided by a positive constant.
* `one_sub_Phi_le_mills`: `one_sub_Phi`: `1 - Φ z = ∫_{Ioi z} φ ≤ ∫_{Ioi z} (x/z) φ x` (`setIntegral_mono_on`,
  `x/z ≥ 1` on `Ioi z`, `φ ≥ 0`; integrability of `x φ x` on `Ioi z`: `integrable_mul_exp_neg_mul_sq` /
  `integrableOn_Ioi_deriv_of_nonneg`); and `∫_{Ioi z} x φ x = φ z` since `-φ` is an antiderivative of
  `x φ x` tending to 0 (`integral_Ioi_of_hasDerivAt_of_tendsto`; derivative of `exp(-x²/2)` by
  `HasDerivAt.exp`, limit by `Real.tendsto_exp_atBot` composed with `-x²/2 → -∞`).
-/

open MeasureTheory Set ProbabilityTheory Real

namespace GwPaper.Nv

theorem gaussPdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π) := by
  rw [gaussianPDFReal_def]
  simp [div_eq_inv_mul, mul_comm]

theorem gaussPdf_antitoneOn : AntitoneOn (gaussianPDFReal 0 1) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rw [gaussPdf_eq, gaussPdf_eq]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  linarith

private lemma nvgt_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => -gaussianPDFReal 0 1 x) (x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1
    simp
  have h2 := (h1.exp).neg.div_const (Real.sqrt (2 * π))
  have h3 : (fun x : ℝ => -gaussianPDFReal 0 1 x)
      = fun x => (-Real.exp (-(x ^ 2 / 2))) / Real.sqrt (2 * π) := by
    funext y; rw [gaussPdf_eq]; ring
  rw [h3]
  convert h2 using 1
  rw [gaussPdf_eq]; ring

private lemma nvgt_tendsto : Filter.Tendsto (fun x : ℝ => -gaussianPDFReal 0 1 x) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun x : ℝ => -(x ^ 2 / 2)) Filter.atTop Filter.atBot := by
    apply Filter.tendsto_neg_atTop_atBot.comp
    apply Filter.Tendsto.atTop_div_const (by norm_num)
    exact Filter.tendsto_pow_atTop (by norm_num)
  have h2 := (Real.tendsto_exp_atBot.comp h).div_const (Real.sqrt (2 * π))
  have h3 := h2.neg
  simp only [zero_div, neg_zero] at h3
  convert h3 using 1
  funext y; simp only [Function.comp]; rw [gaussPdf_eq]

private lemma nvgt_int {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun x => x * gaussianPDFReal 0 1 x) (Ioi z) ∧
    ∫ x in Ioi z, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 z := by
  have hd : ∀ x ∈ Ioi z, HasDerivAt (fun x : ℝ => -gaussianPDFReal 0 1 x) (x * gaussianPDFReal 0 1 x) x :=
    fun x _ => nvgt_deriv x
  have hc : ContinuousWithinAt (fun x : ℝ => -gaussianPDFReal 0 1 x) (Ici z) z :=
    (nvgt_deriv z).continuousAt.continuousWithinAt
  have hnn : ∀ x ∈ Ioi z, 0 ≤ x * gaussianPDFReal 0 1 x := by
    intro x hx
    have : 0 < x := lt_trans hz hx
    exact mul_nonneg this.le (gaussianPDFReal_nonneg _ _ _)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd hnn nvgt_tendsto
  refine ⟨hi, ?_⟩
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi nvgt_tendsto
  rw [this]; ring

theorem one_sub_Phi_le_mills {z : ℝ} (hz : 0 < z) : 1 - Phi z ≤ gaussianPDFReal 0 1 z / z := by
  obtain ⟨hi, hv⟩ := nvgt_int hz
  rw [one_sub_Phi]
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Ioi z) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hi2 : IntegrableOn (fun x => (1 / z) * (x * gaussianPDFReal 0 1 x)) (Ioi z) := hi.const_mul _
  calc ∫ x in Ioi z, gaussianPDFReal 0 1 x
      ≤ ∫ x in Ioi z, (1 / z) * (x * gaussianPDFReal 0 1 x) := by
        apply setIntegral_mono_on hint hi2 measurableSet_Ioi
        intro x hx
        have hx' : z < x := hx
        have h0 := gaussianPDFReal_nonneg (0:ℝ) (1:NNReal) x
        have : 1 ≤ (1 / z) * x := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hz]; linarith
        nlinarith
    _ = gaussianPDFReal 0 1 z / z := by
        rw [integral_const_mul, hv]; ring

end GwPaper.Nv
