-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcNcxLaplace
import GwPaper.CcMgfDet
import GwPaper.CcGamma

/-!
# CcRadial: `|Z|²/2 ~ Gamma(2)` for `Z ~ N(0, I₄)` (package)

* `cc_map_twoF_half`: `eta4.map (twoF / 2) = ccGam2` (law `x e^{-x} dx` on `(0,∞)`);
* `cc_integral_twoF`: `∫ Φ(|z|²) d eta4 = ∫_0^∞ Φ(2x) x e^{-x} dx` for measurable `Φ`;
* `cc_integrable_twoF_iff`: `Φ(|z|²)` is `eta4`-integrable iff `Φ(2x) x e^{-x}` is integrable on `(0,∞)`.

Source: chi-square with 4 d.o.f. (`radMean`/`radSecond` of CrDefs are exactly these integrals).

## Proof plan
1. Both measures are probability measures (`Measure.map` of a probability measure under a measurable map,
   `twoF` continuous; CcGamma `cc_gam2_isProb`).
2. mgf on `Ioo (-1/2) (1/2)`: for `t` there, `integral_map` (`AEMeasurable` of `twoF/2`, continuous):
   `∫ e^{t y} d(map) = ∫ exp(t twoF z/2) d eta4 = ∫ exp(-(-t) twoF (0 + 1•z)/2) = 1/(1-t)²` by
   CcNcxLaplace `cc_ncx_laplace (a := -t) (s := 1) (v := 0)` (`1 + a = 1 - t > 0`; `twoF 0 = 0`, `zero_add`, `one_smul`).
   On the other side `∫ e^{t x} dccGam2 = ∫_{Ioi 0} e^{t x} x e^{-x} = 1/(1-t)²` (CcGamma `cc_integral_gam2`,
   `cc_integral_exp_w`, `mul_assoc`). Integrability: `integrable_map_measure` + `cc_ncx_integrable`, and
   `cc_integrable_gam2_iff` + `cc_integrableOn_pow_exp_w 0`.
3. `CcMgfDet.cc_measure_eq_of_mgf` with `δ = 1/2` gives `cc_map_twoF_half`.
4. `cc_integral_twoF`: `Φ (twoF z) = (fun y => Φ (2 * y)) (twoF z / 2)` (`mul_div_cancel₀`), `integral_map`
   (needs `AEStronglyMeasurable` of `fun y => Φ (2 y)` w.r.t. the map measure: from `Measurable Φ`), step 3,
   `cc_integral_gam2`.
5. `cc_integrable_twoF_iff`: `integrable_map_measure` and step 3, then `cc_integrable_gam2_iff`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem ccr_eta4_prob : IsProbabilityMeasure eta4 := by
  unfold eta4; infer_instance

private theorem ccr_meas_twoF : Measurable twoF := by
  unfold twoF; fun_prop

private theorem ccr_meas_half : Measurable (fun z : V4 => twoF z / 2) :=
  ccr_meas_twoF.div_const 2

private theorem ccr_exp_eq (t : ℝ) (z : V4) :
    Real.exp (t * (twoF z / 2)) = Real.exp (-(-t) * twoF ((0 : V4) + (1 : ℝ) • z) / 2) := by
  congr 1
  simp only [zero_add, one_smul]
  ring

private theorem ccr_int_comp (t : ℝ) (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Integrable (fun z : V4 => Real.exp (t * (twoF z / 2))) eta4 := by
  have h := cc_ncx_integrable (-t) 1 0 (by obtain ⟨h1, h2⟩ := ht; nlinarith)
  refine h.congr (ae_of_all _ fun z => ?_)
  exact (ccr_exp_eq t z).symm

private theorem ccr_int_val (t : ℝ) (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    ∫ z, Real.exp (t * (twoF z / 2)) ∂eta4 = 1 / (1 - t) ^ 2 := by
  have h := cc_ncx_laplace (-t) 1 0 (by obtain ⟨h1, h2⟩ := ht; nlinarith)
  have h0 : twoF (0 : V4) = 0 := by simp [twoF]
  simp only [zero_add, one_smul, h0, mul_zero, zero_div, Real.exp_zero, one_pow, mul_one] at h
  have e : ∀ z : V4, Real.exp (t * (twoF z / 2)) = Real.exp (- -t * twoF z / 2) := by
    intro z; congr 1; ring
  simp only [e]
  rw [h]
  congr 2

theorem cc_map_twoF_half : eta4.map (fun z : V4 => twoF z / 2) = ccGam2 := by
  have := ccr_eta4_prob
  have := cc_gam2_isProb
  have : IsProbabilityMeasure (eta4.map (fun z : V4 => twoF z / 2)) :=
    (Measure.isProbabilityMeasure_map_iff ccr_meas_half.aemeasurable).2 inferInstance
  refine cc_measure_eq_of_mgf (δ := 1 / 2) (by norm_num) ?_ ?_ ?_
  · intro t ht
    rw [integrable_map_measure (by fun_prop) ccr_meas_half.aemeasurable]
    exact ccr_int_comp t ht
  · intro t ht
    rw [cc_integrable_gam2_iff]
    have := cc_integrableOn_pow_exp_w 0 (c := t) (by obtain ⟨h1, h2⟩ := ht; linarith)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [pow_zero, one_mul, mul_assoc]
  · intro t ht
    rw [integral_map ccr_meas_half.aemeasurable (by fun_prop), ccr_int_val t ht,
      cc_integral_gam2]
    have h1 : t < 1 := by obtain ⟨h1, h2⟩ := ht; linarith
    rw [← cc_integral_exp_w h1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    ring

theorem cc_integral_twoF {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∫ z, Φ (twoF z) ∂eta4 = ∫ x in Ioi (0 : ℝ), Φ (2 * x) * x * Real.exp (-x) := by
  have h1 : ∀ z : V4, Φ (twoF z) = (fun y : ℝ => Φ (2 * y)) (twoF z / 2) := by
    intro z; simp only; rw [mul_div_cancel₀ _ (two_ne_zero)]
  simp only [h1]
  rw [← integral_map (φ := fun z : V4 => twoF z / 2) (f := fun y : ℝ => Φ (2 * y)) ccr_meas_half.aemeasurable (by exact (hΦ.comp (measurable_const.mul measurable_id)).aestronglyMeasurable),
    cc_map_twoF_half, cc_integral_gam2]

theorem cc_integrable_twoF_iff {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Integrable (fun z : V4 => Φ (twoF z)) eta4 ↔
      IntegrableOn (fun x => Φ (2 * x) * x * Real.exp (-x)) (Ioi 0) := by
  have h1 : ∀ z : V4, Φ (twoF z) = (fun y : ℝ => Φ (2 * y)) (twoF z / 2) := by
    intro z; simp only; rw [mul_div_cancel₀ _ (two_ne_zero)]
  simp only [h1]
  have hm : Measurable (fun y : ℝ => Φ (2 * y)) := hΦ.comp (measurable_const.mul measurable_id)
  rw [← cc_integrable_gam2_iff, ← cc_map_twoF_half,
    integrable_map_measure hm.aestronglyMeasurable ccr_meas_half.aemeasurable]
  rfl

end GwPaper.Cr
