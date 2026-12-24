-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbGaussLaw
import GwPaper.CbFieldBasic
import GwPaper.CcEta4

/-!
# Cb: the standard normal law `eta4` and the law of a point of an M_IQ field

`eta4 = ⊗_{k<4} N(0,1)` is Gaussian with mean 0 and covariance `I₄`, and `P.map (X θ) = eta4` for an M_IQ field.

## Proof plan
* `cb_eta4_isGaussian`: Mathlib `map_pi_eq_stdGaussian` (`(Measure.pi fun _ => gaussianReal 0 1).map (WithLp.toLp 2)
  = stdGaussian (EuclideanSpace ℝ (Fin 4))`, used in GwQ4/Gauss.lean); hence
  `eta4 = (stdGaussian _).map (WithLp.ofLp)` (`Measure.map_map`, `WithLp.ofLp_toLp`, `Measure.map_id`), and
  `isGaussian_map` with the continuous linear map `WithLp.ofLp` (`PiLp.continuousLinearEquiv`/`EuclideanSpace.equiv`).
* `cb_eta4_mean`: `integral_comp_eval`-style: `∫ v k ∂(Measure.pi μ) = ∫ x ∂(gaussianReal 0 1) = 0`
  (`MeasureTheory.integral_fintype_prod_eq_prod` with the other factors `1`, or `measurePreserving_eval`
  then `integral_id_gaussianReal`/`gaussianReal` mean lemma).
* `cb_eta4_cov`: `k = l`: second moment of `N(0,1)` is `1` (`variance_gaussianReal`, `integral_id_gaussianReal`);
  `k ≠ l`: independence of coordinates (`iIndepFun_pi`/`integral_fintype_prod_eq_prod` with
  `f i = if i = k ∨ i = l then id else 1`) gives `0 · 0`.
* `cb_pointLaw`: apply `cb_gauss_law_eq` with `ι = Unit`, `U₁ ω _ = X θ ω`, `U₂ v _ = v` under `eta4`
  (`HasGaussianLaw` of `U₁` from `cbField_gauss hX θ` mapped by the continuous linear map `v ↦ fun _ => v`;
  of `U₂` from `cb_eta4_isGaussian`); means `hX.mean_zero`/`cb_eta4_mean`, covariances
  `cbField_cov_self`/`cb_eta4_cov`; then compose with the evaluation at `()` (`Measure.map_map`).
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cb_eta4_isGaussian : IsGaussian eta4 := by
  exact cc_eta4_isGaussian

theorem cb_eta4_mean (k : Fin 4) : ∫ v, v k ∂eta4 = 0 := by
  exact cc_eta4_mean k

theorem cb_eta4_cov (k l : Fin 4) : ∫ v, v k * v l ∂eta4 = if k = l then 1 else 0 := by
  exact cc_eta4_cov k l

theorem cb_pointLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) (θ : Θ) : P.map (X θ) = eta4 := by
  have : IsProbabilityMeasure P := hX.isProb
  have : IsProbabilityMeasure eta4 := cc_eta4_isProb
  have : IsGaussian eta4 := cc_eta4_isGaussian
  have h₁ : HasGaussianLaw (fun ω (_ : Unit) => X θ ω) P := by
    have := (cbField_gauss hX θ).map_fun
      ((ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.id ℝ V4 :
        V4 →L[ℝ] (Unit → V4)))
    exact this
  have h₂ : HasGaussianLaw (fun (v : V4) (_ : Unit) => v) eta4 := by
    have : HasGaussianLaw (id : V4 → V4) eta4 := ⟨aemeasurable_id, by simpa using ‹IsGaussian eta4›⟩
    have := this.map_fun
      ((ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.id ℝ V4 :
        V4 →L[ℝ] (Unit → V4)))
    exact this
  have key := cb_gauss_law_eq h₁ h₂
    (fun i k => by simpa using (hX.mean_zero θ k).trans (cb_eta4_mean k).symm)
    (fun i k j l => by
      simpa using (cbField_cov_self hX θ k l).trans (cb_eta4_cov k l).symm)
  have e : Measurable (fun u : Unit → V4 => u ()) := measurable_pi_apply ()
  have := congrArg (fun m => m.map (fun u : Unit → V4 => u ())) key
  rw [Measure.map_map e (by exact (measurable_pi_iff.2 fun _ => hX.meas θ)),
    Measure.map_map e (by exact (measurable_pi_iff.2 fun _ => measurable_id))] at this
  simpa [Function.comp_def] using this

end GwPaper.Cr
