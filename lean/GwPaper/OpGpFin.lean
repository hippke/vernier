-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpGpFin: finite-dimensional laws of an M_IQ field are determined by the model

Two M_IQ fields (any probability spaces) have the same law of `(X θ)_{θ ∈ I}` for every finite `I`: both are centred
Gaussian vectors in `I → ℝ⁴` with covariance `Rcov (γ (θ' - θ))`.

## Proof plan
* `hX.gaussian.hasGaussianLaw I` (field `IsGaussianProcess.hasGaussianLaw`): the law `P.map (fun ω => I.restrict (X · ω))` is an
  `IsGaussian` measure on the finite-dimensional space `(i : I) → V4` (`HasGaussianLaw.isGaussian_map`).
* `ProbabilityTheory.IsGaussian.ext_covarianceBilinDual` (`Mathlib/Probability/Distributions/Gaussian/CharFun.lean`, l. 118):
  two Gaussian measures with equal means and equal `covarianceBilinDual` are equal. Means: every continuous linear functional
  `L` of `(i : I) → V4` is `x ↦ ∑ i k, L (single i (single k 1)) * x i k` (finite-dimensional basis expansion:
  `ContinuousLinearMap.map_sum` / `LinearMap.pi_apply_eq_sum_univ`), so `∫ L = ∑ coeff * ∫ X θ_i k = 0` by `mean_zero`
  (`integral_map` to move to `Ω`). Covariances: `covarianceBilinDual L L' = ∫ L x * L' x` (centred; lemma
  `covarianceBilinDual_apply`/`covariance_eq`), expand and use `hX.cov`, `hY.cov` termwise — equal.
* Integrability of coordinate products: `MemLp 2` of Gaussian coordinates (`IsGaussian.memLp_dual` / `HasGaussianLaw.memLp`),
  `MemLp.integrable_mul`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

/-- Basis expansion of a continuous linear functional on `(i : I) → V4`. -/
private lemma opgp_decomp {I : Finset Cr.Θ} (L : StrongDual ℝ ((i : I) → Cr.V4)) (x : (i : I) → Cr.V4) :
    L x = ∑ i : I, ∑ k : Fin 4,
      x i k * L (Pi.single i (fun j : Fin 4 => if k = j then (1 : ℝ) else 0)) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := LinearMap.pi_apply_eq_sum_univ
    ((L : ((i : I) → Cr.V4) →ₗ[ℝ] ℝ).comp (LinearMap.single ℝ (fun _ : I => Cr.V4) i)) (x i)
  simpa [smul_eq_mul] using h

private lemma opgp_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (θ : Cr.Θ) (k : Fin 4) : MemLp (fun ω => X θ ω k) 2 P :=
  have := hX.isProb
  (hX.gaussian.hasGaussianLaw_eval θ).memLp_two.eval k

private lemma opgp_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (I : Finset Cr.Θ) : Measurable (fun ω => I.restrict (fun θ => X θ ω)) :=
  measurable_pi_iff.mpr fun i => hX.meas i.1

private lemma opgp_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (I : Finset Cr.Θ) :
    (P.map (fun ω => I.restrict (fun θ => X θ ω)))[id] = 0 := by
  have := hX.isProb
  rw [integral_map (opgp_meas hX I).aemeasurable aestronglyMeasurable_id]
  ext i k
  have hint : ∀ (i : I), Integrable (fun ω => (I.restrict (fun θ => X θ ω)) i) P := fun i =>
    Integrable.of_eval fun k => (opgp_memLp hX i.1 k).integrable one_le_two
  rw [eval_integral (fun i => by simpa using hint i), eval_integral]
  · simpa using hX.mean_zero i.1 k
  · exact fun k => by simpa using (opgp_memLp hX i.1 k).integrable one_le_two

private lemma opgp_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (I : Finset Cr.Θ) (L L' : StrongDual ℝ ((i : I) → Cr.V4)) :
    covarianceBilinDual (P.map (fun ω => I.restrict (fun θ => X θ ω))) L L' =
      ∑ i : I, ∑ k : Fin 4, ∑ j : I, ∑ l : Fin 4,
        L (Pi.single i (fun m : Fin 4 => if k = m then (1 : ℝ) else 0)) *
        L' (Pi.single j (fun m : Fin 4 => if l = m then (1 : ℝ) else 0)) *
        Cr.Rcov (Cr.gam (j.1 - i.1)) k l := by
  have := hX.isProb
  have hG := hX.gaussian.hasGaussianLaw I
  have := hG.isGaussian_map
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id, opgp_mean hX I]
  simp only [sub_zero]
  rw [integral_map (opgp_meas hX I).aemeasurable (by fun_prop)]
  have hpt : ∀ ω, L (I.restrict (fun θ => X θ ω)) * L' (I.restrict (fun θ => X θ ω)) =
      ∑ i : I, ∑ k : Fin 4, ∑ j : I, ∑ l : Fin 4,
        L (Pi.single i (fun m : Fin 4 => if k = m then (1 : ℝ) else 0)) *
        L' (Pi.single j (fun m : Fin 4 => if l = m then (1 : ℝ) else 0)) * (X i.1 ω k * X j.1 ω l) := by
    intro ω
    rw [opgp_decomp L, opgp_decomp L', Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.restrict]
    ring
  simp_rw [hpt]
  have hi : ∀ (i : I) (k : Fin 4) (j : I) (l : Fin 4) (c : ℝ),
      Integrable (fun ω => c * (X i.1 ω k * X j.1 ω l)) P := fun i k j l c =>
    ((opgp_memLp hX i.1 k).integrable_mul (opgp_memLp hX j.1 l)).const_mul c
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi i k j l _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hi i k j l _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, hX.cov]

theorem op_miq_fin_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : Cr.Θ → Ω → Cr.V4} {Y : Cr.Θ → Ω' → Cr.V4} (hX : Cr.IsMIQField P X) (hY : Cr.IsMIQField P' Y)
    (I : Finset Cr.Θ) :
    P.map (fun ω => I.restrict (fun θ => X θ ω)) = P'.map (fun ω => I.restrict (fun θ => Y θ ω)) := by
  have := (hX.gaussian.hasGaussianLaw I).isGaussian_map
  have := (hY.gaussian.hasGaussianLaw I).isGaussian_map
  refine IsGaussian.ext_covarianceBilinDual (by rw [opgp_mean hX I, opgp_mean hY I]) ?_
  ext L L'
  rw [opgp_cov hX I L L', opgp_cov hY I L L']

end GwPaper.Op
