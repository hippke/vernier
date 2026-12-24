-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcGaussPair
import GwPaper.CcCanonCov

/-!
# CcLaws: identification of the laws in `cc_radial_moments` and `cc_pair_cov_le` (package)

* `cc_law_vec`: a Gaussian `U : Ω' → ℝ⁴` with `E U_i = 0`, `E U_i U_j = δ_ij` has law `eta4`;
* `cc_pair_map_fst`, `cc_pair_map_snd`: both marginals of `ccPair g` are `eta4` (`|g| ≤ 1` for the second);
* `cc_law_pair`: under the hypotheses of `cc_pair_cov_le` the law of `(U, U')` is `ccPair g`;
* `cc_pair_cov_le_hyps` (vacuity check): `(p.1, p.2)` under `ccPair g` satisfies all hypotheses of `cc_pair_cov_le`.

## Proof plan
1. `cc_law_vec`: `haveI := hG.isGaussian_map` (field of `HasGaussianLaw`), `haveI := cc_eta4_isGaussian`;
   `CcGaussExt.cc_gauss_ext_V4`; the moments of `Q.map U` are `∫ U ω i ∂Q` etc. by `integral_map hG.aemeasurable`
   (integrands continuous, hence `AEStronglyMeasurable`); compare with CcEta4 `cc_eta4_mean`, `cc_eta4_cov`.
2. `cc_pair_map_fst/snd`: `Measure.map` of a Gaussian under the continuous linear `fst`/`snd` is Gaussian
   (`isGaussian_map (ContinuousLinearMap.fst ℝ V4 V4)`); moments by `integral_map` and CcCanon/CcCanonCov
   (`cc_pair_mean1/2`, `cc_pair_cov11`, `cc_pair_cov22`); `cc_gauss_ext_V4`.
3. `cc_law_pair`: `CcGaussPair.cc_gauss_ext_pair` for `Q.map (U, U')` (Gaussian by `hG`) and `ccPair g`
   (CcCanon `cc_pair_isGaussian`); moments: `integral_map hG.aemeasurable`, then `hmean`, `hcovU`, `hcross`, `hcovU'`
   against `cc_pair_mean1/2`, `cc_pair_cov11/12/22`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

theorem cc_law_vec {U : Ω' → V4} (hG : HasGaussianLaw U Q) (hmean : ∀ i, ∫ ω, U ω i ∂Q = 0)
    (hcov : ∀ i j, ∫ ω, U ω i * U ω j ∂Q = if i = j then 1 else 0) :
    Q.map U = eta4 := by
  have := hG.isGaussian_map
  have := cc_eta4_isGaussian
  refine cc_gauss_ext_V4 (fun i => ?_) (fun i j => ?_)
  · rw [integral_map hG.aemeasurable (continuous_apply i).aestronglyMeasurable, cc_eta4_mean]
    exact hmean i
  · rw [integral_map hG.aemeasurable (by fun_prop), cc_eta4_cov]
    exact hcov i j

theorem cc_pair_map_fst (g : ℂ) : (ccPair g).map Prod.fst = eta4 := by
  have := cc_pair_isGaussian g
  have := cc_eta4_isGaussian
  have hmeas : Measurable (Prod.fst : V4 × V4 → V4) := measurable_fst
  have : IsGaussian ((ccPair g).map Prod.fst) :=
    (inferInstance : IsGaussian ((ccPair g).map (ContinuousLinearMap.fst ℝ V4 V4)))
  refine cc_gauss_ext_V4 (fun i => ?_) (fun i j => ?_)
  · rw [integral_map hmeas.aemeasurable (continuous_apply i).aestronglyMeasurable, cc_eta4_mean]
    exact cc_pair_mean1 g i
  · rw [integral_map hmeas.aemeasurable (by fun_prop), cc_eta4_cov]
    exact cc_pair_cov11 g i j

theorem cc_pair_map_snd (g : ℂ) (hg : ‖g‖ ≤ 1) : (ccPair g).map Prod.snd = eta4 := by
  have := cc_pair_isGaussian g
  have := cc_eta4_isGaussian
  have hmeas : Measurable (Prod.snd : V4 × V4 → V4) := measurable_snd
  have : IsGaussian ((ccPair g).map Prod.snd) :=
    (inferInstance : IsGaussian ((ccPair g).map (ContinuousLinearMap.snd ℝ V4 V4)))
  refine cc_gauss_ext_V4 (fun i => ?_) (fun i j => ?_)
  · rw [integral_map hmeas.aemeasurable (continuous_apply i).aestronglyMeasurable, cc_eta4_mean]
    exact cc_pair_mean2 g i
  · rw [integral_map hmeas.aemeasurable (by fun_prop), cc_eta4_cov]
    exact cc_pair_cov22 g hg i j

theorem cc_law_pair {U U' : Ω' → V4} (hG : HasGaussianLaw (fun ω => (U ω, U' ω)) Q)
    (hmean : ∀ i, ∫ ω, U ω i ∂Q = 0 ∧ ∫ ω, U' ω i ∂Q = 0)
    (hcovU : ∀ i j, ∫ ω, U ω i * U ω j ∂Q = if i = j then 1 else 0)
    (hcovU' : ∀ i j, ∫ ω, U' ω i * U' ω j ∂Q = if i = j then 1 else 0)
    {g : ℂ} (hcross : ∀ i j, ∫ ω, U ω i * U' ω j ∂Q = Rcov g i j) (hg : ‖g‖ ≤ 1) :
    Q.map (fun ω => (U ω, U' ω)) = ccPair g := by
  have := hG.isGaussian_map
  have := cc_pair_isGaussian g
  refine cc_gauss_ext_pair (fun i => ?_) (fun i => ?_) (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
  · rw [integral_map hG.aemeasurable (by fun_prop), cc_pair_mean1]
    exact (hmean i).1
  · rw [integral_map hG.aemeasurable (by fun_prop), cc_pair_mean2]
    exact (hmean i).2
  · rw [integral_map hG.aemeasurable (by fun_prop), cc_pair_cov11]
    exact hcovU i j
  · rw [integral_map hG.aemeasurable (by fun_prop), cc_pair_cov12]
    exact hcross i j
  · rw [integral_map hG.aemeasurable (by fun_prop), cc_pair_cov22 g hg]
    exact hcovU' i j

/-- Vacuity check for `cc_pair_cov_le`: the canonical pair satisfies all of its hypotheses.
Plan: `IsGaussian.hasGaussianLaw_id` (with `cc_pair_isGaussian`; `(fun p => (p.1, p.2)) = id`), CcCanon
`cc_pair_mean1/2`, CcCanonCov `cc_pair_cov11/22/12`. -/
theorem cc_pair_cov_le_hyps (g : ℂ) (hg : ‖g‖ ≤ 1) :
    HasGaussianLaw (fun p : V4 × V4 => (p.1, p.2)) (ccPair g) ∧
      (∀ i, ∫ p, p.1 i ∂(ccPair g) = 0 ∧ ∫ p, p.2 i ∂(ccPair g) = 0) ∧
      (∀ i j, ∫ p, p.1 i * p.1 j ∂(ccPair g) = if i = j then 1 else 0) ∧
      (∀ i j, ∫ p, p.2 i * p.2 j ∂(ccPair g) = if i = j then 1 else 0) ∧
      (∀ i j, ∫ p, p.1 i * p.2 j ∂(ccPair g) = Rcov g i j) := by
  have := cc_pair_isGaussian g
  refine ⟨?_, fun i => ⟨cc_pair_mean1 g i, cc_pair_mean2 g i⟩, cc_pair_cov11 g, cc_pair_cov22 g hg,
    cc_pair_cov12 g⟩
  have h : (fun p : V4 × V4 => (p.1, p.2)) = id := rfl
  rw [h]
  exact IsGaussian.hasGaussianLaw_id

end GwPaper.Cr
