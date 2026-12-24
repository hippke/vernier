-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcEta4

/-!
# CcCanon: the canonical correlated pair is a centred Gaussian law (package)

`ccPair g = (eta4 ⊗ eta4).map (z, w) ↦ (z, Rcov(g)ᵀ z + √(1-|g|²) w)` (CcDefs):
* `cc_canon_measurable`, `cc_pair_isProb`, `cc_pair_isGaussian`;
* `cc_pair_integrable_coord1/2`: coordinates are integrable;
* `cc_pair_mean1`, `cc_pair_mean2`: both components are centred.

## Proof plan
1. `ccCanon g` is linear: build `T : (V4 × V4) →L[ℝ] (V4 × V4)` as
   `(ContinuousLinearMap.fst ℝ V4 V4).prod (A.comp (fst) + s • snd)` with `A = Matrix.toLin' (Rcov g)ᵀ` made continuous by
   `LinearMap.toContinuousLinearMap` (finite dimension), `s = √(1-‖g‖²)`; `ccCanon g = ⇑T` by `funext; simp [ccCanon]`
   (`Matrix.toLin'_apply`). Measurability: `T.continuous.measurable`.
2. `cc_pair_isProb`: `isProbabilityMeasure_map` (with `cc_eta4_isProb` for both factors, `Measure.prod` instance).
3. `cc_pair_isGaussian`: `have := cc_eta4_isGaussian`; the product instance `IsGaussian (μ.prod ν)`
   (Mathlib `Gaussian/Basic.lean`) and `isGaussian_map T` after rewriting `ccCanon g = ⇑T`.
4. Means/integrability: `integral_map` (`cc_canon_measurable`), `(ccCanon g p).1 i = p.1 i`,
   `(ccCanon g p).2 i = Σ_k (Rcov g) k i * p.1 k + s * p.2 i` (`Matrix.mulVec`, `dotProduct`, `transpose_apply`);
   `integral_finsetSum`, `integral_const_mul`; integrals of `p.1 k` and `p.2 i` under `eta4.prod eta4` reduce to
   `eta4` (`integral_prod` + `integral_const`, or `MeasureTheory.integral_fun_fst`/`integral_fun_snd`) and
   CcEta4 `cc_eta4_mean`, `cc_eta4_integrable_coord` (`Integrable.comp_fst`/`comp_snd` style lemmas
   `Integrable.prod_mul`/`integrable_prod_iff`; probability measures).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- The canonical map as a continuous linear map. -/
private def cccanonT (g : ℂ) : (V4 × V4) →L[ℝ] (V4 × V4) :=
  (ContinuousLinearMap.fst ℝ V4 V4).prod
    ((LinearMap.toContinuousLinearMap (Matrix.toLin' (Rcov g).transpose)).comp (ContinuousLinearMap.fst ℝ V4 V4)
      + Real.sqrt (1 - ‖g‖ ^ 2) • ContinuousLinearMap.snd ℝ V4 V4)

private theorem cccanon_eq (g : ℂ) : ccCanon g = ⇑(cccanonT g) := by
  funext p
  simp [ccCanon, cccanonT, Matrix.toLin'_apply]

theorem cc_canon_measurable (g : ℂ) : Measurable (ccCanon g) := by
  rw [cccanon_eq]; exact (cccanonT g).continuous.measurable

theorem cc_pair_isProb (g : ℂ) : IsProbabilityMeasure (ccPair g) := by
  have := cc_eta4_isProb
  unfold ccPair
  infer_instance

theorem cc_pair_isGaussian (g : ℂ) : IsGaussian (ccPair g) := by
  have := cc_eta4_isGaussian
  unfold ccPair
  rw [cccanon_eq]
  infer_instance

private theorem cccanon_coord2 (g : ℂ) (i : Fin 4) :
    (fun p : V4 × V4 => (ccCanon g p).2 i) =
      fun p => (∑ k, Rcov g k i * p.1 k) + Real.sqrt (1 - ‖g‖ ^ 2) * p.2 i := by
  funext p
  simp [ccCanon, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private theorem cccanon_int_comp (g : ℂ) (i : Fin 4) :
    Integrable (fun p : V4 × V4 => (ccCanon g p).2 i) (eta4.prod eta4) := by
  have := cc_eta4_isProb
  rw [cccanon_coord2]
  have h1 : Integrable (fun p : V4 × V4 => ∑ k, Rcov g k i * p.1 k) (eta4.prod eta4) :=
    integrable_finsetSum _ fun k _ => ((cc_eta4_integrable_coord k).comp_fst eta4).const_mul _
  exact h1.add (((cc_eta4_integrable_coord i).comp_snd eta4).const_mul _)

theorem cc_pair_integrable_coord1 (g : ℂ) (i : Fin 4) : Integrable (fun p : V4 × V4 => p.1 i) (ccPair g) := by
  have := cc_eta4_isProb
  unfold ccPair
  rw [integrable_map_measure (by fun_prop) (cc_canon_measurable g).aemeasurable]
  exact (cc_eta4_integrable_coord i).comp_fst eta4

theorem cc_pair_integrable_coord2 (g : ℂ) (i : Fin 4) : Integrable (fun p : V4 × V4 => p.2 i) (ccPair g) := by
  unfold ccPair
  rw [integrable_map_measure (by fun_prop) (cc_canon_measurable g).aemeasurable]
  exact cccanon_int_comp g i

theorem cc_pair_mean1 (g : ℂ) (i : Fin 4) : ∫ p, p.1 i ∂(ccPair g) = 0 := by
  have := cc_eta4_isProb
  unfold ccPair
  rw [integral_map (cc_canon_measurable g).aemeasurable (by fun_prop)]
  have : (fun p : V4 × V4 => (ccCanon g p).1 i) = fun p => p.1 i := rfl
  rw [this, integral_fun_fst (fun z : V4 => z i), cc_eta4_mean]
  simp

theorem cc_pair_mean2 (g : ℂ) (i : Fin 4) : ∫ p, p.2 i ∂(ccPair g) = 0 := by
  have := cc_eta4_isProb
  unfold ccPair
  rw [integral_map (cc_canon_measurable g).aemeasurable (by fun_prop)]
  show ∫ p : V4 × V4, (fun q : V4 × V4 => (ccCanon g q).2 i) p ∂(eta4.prod eta4) = 0
  rw [cccanon_coord2, integral_add, integral_finsetSum, integral_const_mul]
  · have h1 : ∀ k, ∫ p : V4 × V4, Rcov g k i * p.1 k ∂(eta4.prod eta4) = 0 := by
      intro k
      rw [integral_const_mul, integral_fun_fst (fun z : V4 => z k), cc_eta4_mean]; simp
    simp only [h1, Finset.sum_const_zero, zero_add]
    rw [integral_fun_snd (fun z : V4 => z i), cc_eta4_mean]; simp
  · exact fun k _ => ((cc_eta4_integrable_coord k).comp_fst eta4).const_mul _
  · exact integrable_finsetSum _ fun k _ => ((cc_eta4_integrable_coord k).comp_fst eta4).const_mul _
  · exact ((cc_eta4_integrable_coord i).comp_snd eta4).const_mul _

end GwPaper.Cr
