-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbGaussLaw
import GwPaper.CbObsMeas

/-!
# Cb: two M_IQ fields have the same path law and the same null law

The law of the path `θ ↦ X θ` on `Θ → V4` (product σ-algebra) is determined by the finite-dimensional laws
(π-system of measurable cylinders), and these are Gaussian with mean 0 and covariance `Rcov(γ(θ' - θ))`.
So `nullLaw` depends only on the model, not on the probability space (needed in `cb_power_antitone`, where
the garbled field lives on `Ω × Ω`).

## Proof plan
* `cb_pathLaw_eq`: `Measure.ext_of_generate_finite (measurableCylinders fun _ : Θ => V4)
  generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders` (both are probability measures:
  `Measure.isProbabilityMeasure_map (cbPath_measurable h.meas).aemeasurable`). For a cylinder
  `cylinder I S` (`measurableCylinders.eq_cylinder`, `MeasurableSet S`):
  `(P.map (cbPath X)) (cylinder (α := fun _ : Θ => V4) I S) = (P.map (fun ω => I.restrict (cbPath X ω))) S`
  (`Measure.map_apply`, `cylinder` = preimage under `I.restrict`, `Measure.map_map`).
  The finite-dimensional laws agree by `cb_gauss_law_eq` with `ι = ↥I`:
  `HasGaussianLaw` from `h.gaussian.hasGaussianLaw I`; means `h.mean_zero`; covariances `h.cov`.
* `cb_nullLaw_eq`: `nullLaw P X = (P.map (cbPath X)).map cbObsMap` (`Measure.map_map cbObsMap_measurable
  (cbPath_measurable ..)`, `cbObs0_eq`), then `cb_pathLaw_eq`.
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
  {X₁ : Θ → Ω₁ → V4} {X₂ : Θ → Ω₂ → V4}

private lemma cbpl_fdd (h₁ : IsMIQField P₁ X₁) (h₂ : IsMIQField P₂ X₂) (I : Finset Θ) :
    P₁.map (fun ω => I.restrict (cbPath X₁ ω)) = P₂.map (fun ω => I.restrict (cbPath X₂ ω)) := by
  refine cb_gauss_law_eq (ι := ↥I) (h₁.gaussian.hasGaussianLaw I) (h₂.gaussian.hasGaussianLaw I) ?_ ?_
  · intro i k
    simp only [Finset.restrict, cbPath]
    rw [h₁.mean_zero, h₂.mean_zero]
  · intro i k j l
    simp only [Finset.restrict, cbPath]
    rw [h₁.cov, h₂.cov]

theorem cb_pathLaw_eq (h₁ : IsMIQField P₁ X₁) (h₂ : IsMIQField P₂ X₂) :
    P₁.map (cbPath X₁) = P₂.map (cbPath X₂) := by
  have := h₁.isProb
  have := h₂.isProb
  refine ext_of_generate_finite (measurableCylinders fun _ : Θ => V4)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun t ht => ?_) (by simp)
  rw [measurableCylinders.eq_cylinder ht]
  have hS := measurableCylinders.measurableSet ht
  set I := measurableCylinders.finset ht
  set S := measurableCylinders.set ht
  have hm₁ : Measurable (fun ω => I.restrict (cbPath X₁ ω)) :=
    (Finset.measurable_restrict I).comp (cbPath_measurable h₁.meas)
  have hm₂ : Measurable (fun ω => I.restrict (cbPath X₂ ω)) :=
    (Finset.measurable_restrict I).comp (cbPath_measurable h₂.meas)
  have hc : MeasurableSet (cylinder (α := fun _ : Θ => V4) I S) := by
    unfold cylinder
    have hr : Measurable (I.restrict : (Θ → V4) → (∀ i : I, V4)) := Finset.measurable_restrict I
    exact hr hS
  have e₁ : (P₁.map (cbPath X₁)) (cylinder (α := fun _ : Θ => V4) I S) = (P₁.map (fun ω => I.restrict (cbPath X₁ ω))) S := by
    rw [Measure.map_apply (cbPath_measurable h₁.meas) hc, Measure.map_apply hm₁ hS]
    rfl
  have e₂ : (P₂.map (cbPath X₂)) (cylinder (α := fun _ : Θ => V4) I S) = (P₂.map (fun ω => I.restrict (cbPath X₂ ω))) S := by
    rw [Measure.map_apply (cbPath_measurable h₂.meas) hc, Measure.map_apply hm₂ hS]
    rfl
  rw [e₁, e₂, cbpl_fdd h₁ h₂ I]

private lemma cbpl_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Θ → Ω → V4)
    (hX : ∀ θ, Measurable (X θ)) : nullLaw P X = (P.map (cbPath X)).map cbObsMap := by
  unfold nullLaw
  rw [Measure.map_map cbObsMap_measurable (cbPath_measurable hX), cbObs0_eq]
  rfl

theorem cb_nullLaw_eq (h₁ : IsMIQField P₁ X₁) (h₂ : IsMIQField P₂ X₂) :
    nullLaw P₁ X₁ = nullLaw P₂ X₂ := by
  rw [cbpl_null P₁ X₁ h₁.meas, cbpl_null P₂ X₂ h₂.meas, cb_pathLaw_eq h₁ h₂]

end GwPaper.Cr
