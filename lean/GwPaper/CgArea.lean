-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgGradDeriv
import GwPaper.CgAMeas

/-!
# CgArea: area inequality for the face-gradient map (no injectivity, no non-degeneracy)

`vol(Φ_J '' A) ≤ ∫_A |det cgHess G J (faceEmb J v)| dv` for `A = cgA G J u ε`, `Φ_J v = cgGrad G J (faceEmb J v)`.
This replaces the counting area formula / Banach indicatrix of the design notes: Mathlib's
`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv` (Mathlib/MeasureTheory/Function/Jacobian.lean) needs neither
injectivity nor Sard.

## Proof plan
`have := addHaar_image_le_lintegral_abs_det_fderiv (μ := volume) (cg_cgA_measurable hG J u ε)
  (fun v _ => (cg_grad_hasFDerivAt hG J v).hasFDerivWithinAt)`
(`volume` on `FreeIdx J → ℝ` is an add-Haar measure: instance `MeasureTheory.Measure.IsAddHaarMeasure` for `Measure.pi`).
Then rewrite the determinant: `ContinuousLinearMap.det (LinearMap.toContinuousLinearMap M') = LinearMap.det M'`
(`ContinuousLinearMap.det`, `LinearMap.coe_toContinuousLinearMap`) and `LinearMap.det_toLin'`
(Mathlib/LinearAlgebra/Determinant.lean). `simpa` or `convert this using 3`.
Edge case `k = 0` (vertices) is covered: the space is a point, `det = 1`, `volume` is the Dirac mass.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_area {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) (u ε : ℝ) :
    volume ((fun v => cgGrad G J (faceEmb J v)) '' cgA G J u ε) ≤
      ∫⁻ v in cgA G J u ε, ENNReal.ofReal |(cgHess G J (faceEmb J v)).det| := by
  have h := addHaar_image_le_lintegral_abs_det_fderiv (μ := (volume : Measure (FreeIdx J → ℝ)))
    (cg_cgA_measurable hG J u ε)
    (f := fun v => cgGrad G J (faceEmb J v))
    (fun v _ => (cg_grad_hasFDerivAt hG J v).hasFDerivWithinAt)
  refine h.trans (le_of_eq ?_)
  refine lintegral_congr fun v => ?_
  congr 2
  rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']

end GwPaper.Cr
