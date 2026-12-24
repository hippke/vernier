-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFaceEmb
import GwPaper.CgHessQuad

/-!
# CgGradDeriv: the face-gradient map is C¹ with derivative the face Hessian

For `G` of class C² and `Φ_J v = cgGrad G J (faceEmb J v)`:
* `cg_grad_continuous`, `cg_hess_continuous`: `θ ↦ cgGrad G J θ` and `θ ↦ cgHess G J θ` are continuous.
* `cg_grad_hasFDerivAt`: `HasFDerivAt Φ_J (toLin' (cgHess G J (faceEmb J v))) v` (as a continuous linear map).

## Proof plan
* Continuity: `hG.continuous_fderiv (by norm_num)` gives `Continuous (fderiv ℝ G)`; apply at `faceTan J i`
  (`continuous_pi`, `.clm_apply continuous_const`). Hessian entries: `k_i θ = fderiv G θ (faceTan J i)` is C¹
  (`(hG.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const`), so `fderiv k_i` is continuous
  (`ContDiff.continuous_fderiv` with `1 ≤ 1`); apply at `faceTan J j`; `continuous_matrix`/`continuous_pi` twice.
* Derivative: by `hasFDerivAt_pi` it suffices, for each `i`, that `v ↦ k_i (faceEmb J v)` has derivative
  `(fderiv k_i θ).comp Lemb` with `Lemb` from `cg_faceEmb_hasFDerivAt` (chain rule `HasFDerivAt.comp`, `k_i` differentiable).
  Identify: for `y`, `fderiv k_i θ (Σ_j y_j t_j) = Σ_j y_j cgHess G J θ i j = (cgHess *ᵥ y) i = toLin' (cgHess) y i`
  (`map_sum`, `map_smul`, `Matrix.toLin'_apply`, `Matrix.mulVec`, `dotProduct`, `mul_comm`). Use
  `LinearMap.coe_toContinuousLinearMap'` to evaluate the continuous linear map; `ContinuousLinearMap.ext`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cggd_k_contDiff {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (a : Θ) :
    ContDiff ℝ 1 (fun θ' => fderiv ℝ G θ' a) :=
  (hG.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private lemma cggd_k_hasFDerivAt {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (θ a : Θ) :
    HasFDerivAt (fun θ' => fderiv ℝ G θ' a)
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ G) θ)) θ :=
  (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp θ
    (((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) θ).hasFDerivAt

theorem cg_grad_continuous {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) : Continuous (cgGrad G J) := by
  have h : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  refine continuous_pi fun i => ?_
  exact h.clm_apply continuous_const

theorem cg_hess_continuous {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) : Continuous (cgHess G J) := by
  refine continuous_matrix fun i j => ?_
  exact ((cggd_k_contDiff hG (faceTan J i)).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem cg_grad_hasFDerivAt {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) (v : FreeIdx J → ℝ) :
    HasFDerivAt (fun v => cgGrad G J (faceEmb J v))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (cgHess G J (faceEmb J v)))) v := by
  rw [hasFDerivAt_pi']
  intro i
  have h1 := (cggd_k_hasFDerivAt hG (faceEmb J v) (faceTan J i)).comp v (cg_faceEmb_hasFDerivAt J v)
  refine HasFDerivAt.congr_fderiv
    (h1 : HasFDerivAt (fun x => cgGrad G J (faceEmb J x) i) _ v) ?_
  apply ContinuousLinearMap.ext
  intro y
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.apply_apply, Matrix.toLin'_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, cgHess]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cg_fderiv_apply_eq hG]
  ring

end GwPaper.Cr
