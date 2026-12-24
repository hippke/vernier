-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFaceEmb
import GwPaper.CgSecond1D
import GwPaper.CgHessQuad

/-!
# CgHessNeg: second-order condition along a face

If `v₀` is a local maximum of `g v = G (faceEmb J v) - ⟨z, faceEmb J v⟩` with `G` of class C², then
`-(cgHess G J (faceEmb J v₀))` is positive semidefinite.

## Proof plan
`Matrix.PosSemidef.of_dotProduct_mulVec_nonneg` (Mathlib/LinearAlgebra/Matrix/PosDef.lean):
* Hermitian: `(cg_hess_symm hG J _).neg`.
* For `x`: `star x ⬝ᵥ (-H) *ᵥ x = -(Σ_i Σ_i' x_i x_i' H i i')` (`star_trivial`, `Matrix.neg_mulVec`, `dotProduct_neg`,
  `dotProduct`, `mulVec`, `Finset.mul_sum`, ring). Let `θ₀ = faceEmb J v₀`, `y = Σ x_i • faceTan J i`,
  `φ t = g (v₀ + t • x) = G (θ₀ + t • y) - cgDot z θ₀ - t * cgDot z y` (`cg_faceEmb_add_smul`, linearity of `cgDot`).
  `IsLocalMax φ 0` (`hloc.comp_continuous`), `φ` continuous, so `deriv (deriv φ) 0 ≤ 0` (`cg_deriv2_nonpos_of_isLocalMax`).
  `deriv (deriv φ) 0 = deriv (deriv (t ↦ G (θ₀ + t • y))) 0`: the affine part has derivative the constant
  `cgDot z y` (`deriv_sub`, `deriv_const_sub`, `deriv_mul_const`), so `deriv φ = deriv h - const` everywhere and the second
  derivatives agree (`funext` then `deriv_sub_const`). Finally `cg_deriv2_line` and `cg_hess_quad`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_hess_negSemidef {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) {z : Θ} {J : Face} {v₀ : FreeIdx J → ℝ}
    (hloc : IsLocalMax (fun v => G (faceEmb J v) - cgDot z (faceEmb J v)) v₀) :
    (-(cgHess G J (faceEmb J v₀))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((cg_hess_symm hG J _).neg) ?_
  intro x
  set H := cgHess G J (faceEmb J v₀) with hH
  set y : Θ := ∑ i : FreeIdx J, x i • faceTan J i with hy
  set θ₀ := faceEmb J v₀ with hθ₀
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hquad : dotProduct (star x) (Matrix.mulVec (-H) x) = -(∑ i : FreeIdx J, ∑ i' : FreeIdx J, x i * x i' * H i i') := by
    simp only [star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.neg_apply]
    ring
  rw [hquad, ← cg_hess_quad hG J θ₀ x, ← hy, ← cg_deriv2_line hG θ₀ y]
  set c : ℝ := cgDot z y with hc
  set h : ℝ → ℝ := fun t => G (θ₀ + t • y) with hh
  set φ : ℝ → ℝ := fun t => h t - cgDot z θ₀ - t * c with hφ
  have hdot : ∀ t : ℝ, cgDot z (θ₀ + t • y) = cgDot z θ₀ + t * c := by
    intro t
    simp only [cgDot, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hφeq : ∀ t : ℝ, φ t = (fun v => G (faceEmb J v) - cgDot z (faceEmb J v)) (v₀ + t • x) := by
    intro t
    simp only [hφ, hh]
    rw [cg_faceEmb_add_smul, hdot]
    ring
  have hmax : IsLocalMax φ 0 := by
    have hcont : Continuous (fun t : ℝ => v₀ + t • x) := by fun_prop
    have hloc' : IsLocalMax (fun v => G (faceEmb J v) - cgDot z (faceEmb J v))
        ((fun t : ℝ => v₀ + t • x) 0) := by simpa using hloc
    have := hloc'.comp_continuous (g := fun t : ℝ => v₀ + t • x) hcont.continuousAt
    refine IsLocalMax.congr this ?_
    exact Filter.Eventually.of_forall fun t => (hφeq t).symm
  have hhd : ∀ t, HasDerivAt h (fderiv ℝ G (θ₀ + t • y) y) t := by
    intro t
    have hline : HasDerivAt (fun t : ℝ => θ₀ + t • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add θ₀
    exact (hG1 (θ₀ + t • y)).hasFDerivAt.comp_hasDerivAt t hline
  have hφd : ∀ t, HasDerivAt φ (fderiv ℝ G (θ₀ + t • y) y - c) t := by
    intro t
    have := (((hhd t).sub_const (cgDot z θ₀)).sub ((hasDerivAt_id t).mul_const c))
    convert this using 1
    · funext s; simp [hφ]
    · ring
  have hφcont : ContinuousAt φ 0 := (hφd 0).continuousAt
  have h2 := cg_deriv2_nonpos_of_isLocalMax hφcont hmax
  have hder : deriv φ = fun t => deriv h t - c := by
    funext t
    rw [(hφd t).deriv, (hhd t).deriv]
  rw [hder, deriv_sub_const] at h2
  linarith

end GwPaper.Cr
