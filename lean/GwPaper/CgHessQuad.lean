-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgHessQuad: second derivative on lines, symmetry and quadratic form of the face Hessian

For `G : Θ → ℝ` of class C²:
* `cg_fderiv_apply_eq`: `fderiv (θ' ↦ fderiv G θ' a) θ b = fderiv (fderiv G) θ b a`.
* `cg_hess_symm`: `cgHess G J θ` is symmetric (`IsHermitian` over ℝ), by Schwarz (`ContDiffAt.isSymmSndFDerivAt`).
* `cg_deriv2_line`: `deriv (deriv (t ↦ G (θ + t • y))) 0 = fderiv (θ' ↦ fderiv G θ' y) θ y`.
* `cg_hess_quad`: with `y = Σ_i x_i faceTan J i`, that equals `Σ_i Σ_i' x_i x_i' (cgHess G J θ) i i'`.

## Proof plan
* `cg_fderiv_apply_eq`: `θ' ↦ fderiv G θ' a = (ContinuousLinearMap.apply ℝ ℝ a) ∘ fderiv G`; `fderiv G` is differentiable
  (`hG.fderiv_right (m := 1) (by norm_num)` then `.differentiable one_ne_zero`); `fderiv_clm_apply` with constant `a`
  (`fderiv_const`, zero term) or `(ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp`; simp.
* `cg_hess_symm`: `Matrix.IsHermitian` = `Hᴴ = H`; `ext i j`; `star_trivial`; reduce both entries by `cg_fderiv_apply_eq` to
  `fderiv (fderiv G) θ t_j t_i` vs `... t_i t_j`; `(hG.contDiffAt).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])` (n = 2 ≥ 2 for ℝ).
* `cg_deriv2_line`: `h t := G (θ + t • y)`; `HasDerivAt h (fderiv G (θ + t•y) y) t` for all `t` (chain rule), so
  `deriv h = fun t => fderiv G (θ + t • y) y` (`funext`, `HasDerivAt.deriv`); the latter is `k (θ + t • y)` with
  `k = fun θ' => fderiv G θ' y` differentiable (as above), so its derivative at 0 is `fderiv k θ y` (chain rule again).
* `cg_hess_quad`: `cg_fderiv_apply_eq` turns the LHS into `B y y` with `B = fderiv (fderiv G) θ` bilinear; expand
  `y = Σ x_i t_i` in both slots (`map_sum`, `map_smul`, `ContinuousLinearMap.sum_apply`, `smul_apply`), then
  `B t_i' t_i = cgHess G J θ i i'` by `cg_fderiv_apply_eq` again; reorder with `Finset.sum_comm` and `mul_comm`/`ring`.
  (Symmetry is NOT needed if the indices are matched as in `cgHess`: `cgHess i j = B t_j t_i`.)
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cghq_diff {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) : Differentiable ℝ (fderiv ℝ G) :=
  (hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

private lemma cghq_hasFDerivAt {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (θ a : Θ) :
    HasFDerivAt (fun θ' => fderiv ℝ G θ' a)
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ G) θ)) θ :=
  (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp θ ((cghq_diff hG) θ).hasFDerivAt

theorem cg_fderiv_apply_eq {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (θ a b : Θ) :
    fderiv ℝ (fun θ' => fderiv ℝ G θ' a) θ b = fderiv ℝ (fderiv ℝ G) θ b a := by
  rw [(cghq_hasFDerivAt hG θ a).fderiv]
  simp

theorem cg_hess_symm {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) (θ : Θ) : (cgHess G J θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  unfold cgHess
  rw [cg_fderiv_apply_eq hG, cg_fderiv_apply_eq hG]
  exact (hG.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])) _ _

theorem cg_deriv2_line {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (θ y : Θ) :
    deriv (deriv (fun t : ℝ => G (θ + t • y))) 0 = fderiv ℝ (fun θ' => fderiv ℝ G θ' y) θ y := by
  have hG1 : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => θ + t • y) y t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const y).const_add θ
  have h1 : deriv (fun t : ℝ => G (θ + t • y)) = fun t => fderiv ℝ G (θ + t • y) y := by
    funext t
    exact ((hG1 (θ + t • y)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [h1]
  have h2 := (cghq_hasFDerivAt hG (θ + (0 : ℝ) • y) y).comp_hasDerivAt (0 : ℝ) (hline 0)
  rw [cg_fderiv_apply_eq hG]
  have h4 := h2.deriv
  simp only [Function.comp_def] at h4
  simpa using h4

theorem cg_hess_quad {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) (θ : Θ) (x : FreeIdx J → ℝ) :
    fderiv ℝ (fun θ' => fderiv ℝ G θ' (∑ i : FreeIdx J, x i • faceTan J i)) θ (∑ i : FreeIdx J, x i • faceTan J i) =
      ∑ i : FreeIdx J, ∑ i' : FreeIdx J, x i * x i' * cgHess G J θ i i' := by
  rw [cg_fderiv_apply_eq hG]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  unfold cgHess
  rw [cg_fderiv_apply_eq hG]
  ring

end GwPaper.Cr
