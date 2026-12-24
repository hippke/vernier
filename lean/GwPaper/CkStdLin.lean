-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs
import GwPaper.ChGaussMom

/-!
# CkStdLin: a linear functional of a standard Gaussian vector is `N(0, |u|²)`

## Plan
* `chStd ι = Measure.pi (fun _ => gaussianReal 0 1)` is Gaussian: via `stdGaussian` on `EuclideanSpace ℝ ι`
  (`map_pi_eq_stdGaussian`, `isGaussian_stdGaussian`) or directly `isGaussian_of_map_eq_gaussianReal` with the
  characteristic function of the product (`charFun_pi`-type lemma, `charFun_gaussianReal`).
* `IsGaussian.map_eq_gaussianReal` for `L = Σ u_i x_i`; mean 0 (`integral_finset_sum`, each coordinate centred:
  `integral_id_gaussianReal` through `Measure.pi` marginals `measurePreserving_eval`); variance `Σ u_i²` (independence of
  coordinates: `ch_gm2` gives the second moment directly).
Expected 60-140 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckstdlin_gauss (ι : Type*) [Fintype ι] : IsGaussian (chStd ι) := by
  classical
  have h : chStd ι = (stdGaussian (EuclideanSpace ℝ ι)).map (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    have : (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) ∘ (WithLp.toLp 2) = id := rfl
    rw [this, Measure.map_id]; rfl
  rw [h]
  exact isGaussian_map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toContinuousLinearMap

theorem ck_std_lin {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (chStd ι).map (fun ξ => ∑ i, u i * ξ i) = gaussianReal 0 (∑ i, u i ^ 2).toNNReal := by
  classical
  have := ckstdlin_gauss ι
  let L : StrongDual ℝ (ι → ℝ) := ∑ i, u i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
  have hL : ∀ ξ, L ξ = ∑ i, u i * ξ i := by intro ξ; simp [L]
  have hfun : (fun ξ : ι → ℝ => ∑ i, u i * ξ i) = ⇑L := funext fun ξ => (hL ξ).symm
  rw [hfun, IsGaussian.map_eq_gaussianReal L]
  have hm : (chStd ι)[L] = 0 := by simp_rw [hL]; exact ch_gm1 u
  have hv : Var[L; chStd ι] = ∑ i, u i ^ 2 := by
    rw [variance_eq_sub (IsGaussian.memLp_dual _ L 2 (by simp))]
    have h2 : (chStd ι)[(L ^ 2 : (ι → ℝ) → ℝ)] = ∑ i, u i ^ 2 := by
      have : (L ^ 2 : (ι → ℝ) → ℝ) = fun ξ => (∑ i, u i * ξ i) * (∑ i, u i * ξ i) := by
        funext ξ; simp [hL, sq]
      rw [this, ch_gm2]; simp [sq]
    rw [h2, hm]; simp
  rw [hm, hv]

end GwPaper.Cr
