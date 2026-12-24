-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpU2

/-!
# OpGpRot: an orthogonal, complex-linear rotation of an M_IQ field is an M_IQ field

## Proof plan (fields of `Cr.IsMIQField`)
* `isProb`: `hX.isProb`. `meas`: `(Matrix.mulVec U)` is continuous linear (`Matrix.toLin'`, `LinearMap.continuous_of_finiteDimensional`),
  composed with `hX.meas θ`.
* `gaussian`: `ProbabilityTheory.IsGaussianProcess.comp_left` with `L θ := (Matrix.toLin' U).toContinuousLinearMap`
  (`Mathlib/Probability/Distributions/Gaussian/IsGaussianProcess/Basic.lean`, lemma `comp_left`), `funext` to match
  `fun θ ω => U.mulVec (X θ ω)`.
* `mean_zero`: `(U *ᵥ X θ ω) i = ∑ k, U i k * X θ ω k` (`Matrix.mulVec`, `dotProduct`), `integral_finsetSum` (integrable: Gaussian
  coordinates are in L² — `hX.gaussian.hasGaussianLaw_eval` gives `HasGaussianLaw (X θ)`; coordinates of a Gaussian vector
  are integrable: `HasGaussianLaw.integrable`/`IsGaussian.integrable_dual` style, or from `hX.cov θ θ i i` finite second moment
  — prefer the Gaussian-law route), `integral_mul_left`, `hX.mean_zero`.
* `cov`: expand both coordinates, `integral_finsetSum` twice (products of Gaussian coordinates are integrable:
  `Integrable.mul` of `MemLp 2` functions, `MemLp.integrable_mul`), `hX.cov`, and the matrix identity
  `∑ k l, U i k * Rcov g k l * U j l = (U * Rcov g * Uᵀ) i j = (Rcov g * U * Uᵀ) i j = Rcov g i j`
  (`hcomm`, `mul_eq_one_comm.mp hU`).
* `smooth`: `(Matrix.toLin' U).toContinuousLinearMap.contDiff.comp (hX.smooth ω)`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal Matrix

namespace GwPaper.Op

theorem op_miq_rot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : Uᵀ * U = 1)
    (hcomm : ∀ g : ℂ, U * Cr.Rcov g = Cr.Rcov g * U) :
    Cr.IsMIQField P (fun θ ω => U.mulVec (X θ ω)) := by
  classical
  have := hX.isProb
  have hmem : ∀ θ i, MemLp (fun ω => X θ ω i) 2 P := fun θ i =>
    ((hX.gaussian.hasGaussianLaw_eval θ).eval i).memLp_two
  have hint : ∀ θ i, Integrable (fun ω => X θ ω i) P := fun θ i => (hmem θ i).integrable (by norm_num)
  have hcoord : ∀ θ ω i, (U.mulVec (X θ ω)) i = ∑ k, U i k * X θ ω k := by
    intro θ ω i; simp [Matrix.mulVec, dotProduct]
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  refine ⟨hX.isProb, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    have hc : Continuous (fun x : Cr.V4 => U.mulVec x) :=
      (Matrix.toLin' U).toContinuousLinearMap.continuous
    exact hc.measurable.comp (hX.meas θ)
  · exact hX.gaussian.comp_left (fun _ => (Matrix.toLin' U).toContinuousLinearMap)
  · intro θ i
    simp_rw [hcoord]
    rw [integral_finsetSum _ (fun k _ => (hint θ k).const_mul _)]
    simp [integral_const_mul, hX.mean_zero]
  · intro θ θ' i j
    have hterm : ∀ k l, Integrable (fun ω => U i k * X θ ω k * (U j l * X θ' ω l)) P := by
      intro k l
      have := ((hmem θ k).integrable_mul (hmem θ' l)).const_mul (U i k * U j l)
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    simp_rw [hcoord, Finset.sum_mul_sum]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hterm k l))]
    have h1 : ∀ k, ∫ ω, ∑ l, U i k * X θ ω k * (U j l * X θ' ω l) ∂P
        = ∑ l, U i k * U j l * Cr.Rcov (Cr.gam (θ' - θ)) k l := by
      intro k
      rw [integral_finsetSum _ (fun l _ => hterm k l)]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have : (fun ω => U i k * X θ ω k * (U j l * X θ' ω l))
          = fun ω => (U i k * U j l) * (X θ ω k * X θ' ω l) := by
        funext ω; ring
      rw [this, integral_const_mul, hX.cov]
    simp_rw [h1]
    have key : (U * Cr.Rcov (Cr.gam (θ' - θ)) * Uᵀ) i j = Cr.Rcov (Cr.gam (θ' - θ)) i j := by
      rw [hcomm, Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← key]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  · intro ω
    exact (Matrix.toLin' U).toContinuousLinearMap.contDiff.comp (hX.smooth ω)

end GwPaper.Op
