-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpPrior
import GwPaper.OpIsoSphere

/-!
# OpRadial: the exact transfer for radial power functions

If the power of a test depends on the amplitude only through `|A|²` (every test that uses the data only through
F-statistic values, by U(2) invariance or because the observation law depends only on `|A|²`), then its average over
the physical prior equals its average over the isotropic prior of the same radius. This is the one-line reason why
all 2F-based statements (cells: Ik/If; field: Cr) hold verbatim for the physical population.

## Proof plan
* `op_radial_phys`: `integral_map` (`(measurable_const_smul s).aemeasurable`, the integrand composed with a measurable
  map is not needed: use `MeasureTheory.integral_map_of_stronglyMeasurable`? simpler: `ae_map_iff` is not required either):
  write `∫ A, F (∑ A i²) ∂((physPrior c).map (s • ·))`; by `op_physPrior_sphere` and `Measure.ae_map_iff`-free route:
  `(physPrior c).map (s • ·)` is a probability measure (`isProbabilityMeasure_map`) and
  `∀ᵐ B ∂((physPrior c).map (s • ·)), ∑ B i² = s² g c` (`ae_map_iff` with the measurable set
  `{B | ∑ B i² = s² g c}`, then `op_physPrior_sphere` and `∑ (s A i)² = s² ∑ A i²`); then `integral_congr_ae` to the
  constant `F (s² g c)` and `integral_const`, `measure_univ`, `one_smul`.
* `op_radial_iso`: identical with `op_isoPrior_sphere`.
* `op_radial_transfer`: `f` is a.e. equal to `F ∘ (∑ ·²)` on both measures with `F r := f (√r • Pi.single 0 1)`
  (`hf` applied to `A` and `√(∑ A²) • e₀`, whose squared norm is `∑ A²` by `Real.sq_sqrt`); conclude with the two
  lemmas above.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

/-- Helper: on a probability measure whose mass sits on the sphere `∑ B i ^ 2 = r`, the average of `F (∑ B i ^ 2)`
is `F r`. -/
private theorem op_radial_aux (ν : Measure V4) [IsProbabilityMeasure ν] (F : ℝ → ℝ) (r : ℝ)
    (h : ∀ᵐ B ∂ν, ∑ i, B i ^ 2 = r) : ∫ B, F (∑ i, B i ^ 2) ∂ν = F r := by
  have hc : (fun B : V4 => F (∑ i, B i ^ 2)) =ᵐ[ν] fun _ => F r :=
    h.mono fun B hB => by simp only [hB]
  rw [integral_congr_ae hc]
  simp

/-- Helper: the image of a sphere under `B ↦ s • B` is the sphere of radius `s² r`. -/
private theorem op_radial_sphere_smul (ν : Measure V4) (s r : ℝ) (h : ∀ᵐ A ∂ν, ∑ i, A i ^ 2 = r) :
    ∀ᵐ B ∂(ν.map (fun A : V4 => s • A)), ∑ i, B i ^ 2 = s ^ 2 * r := by
  have hset : MeasurableSet {B : V4 | ∑ i, B i ^ 2 = s ^ 2 * r} :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2) measurable_const
  refine (ae_map_iff (measurable_const_smul s).aemeasurable hset).mpr ?_
  filter_upwards [h] with A hA
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hA]

theorem op_radial_phys (F : ℝ → ℝ) (c s : ℝ) :
    ∫ A, F (∑ i, A i ^ 2) ∂((physPrior c).map (fun A => s • A)) = F (s ^ 2 * GwQ1.gOrient c) := by
  have : IsProbabilityMeasure ((physPrior c).map (fun A : V4 => s • A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul s).aemeasurable).mpr inferInstance
  exact op_radial_aux _ F _ (op_radial_sphere_smul _ s _ (op_physPrior_sphere c))

theorem op_radial_iso (F : ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    ∫ m, F (∑ i, m i ^ 2) ∂((GwQ7.isoPrior 4 lam).map (fun m => s • m)) = F (s ^ 2 * lam) := by
  have : IsProbabilityMeasure ((GwQ7.isoPrior 4 lam).map (fun m : V4 => s • m)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul s).aemeasurable).mpr inferInstance
  exact op_radial_aux _ F _ (op_radial_sphere_smul _ s _ (op_isoPrior_sphere hlam))

/-- The unit vector `e₀`. -/
private def op_radial_e0 : V4 := Pi.single (0 : Fin 4) (1 : ℝ)

private theorem op_radial_e0_sum (r : ℝ) (hr : 0 ≤ r) :
    ∑ i, (Real.sqrt r • op_radial_e0) i ^ 2 = r := by
  simp [op_radial_e0, Pi.single_apply, Real.sq_sqrt hr]

/-- **Exact transfer**: a power function that depends only on `|A|²` has the same average under the physical and
the isotropic prior (any depth scale `s`, any orientation `c`). -/
theorem op_radial_transfer (f : V4 → ℝ) (hf : ∀ A B : V4, ∑ i, A i ^ 2 = ∑ i, B i ^ 2 → f A = f B)
    (c s : ℝ) :
    ∫ A, f A ∂((physPrior c).map (fun A => s • A)) =
      ∫ m, f m ∂((GwQ7.isoPrior 4 (GwQ1.gOrient c)).map (fun m => s • m)) := by
  have hg : (0 : ℝ) ≤ GwQ1.gOrient c := by unfold GwQ1.gOrient; positivity
  have hfF : ∀ B : V4, f B = f (Real.sqrt (∑ i, B i ^ 2) • op_radial_e0) := fun B =>
    hf _ _ (by rw [op_radial_e0_sum _ (Finset.sum_nonneg fun i _ => sq_nonneg (B i))])
  calc ∫ A, f A ∂((physPrior c).map (fun A => s • A))
      = ∫ A, (fun r : ℝ => f (Real.sqrt r • op_radial_e0)) (∑ i, A i ^ 2)
          ∂((physPrior c).map (fun A => s • A)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun B => hfF B)
    _ = (fun r : ℝ => f (Real.sqrt r • op_radial_e0)) (s ^ 2 * GwQ1.gOrient c) :=
        op_radial_phys (fun r : ℝ => f (Real.sqrt r • op_radial_e0)) c s
    _ = (fun r : ℝ => f (Real.sqrt r • op_radial_e0)) (s ^ 2 * GwQ1.gOrient c) := rfl
    _ = ∫ m, (fun r : ℝ => f (Real.sqrt r • op_radial_e0)) (∑ i, m i ^ 2)
          ∂((GwQ7.isoPrior 4 (GwQ1.gOrient c)).map (fun m => s • m)) :=
        (op_radial_iso (fun r : ℝ => f (Real.sqrt r • op_radial_e0)) hg s).symm
    _ = ∫ m, f m ∂((GwQ7.isoPrior 4 (GwQ1.gOrient c)).map (fun m => s • m)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun m => (hfF m).symm)

end GwPaper.Op
