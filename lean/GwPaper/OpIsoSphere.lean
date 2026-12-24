-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpIsoSphere: the isotropic prior lives on the sphere `|m|² = λ`

## Proof plan
`GwQ7.isoPrior 4 λ = (gaussC 4).map (fun g => (√λ / √(∑ g i²)) • g)`. `ae_map_iff` (measurable target set,
`GwQ7.measurable_isoMap`). Under `gaussC 4 = Measure.pi (fun _ => gaussianReal 0 1)` the point `0` is null:
`{g | g = 0} ⊆ {g | g 0 = 0}` = preimage of `{0}` under the coordinate, whose law is `gaussianReal 0 1`
(`Measure.pi` marginal: `MeasureTheory.Measure.pi_map_eval` / `measurePreserving_eval`), and `gaussianReal 0 1 {0} = 0`
(`NoAtoms` instance of `gaussianReal` with nonzero variance, `measure_singleton`). For `g ≠ 0`, `s = ∑ g i² > 0` and
`∑ ((√λ/√s) g i)² = (λ/s) s = λ` (`Real.sq_sqrt`, `Finset.mul_sum`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_isoPrior_sphere {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ m ∂GwQ7.isoPrior 4 lam, ∑ i, m i ^ 2 = lam := by
  unfold GwQ7.isoPrior
  have hmeas := GwQ7.measurable_isoMap 4 lam
  have hset : MeasurableSet {m : Fin 4 → ℝ | ∑ i, m i ^ 2 = lam} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [ae_map_iff hmeas.aemeasurable hset]
  have hnull : ∀ᵐ g ∂GwQ7.gaussC 4, g 0 ≠ 0 := by
    have hm : Measure.map (fun g : Fin 4 → ℝ => g 0) (GwQ7.gaussC 4) = gaussianReal 0 1 := by
      unfold GwQ7.gaussC
      exact (measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 1) 0).map_eq
    have h1 : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
      have : (gaussianReal 0 1) {0} = 0 := by
        exact gaussianReal_absolutelyContinuous 0 (one_ne_zero) (by simp)
      rw [ae_iff]; simpa using this
    rw [← hm] at h1
    exact (ae_map_iff (measurable_pi_apply 0).aemeasurable (measurableSet_singleton 0).compl).mp h1
  filter_upwards [hnull] with g hg
  have hs : 0 < ∑ i, g i ^ 2 := by
    have : 0 < g 0 ^ 2 := by positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => g i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, div_pow, Real.sq_sqrt hlam, Real.sq_sqrt hs.le]
  field_simp

end GwPaper.Op
