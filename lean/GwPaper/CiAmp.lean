-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# CiAmp: the population amplitude has squared norm `λ(D,c)`; the Gaussian direction is almost surely non-zero
(package of part Ci)

Statements:
* `ci_twoF_nonneg`: `0 ≤ twoF y`.
* `ci_twoF_smul`: `twoF (r • y) = r² twoF y`.
* `ci_twoF_unitDir`: `z ≠ 0 → twoF (unitDir z) = 1`.
* `ci_twoF_ampOf`: `z ≠ 0 → twoF (ampOf D c z) = lamOf D c` (uses `lamOf ≥ 0`, `GwQ1.lamOf_nonneg`).
* `ci_eta4_isProb`: `eta4` is a probability measure.
* `ci_eta4_ae_ne_zero`: `∀ᵐ z ∂eta4, z ≠ 0`.

## Proof plan
* `ci_twoF_nonneg`: `Finset.sum_nonneg` of `sq_nonneg`.
* `ci_twoF_smul`: `unfold twoF; simp [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]`.
* `ci_twoF_unitDir`: `twoF z > 0` (a non-zero coordinate `z i ≠ 0`: `Function.ne_iff`; `Finset.single_le_sum`,
  `pow_pos`/`sq_pos_of_ne_zero`); `ci_twoF_smul`, `inv_pow`, `Real.sq_sqrt`, `inv_mul_cancel₀`.
* `ci_twoF_ampOf`: `ci_twoF_smul`, `ci_twoF_unitDir`, `Real.sq_sqrt (GwQ1.lamOf_nonneg D c)`, `mul_one`.
* `ci_eta4_isProb`: `Measure.pi.instIsProbabilityMeasure`-type instance (`inferInstance` after `unfold eta4`;
  `gaussianReal` is a probability measure).
* `ci_eta4_ae_ne_zero`: `ae_iff`: `eta4 {z | ¬ z ≠ 0} = eta4 {0}`; `{0} ⊆ Set.pi univ (fun _ => {0})`;
  `Measure.pi_pi` gives `∏ i, gaussianReal 0 1 {0}`, each factor `0` (`gaussianReal` with variance `1 ≠ 0` has a density:
  `ProbabilityTheory.gaussianReal_absolutelyContinuous` / `NoAtoms` instance `measure_singleton`),
  `Finset.prod_eq_zero (Finset.mem_univ 0)`.

-/

open MeasureTheory ProbabilityTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem ci_twoF_nonneg (y : V4) : 0 ≤ twoF y := by
  unfold twoF
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (y i))

theorem ci_twoF_smul (r : ℝ) (y : V4) : twoF (r • y) = r ^ 2 * twoF y := by
  unfold twoF
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem ci_twoF_unitDir {z : V4} (hz : z ≠ 0) : twoF (unitDir z) = 1 := by
  have hpos : 0 < twoF z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hi' : z i ≠ 0 := by simpa using hi
    unfold twoF
    have h1 : 0 < z i ^ 2 := by positivity
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i))
  unfold unitDir
  rw [ci_twoF_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem ci_twoF_ampOf (D c : ℝ) {z : V4} (hz : z ≠ 0) : twoF (ampOf D c z) = GwQ1.lamOf D c := by
  unfold ampOf
  rw [ci_twoF_smul, ci_twoF_unitDir hz, mul_one, Real.sq_sqrt (GwQ1.lamOf_nonneg D c)]

theorem ci_eta4_isProb : IsProbabilityMeasure eta4 := by
  unfold eta4
  infer_instance

theorem ci_eta4_ae_ne_zero : ∀ᵐ z ∂eta4, z ≠ 0 := by
  rw [ae_iff]
  have h : {z : V4 | ¬ z ≠ 0} = {0} := by
    ext z
    simp
  rw [h]
  have : ∀ _ : Fin 4, NullSingletonClass (gaussianReal 0 1) :=
    fun _ => nullSingletonClass_gaussianReal one_ne_zero
  unfold eta4
  exact measure_singleton (0 : V4)

end GwPaper.Cr
