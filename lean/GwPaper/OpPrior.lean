-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpAmp

/-!
# OpPrior: the physical prior is a probability measure on the sphere `|A|² = g(c)`

## Proof plan
* `op_unifAng_isProb`: `unifAng = (ofReal (2π))⁻¹ • volume.restrict (Ico 0 (2π))`; `Measure.smul_apply`,
  `Measure.restrict_apply_univ`, `Real.volume_Ico` = `ofReal (2π)`, `ENNReal.inv_mul_cancel` (`2π > 0`: `Real.pi_pos`).
* `op_unifSign_isProb`: `(2)⁻¹ • (dirac true + dirac false) univ = 2⁻¹ * 2 = 1` (`ENNReal.inv_mul_cancel`).
* `op_physDir_isProb`, `op_torus_isProb`, `op_physPrior_isProb`: products (`Measure.prod_prod` on `univ`, or the
  instance `MeasureTheory.Measure.prod.instIsProbabilityMeasure` once the factors are instances) and `Measure.map` of a
  measurable map (`isProbabilityMeasure_map` with `op_measurable_ampPhys`, `op_measurable_physAmp`).
* `op_physPrior_sphere`: `ae_map_iff` (measurable set `{A | ∑ A i² = g c}`: `measurableSet_eq_fun` of continuous maps)
  and `op_physAmp_normSq` (holds everywhere, so `Filter.Eventually.of_forall`).
* `op_physPrior_eq`: `ext s hs`; `Measure.map_apply`; `physDir = unifSign.prod T` with `T = unifAng.prod unifAng`;
  `Measure.prod_apply` and `lintegral` over `unifSign` = `2⁻¹ (f true + f false)` (`lintegral_smul_measure`,
  `lintegral_add_measure`, `lintegral_dirac`); the slice at `true` is `torus c s`, at `false` `torus (-c) s`
  (`sgn` unfolds by `rfl`; `Measure.map_apply` for `torus`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_unifAng_isProb : IsProbabilityMeasure unifAng := by
  constructor
  unfold unifAng
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

theorem op_unifSign_isProb : IsProbabilityMeasure unifSign := by
  constructor
  unfold unifSign
  rw [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance op_inst_unifAng : IsProbabilityMeasure unifAng := op_unifAng_isProb

instance op_inst_unifSign : IsProbabilityMeasure unifSign := op_unifSign_isProb

theorem op_physDir_isProb : IsProbabilityMeasure physDir := by
  unfold physDir
  infer_instance

instance op_inst_physDir : IsProbabilityMeasure physDir := op_physDir_isProb

theorem op_torus_isProb (μ : ℝ) : IsProbabilityMeasure (torus μ) := by
  unfold torus
  infer_instance

instance op_inst_torus (μ : ℝ) : IsProbabilityMeasure (torus μ) := op_torus_isProb μ

theorem op_physPrior_isProb (c : ℝ) : IsProbabilityMeasure (physPrior c) := by
  unfold physPrior
  infer_instance

instance op_inst_physPrior (c : ℝ) : IsProbabilityMeasure (physPrior c) := op_physPrior_isProb c

/-- The physical prior lives on the sphere `|A|² = g(c)` (as the isotropic prior `isoPrior 4 (g c)`). -/
theorem op_physPrior_sphere (c : ℝ) : ∀ᵐ A ∂physPrior c, ∑ i, A i ^ 2 = GwQ1.gOrient c := by
  unfold physPrior
  have hm : Measurable (fun A : V4 => ∑ i, A i ^ 2) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2
  have hset : MeasurableSet {A : V4 | ∑ i, A i ^ 2 = GwQ1.gOrient c} :=
    measurableSet_eq_fun hm measurable_const
  exact (ae_map_iff (op_measurable_physAmp c).aemeasurable hset).mpr
    (Filter.Eventually.of_forall fun q => op_physAmp_normSq c q)

/-- The physical prior is the average of the two torus laws `cos ι = ±c`. -/
theorem op_physPrior_eq (c : ℝ) : physPrior c = (2 : ℝ≥0∞)⁻¹ • (torus c + torus (-c)) := by
  ext s hs
  have hT : ∀ μ : ℝ, torus μ s = (unifAng.prod unifAng) ((fun q : ℝ × ℝ => ampPhys μ q.1 q.2) ⁻¹' s) := by
    intro μ
    unfold torus
    exact Measure.map_apply (op_measurable_ampPhys μ) hs
  have hsc : MeasurableSet (physAmp c ⁻¹' s) := op_measurable_physAmp c hs
  rw [Measure.smul_apply, Measure.add_apply, hT c, hT (-c), smul_eq_mul]
  unfold physPrior physDir
  rw [Measure.map_apply (op_measurable_physAmp c) hs, Measure.prod_apply hsc]
  unfold unifSign
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]
  have e1 : (Prod.mk true ⁻¹' (physAmp c ⁻¹' s)) = (fun q : ℝ × ℝ => ampPhys c q.1 q.2) ⁻¹' s := rfl
  have e2 : (Prod.mk false ⁻¹' (physAmp c ⁻¹' s)) = (fun q : ℝ × ℝ => ampPhys (-c) q.1 q.2) ⁻¹' s := rfl
  rw [e1, e2]

end GwPaper.Op
