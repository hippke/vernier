-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpGpFin

/-!
# OpGpLaw: the law of an M_IQ field on path space is determined by the model

The process law `P.map (fun ω θ => X θ ω)` on `Θ → ℝ⁴` (product σ-algebra) is the same for every M_IQ field.

## Proof plan
* Measurability of `ω ↦ (θ ↦ X θ ω)`: `measurable_pi_iff.2 hX.meas`.
* Both sides are probability measures; they agree on measurable cylinders
  `cylinder I S = (I.restrict) ⁻¹' S` (`MeasureTheory.cylinder`, `MeasureTheory.measurableCylinders`): `Measure.map_apply`
  twice and `op_miq_fin_law hX hY I` evaluated at `S` (`Measure.map_apply` with `Finset.measurable_restrict`).
* Cylinders form a π-system generating the product σ-algebra: `MeasureTheory.isPiSystem_measurableCylinders`,
  `MeasureTheory.generateFrom_measurableCylinders` (`Mathlib/MeasureTheory/Constructions/Cylinders.lean`); conclude with
  `MeasureTheory.ext_of_generate_finite`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_miq_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : Cr.Θ → Ω → Cr.V4} {Y : Cr.Θ → Ω' → Cr.V4} (hX : Cr.IsMIQField P X) (hY : Cr.IsMIQField P' Y) :
    P.map (fun ω θ => X θ ω) = P'.map (fun ω θ => Y θ ω) := by
  haveI := hX.isProb
  haveI := hY.isProb
  have hmX : Measurable (fun ω θ => X θ ω) := measurable_pi_iff.2 hX.meas
  have hmY : Measurable (fun ω θ => Y θ ω) := measurable_pi_iff.2 hY.meas
  haveI : IsProbabilityMeasure (P.map (fun ω θ => X θ ω)) := (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).2 hX.isProb
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro t ht
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp ht
    have hr : Measurable (I.restrict : (Cr.Θ → Cr.V4) → _) := Finset.measurable_restrict I
    have hc : cylinder (α := fun _ : Cr.Θ => Cr.V4) I S = I.restrict ⁻¹' S := rfl
    rw [hc, Measure.map_apply hmX (hr hS), Measure.map_apply hmY (hr hS)]
    have h := op_miq_fin_law hX hY I
    have hX' : Measurable (fun ω => I.restrict (fun θ => X θ ω)) := hr.comp hmX
    have hY' : Measurable (fun ω => I.restrict (fun θ => Y θ ω)) := hr.comp hmY
    have h1 := congrArg (fun m => m S) h
    simp only [Measure.map_apply hX' hS, Measure.map_apply hY' hS] at h1
    exact h1
  · rw [Measure.map_apply hmX MeasurableSet.univ, Measure.map_apply hmY MeasurableSet.univ]
    simp

end GwPaper.Op
