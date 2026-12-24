-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.CiSupTest
import GwPaper.CiJointMeas

/-!
# CiSize: the size of the supremum test is the null probability of the supremum event (package of part Ci)

`ci_size_eq`: `size P X (supTest x) = (P {ω | ofReal x ≤ supStat (obs0 X ω)}).toReal`.
Used by `ceiling_size` (CiMain) together with `cg_kac_rice` and `ch_rice_sum_le`.

## Proof plan
1. `hobs : Measurable (obs0 X) := ci_obs0_measurable hX` (the map of a non-measurable function would be a Dirac mass
   in current Mathlib, so `ca_nullLaw_isProb` cannot replace this).
2. `S = {y | ofReal x ≤ supStat y}` is measurable (`measurableSet_le measurable_const ci_supStat_measurable`);
   `supTest x = S.indicator 1` (`rfl`).
3. `size P X (supTest x) = ∫ y, S.indicator 1 y ∂(nullLaw P X) = (nullLaw P X).real S`
   (`integral_indicator_one hS`; `Measure.real` unfolds to `toReal`), and
   `nullLaw P X S = P (obs0 X ⁻¹' S)` (`Measure.map_apply hobs hS`); the preimage is the set of the
   statement (`rfl` / `Set.ext fun _ => Iff.rfl`).

-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ci_size_eq (hX : IsMIQField P X) (x : ℝ) :
    size P X (supTest x) = (P {ω | ENNReal.ofReal x ≤ supStat (obs0 X ω)}).toReal := by
  have hobs : Measurable (obs0 X) := ci_obs0_measurable hX
  have hS : MeasurableSet {y : Obs | ENNReal.ofReal x ≤ supStat y} :=
    measurableSet_le measurable_const ci_supStat_measurable
  have hsize : size P X (supTest x)
      = (nullLaw P X).real {y : Obs | ENNReal.ofReal x ≤ supStat y} := by
    unfold size supTest
    exact integral_indicator_one hS
  rw [hsize, nullLaw, Measure.real, Measure.map_apply hobs hS]
  rfl

end GwPaper.Cr
