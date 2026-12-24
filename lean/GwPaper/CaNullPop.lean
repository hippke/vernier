-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaObsMeas

/-!
# Ca: the null and population laws are probability measures

**Plan.** `Measure.isProbabilityMeasure_map` with `ca_obs0_meas` (`hX.isProb`), resp. with `ca_obs1_meas` and the
product of probability measures `unifC.prod (unifK.prod (eta4.prod P))` (`ca_unifC_prob`, `ca_unifK_prob`,
`ca_eta4_prob`, `Measure.prod.instIsProbabilityMeasure`; register the instances with `haveI`). About 30 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_nullLaw_prob (hX : IsMIQField P X) : IsProbabilityMeasure (nullLaw P X) := by
  have := hX.isProb
  unfold nullLaw
  infer_instance

theorem ca_popLaw_prob (hX : IsMIQField P X) (D : ℝ) : IsProbabilityMeasure (popLaw P X D) := by
  have := hX.isProb
  have := ca_unifC_prob
  have := ca_unifK_prob
  have := ca_eta4_prob
  unfold popLaw
  infer_instance

end GwPaper.Cr
