-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.ChSum

/-!
# Ch: Rice densities of the 2F field and the size bound at 130.73 (frozen interface)

Source: the U7 Kac-Rice notes, Lemmas T1-T3 and Theorem T,
U11 Theorem T' (facet areas), U5 Lemma R2 (faces), audit m1/m2.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

/-- The Kac-Rice sum at the threshold `x = 130.73` is at most `0.01`. -/
theorem ch_rice_sum_le (hX : IsMIQField P X) :
    ∑ J : Face, faceVol J * riceDensity P X J xThr ≤ ENNReal.ofReal (1 / 100) := by
  exact ch_sum_le hX

end GwPaper.Cr
