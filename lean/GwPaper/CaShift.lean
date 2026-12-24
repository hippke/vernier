-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs

/-!
# Ca: stationarity — a translate of an M_IQ field is an M_IQ field

**Plan.** Fields: `isProb`, `meas` (`hX.meas (θ + θ₁)`), `gaussian` (`hX.gaussian.comp_right (· + θ₁)`,
Mathlib `IsGaussianProcess.comp_right`), `mean_zero`, `cov` (`(θ' + θ₁) - (θ + θ₁) = θ' - θ`, `add_sub_add_right_eq_sub`),
`smooth` (`(hX.smooth ω).comp (contDiff_id.add contDiff_const)`). About 25 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_shift_aux (hX : IsMIQField P X) (θ₁ : Θ) : IsMIQField P (fun θ => X (θ + θ₁)) := by
  refine
    { isProb := hX.isProb
      meas := fun θ => hX.meas (θ + θ₁)
      gaussian := hX.gaussian.comp_right (fun θ : Θ => θ + θ₁)
      mean_zero := fun θ i => hX.mean_zero (θ + θ₁) i
      cov := fun θ θ' i j => by
        rw [hX.cov (θ + θ₁) (θ' + θ₁) i j, add_sub_add_right_eq_sub]
      smooth := fun ω => (hX.smooth ω).comp (contDiff_id.add contDiff_const) }

end GwPaper.Cr
