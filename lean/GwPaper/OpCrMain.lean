-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpCrTransfer
import GwPaper.CiMain

/-!
# OpCrMain: the correlated-field ceiling under the physical prior, for tests of the 2F field

Cr's model observes the 2F field; by `op_physPopLaw_eq` its population law is the same for the physical and the isotropic
orientation prior, so Cr's headlines (`Cr.ceiling_upper`, `Cr.ceiling_reach`, frozen) hold verbatim for the physical
population. Not covered: tests that use the raw strain / the 4-vector field.

## Proof plan
* `op_physPower_eq`: `unfold physPower Cr.power; rw [op_physPopLaw_eq hX D]`.
* `op_ceiling_upper_phys`: `rw [op_physPower_eq hX]; exact Cr.ceiling_upper hX hD hψ hsize`.
* `op_ceiling_reach_phys`: `obtain ⟨h1, h2, h3⟩ := Cr.ceiling_reach hX`; `refine ⟨h1, h2, fun D h0 h => ?_⟩`;
  `rw [op_physPower_eq hX]; exact h3 D h0 h`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_physPower_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) (D : ℝ) (ψ : Cr.Obs → ℝ) : physPower P X D ψ = Cr.power P X D ψ := by
  unfold physPower Cr.power
  rw [op_physPopLaw_eq hX D]

/-- **Correlated field, physical prior, tests of the 2F field: `D90 < 143`.** -/
theorem op_ceiling_upper_phys {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) {D : ℝ} (hD : 143 ≤ D) {ψ : Cr.Obs → ℝ} (hψ : TauCeti.IsStatisticalTest ψ)
    (hsize : Cr.size P X ψ ≤ 1 / 100) : physPower P X D ψ < 9 / 10 := by
  rw [op_physPower_eq hX]
  exact Cr.ceiling_upper hX hD hψ hsize

/-- **Correlated field, physical prior: the continuum-supremum test reaches `D90 ≥ 140`.** -/
theorem op_ceiling_reach_phys {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Cr.Θ → Ω → Cr.V4}
    (hX : Cr.IsMIQField P X) :
    TauCeti.IsStatisticalTest (Cr.supTest Cr.xThr) ∧ Cr.size P X (Cr.supTest Cr.xThr) ≤ 1 / 100 ∧
      ∀ D, 0 < D → D ≤ 140 → 9 / 10 ≤ physPower P X D (Cr.supTest Cr.xThr) := by
  obtain ⟨h1, h2, h3⟩ := Cr.ceiling_reach hX
  refine ⟨h1, h2, fun D h0 h => ?_⟩
  rw [op_physPower_eq hX]
  exact h3 D h0 h

end GwPaper.Op
