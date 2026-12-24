-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaCMpath

/-!
# Ca: conditional law of the observation given the source

**Plan.** `obs1 X θ₀ A ω = Φ (fun θ => X θ ω + sigMean θ₀ A θ)` and `obs0 X ω = Φ (fun θ => X θ ω)` with
`Φ x = Kbox.indicator (fun θ => twoF (x θ))` measurable (`ca_obsMap_meas`); apply `ca_cm_path` to `S' = Φ ⁻¹' S`.
About 30 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_obs1_law (hX : IsMIQField P X) (θ₀ : Θ) (A : V4) (S : Set Obs) (hS : MeasurableSet S) :
    P {ω | obs1 X θ₀ A ω ∈ S} =
      ∫⁻ ω in {ω | obs0 X ω ∈ S}, ENNReal.ofReal (Real.exp (∑ i, A i * X θ₀ ω i - twoF A / 2)) ∂P := by
  have hΦ : Measurable (fun x : Θ → V4 => (Kbox.indicator fun θ => twoF (x θ) : Obs)) :=
    ca_obsMap_meas
  have hS' : MeasurableSet ((fun x : Θ → V4 => (Kbox.indicator fun θ => twoF (x θ) : Obs)) ⁻¹' S) :=
    hΦ hS
  exact ca_cm_path hX θ₀ A _ hS'

end GwPaper.Cr
