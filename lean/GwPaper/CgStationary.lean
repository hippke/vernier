-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgJetRep
import GwPaper.CgShiftDeriv
import GwPaper.CgGaussLaw
import GwPaper.CgJetMeasJoint
import GwPaper.CgJetMeas

/-!
# CgStationary: the expected Rice integrand does not depend on the point

`∫ ofReal (cgRiceVal (cgField X ω) J u ε θ) dP = cgRiceInt P X J u ε` (the value at the reference point 0) for every `θ`.

## Proof plan
Integrand rewriting, for every `ω`:
`cgRiceVal (cgField X ω) J u ε θ = cgRiceVal (cgField (cgShift X θ) ω) J u ε 0` (`(cg_riceVal_field_shift ..).symm`)
`= cgJRice J u ε (jetVec (cgShift X θ) ω)` (`cg_riceVal_eq_jet` with `cg_shift_smooth hX.smooth θ ω`).
Likewise `cgRiceVal (cgField X ω) J u ε 0 = cgJRice J u ε (jetVec X ω)` (`cg_riceVal_eq_jet (hX.smooth ω)`).
With `F := fun j => ENNReal.ofReal (cgJRice J u ε j)` measurable (`cg_jRice_measurable`, `ENNReal.measurable_ofReal.comp`):
`∫⁻ F (jetVec (cgShift X θ) ω) dP = ∫⁻ F d(P.map (jetVec (cgShift X θ)))` (`lintegral_map`, measurability from
`cg_jet_measurable hX.meas hX.smooth θ`) `= ∫⁻ F d(P.map (jetVec X))` (`cg_jet_law_shift hX θ`) `= ∫⁻ F (jetVec X ω) dP`
(`lintegral_map` back) `= cgRiceInt P X J u ε` (`unfold cgRiceInt`, `lintegral_congr`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem cg_riceInt_at (hX : IsMIQField P X) (J : Face) (u ε : ℝ) (θ : Θ) :
    ∫⁻ ω, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε θ) ∂P = cgRiceInt P X J u ε := by
  have hF : Measurable fun j => ENNReal.ofReal (cgJRice J u ε j) :=
    ENNReal.measurable_ofReal.comp (cg_jRice_measurable J u ε)
  have h1 : ∀ ω, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε θ) =
      ENNReal.ofReal (cgJRice J u ε (jetVec (cgShift X θ) ω)) := by
    intro ω
    rw [← cg_riceVal_field_shift X ω J u ε θ, cg_riceVal_eq_jet (cg_shift_smooth hX.smooth θ ω)]
  have h0 : ∀ ω, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε 0) =
      ENNReal.ofReal (cgJRice J u ε (jetVec X ω)) := by
    intro ω
    rw [cg_riceVal_eq_jet (hX.smooth ω)]
  obtain ⟨hm1, hm0⟩ := cg_jet_measurable hX.meas hX.smooth θ
  unfold cgRiceInt
  simp_rw [h1, h0]
  rw [← lintegral_map hF hm1, ← lintegral_map hF hm0, cg_jet_law_shift hX θ]

end GwPaper.Cr
