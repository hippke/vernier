-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgStationary
import GwPaper.CgFaceSet

/-!
# CgTonelli: expectation of the face integral

* `cg_integrand_measurable`: `(ω, v) ↦ ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v))` is jointly measurable.
* `cg_inner_measurable`: `ω ↦ ∫_{faceU J} ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v)) dv` is measurable.
* `cg_tonelli`: `E ∫_{faceU J} ofReal (cgRiceVal ..) dv = faceVol J · cgRiceInt P X J u ε`.

## Proof plan
* `cg_integrand_measurable`: pointwise `cgRiceVal (cgField X ω) J u ε (faceEmb J v) = cgJRice J u ε (jetVec (cgShift X (faceEmb J v)) ω)`
  (`cg_riceVal_field_shift`, `cg_riceVal_eq_jet`, `cg_shift_smooth`), so the map is
  `ofReal ∘ cgJRice J u ε ∘ (q ↦ jetVec (cgShift X q.2) q.1) ∘ (Prod.map id (faceEmb J))`: measurable by
  `cg_jRice_measurable`, `cg_jet_measurable_joint hX.meas hX.smooth`, `measurable_fst.prodMk ((cg_faceEmb_continuous J).measurable.comp
  measurable_snd)`.
* `cg_inner_measurable`: `Measurable.lintegral_prod_right'` (s-finite `volume.restrict (faceU J)`) applied to the previous map.
* `cg_tonelli`: `haveI := hX.isProb`. `lintegral_lintegral_swap` (Mathlib/MeasureTheory/Measure/Prod.lean; `AEMeasurable` of the
  uncurried map on `P.prod (volume.restrict (faceU J))` from `cg_integrand_measurable`) turns the LHS into
  `∫⁻ v in faceU J, ∫⁻ ω, ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v)) ∂P`; inner `= cgRiceInt P X J u ε` by
  `cg_riceInt_at hX J u ε (faceEmb J v)`; `setLIntegral_const`; `cg_faceVol_eq`; `mul_comm`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem cg_integrand_measurable (hX : IsMIQField P X) (J : Face) (u ε : ℝ) :
    Measurable (fun q : Ω × (FreeIdx J → ℝ) =>
      ENNReal.ofReal (cgRiceVal (cgField X q.1) J u ε (faceEmb J q.2))) := by
  have hjet : Measurable (fun q : Ω × (FreeIdx J → ℝ) =>
      jetVec (cgShift X (faceEmb J q.2)) q.1) :=
    (cg_jet_measurable_joint hX.meas hX.smooth).comp
      (measurable_fst.prodMk ((cg_faceEmb_continuous J).measurable.comp measurable_snd))
  have h1 : (fun q : Ω × (FreeIdx J → ℝ) =>
      ENNReal.ofReal (cgRiceVal (cgField X q.1) J u ε (faceEmb J q.2))) =
      fun q => ENNReal.ofReal (cgJRice J u ε (jetVec (cgShift X (faceEmb J q.2)) q.1)) := by
    funext q
    rw [← cg_riceVal_field_shift X q.1 J u ε (faceEmb J q.2),
      cg_riceVal_eq_jet (cg_shift_smooth hX.smooth (faceEmb J q.2) q.1)]
  rw [h1]
  exact ENNReal.measurable_ofReal.comp ((cg_jRice_measurable J u ε).comp hjet)

theorem cg_inner_measurable (hX : IsMIQField P X) (J : Face) (u ε : ℝ) :
    Measurable (fun ω => ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v))) := by
  have h := cg_integrand_measurable hX J u ε
  exact h.lintegral_prod_right' (ν := volume.restrict (faceU J))

theorem cg_tonelli (hX : IsMIQField P X) (J : Face) (u ε : ℝ) :
    ∫⁻ ω, (∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v))) ∂P =
      faceVol J * cgRiceInt P X J u ε := by
  have := hX.isProb
  have hm := cg_integrand_measurable hX J u ε
  rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict (faceU J)) (f := fun ω v =>
    ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v))) hm.aemeasurable]
  have h2 : ∀ v, ∫⁻ ω, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v)) ∂P
      = cgRiceInt P X J u ε := fun v => cg_riceInt_at hX J u ε (faceEmb J v)
  simp_rw [h2]
  rw [setLIntegral_const, cg_faceVol_eq, mul_comm]

end GwPaper.Cr
