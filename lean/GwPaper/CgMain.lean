-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CgPointwise
import GwPaper.CgTonelli
import GwPaper.CgSupStat
import GwPaper.CgLimsup

/-!
# Cg: Kac-Rice inequality for the supremum of the 2F field over the box (frozen interface)

Source: the U5 correlated-field notes, Lemma R1, U7 Theorem T; route of the
proof: linear-perturbation argument + area formula (no Bulinskaya lemma, no S³ lift), see the design notes.
Sub-design: `GwPaper/CgDefs.lean` (route and definitions) and the packages `Cg*.lean`; see
the design notes of part Cg. The statement of `cg_kac_rice` is FROZEN.

## Proof plan (this file is the assembly package)
Let `S = {ω | ofReal u ≤ supStat (obs0 X ω)}` (measurable: `cg_event_measurable hX.meas u`), `k_J = #free coords`,
`I_J(ω, ε) = ∫_{faceU J} ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v)) dv`.
1. For every `ε > 0`: `P S ≤ Σ_J faceVol J * cgRiceSeq P X J u ε`.
   * `P S = ∫⁻ ω, S.indicator 1 ω ∂P` (`lintegral_indicator_one`).
   * Pointwise `S.indicator 1 ω ≤ Σ_J ofReal((2ε)^{-k_J}) * I_J(ω, ε)`: for `ω ∈ S`, `cg_event_sup hX.smooth hu` gives
     `∃ θ ∈ K, u ≤ cgField X ω θ`, then `cg_pointwise (cg_field_contDiff (hX.smooth ω)) hε`; for `ω ∉ S` the LHS is 0.
   * `lintegral_mono`, `lintegral_finset_sum` (measurability: `(cg_inner_measurable hX J u ε).const_mul _`),
     `lintegral_const_mul`, `cg_tonelli hX J u ε`; regroup `ofReal(..) * (faceVol J * cgRiceInt) = faceVol J * cgRiceSeq`
     (`unfold cgRiceSeq; ring`/`mul_left_comm`).
2. `cg_le_sum_limsup faceVol (fun J => (cg_faceVol_lt_top J).ne) (fun J ε => cgRiceSeq P X J u ε) step1`, and
   `cg_riceDensity_eq` to rewrite each `limsup` as `riceDensity P X J u`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

/-- `P(sup_K 2F ≥ u) ≤ Σ_J vol(J) ρ_J(u)` over the 27 faces of the box. -/
theorem cg_kac_rice (hX : IsMIQField P X) {u : ℝ} (hu : 0 < u) :
    P {ω | ENNReal.ofReal u ≤ supStat (obs0 X ω)} ≤ ∑ J : Face, faceVol J * riceDensity P X J u := by
  have hprob := hX.isProb
  set S : Set Ω := {ω | ENNReal.ofReal u ≤ supStat (obs0 X ω)} with hS
  have hSm : MeasurableSet S := cg_event_measurable hX.meas u
  have step1 : ∀ ε : ℝ, 0 < ε → P S ≤ ∑ J : Face, faceVol J * cgRiceSeq P X J u ε := by
    intro ε hε
    have hpt : ∀ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ ∑ J : Face,
        ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
          ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v)) := by
      intro ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω]
        exact cg_pointwise (cg_field_contDiff (hX.smooth ω)) hε (cg_event_sup hX.smooth hu hω)
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    calc P S = ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := (lintegral_indicator_one hSm).symm
      _ ≤ ∫⁻ ω, ∑ J : Face, ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
          (∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v))) ∂P :=
        lintegral_mono hpt
      _ = ∑ J : Face, ∫⁻ ω, ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
          (∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal (cgField X ω) J u ε (faceEmb J v))) ∂P := by
        rw [lintegral_finsetSum _ (fun J _ => (cg_inner_measurable hX J u ε).const_mul _)]
      _ = ∑ J : Face, faceVol J * cgRiceSeq P X J u ε := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [lintegral_const_mul _ (cg_inner_measurable hX J u ε), cg_tonelli hX J u ε]
        unfold cgRiceSeq
        ring
  have h2 := cg_le_sum_limsup faceVol (fun J => (cg_faceVol_lt_top J).ne)
    (fun J ε => cgRiceSeq P X J u ε) step1
  simpa only [cg_riceDensity_eq] using h2

end GwPaper.Cr
