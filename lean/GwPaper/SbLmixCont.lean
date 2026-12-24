-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbLmixReal

/-!
# SbLmixCont: the mixture likelihood ratio `y ↦ Lmix P y` is continuous (any probability prior)

Source: none needed (dominated convergence).

## Proof plan
`continuous_iff_continuousAt.2 fun y₀ => ?_`; `unfold GWCeiling.Q11.Lmix`; apply
`MeasureTheory.continuousAt_of_dominated` with the constant bound `bound m := exp ((Σ y₀² + 1)/2 + ...)`:
choose the neighbourhood `{y | Σ yᵢ² < Σ y₀ᵢ² + 1}` (open, contains `y₀`: `IsOpen.mem_nhds` with the continuous
map `y ↦ Σ yᵢ²`), on which `oracleLik m y ≤ exp((Σ yᵢ²)/2) ≤ exp((Σ y₀ᵢ² + 1)/2)` (`sbOracleLik_le`,
`Real.exp_le_exp`). Measurability: `(GwQ9.measurable_oracleLik_left y).aestronglyMeasurable` (eventually,
`Filter.Eventually.of_forall`). Integrable bound: `integrable_const` (probability measure). Continuity in `y`
for each `m`: `GwQ9.continuous_oracleLik2.comp (continuous_const.prodMk continuous_id)` (`.continuousAt`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbLmix_continuous {d : ℕ} (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] :
    Continuous (GWCeiling.Q11.Lmix P) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  unfold GWCeiling.Q11.Lmix
  have hc : Continuous fun y : Fin d → ℝ => ∑ i, y i ^ 2 := by fun_prop
  have hopen : IsOpen {y : Fin d → ℝ | ∑ i, y i ^ 2 < ∑ i, y₀ i ^ 2 + 1} :=
    isOpen_lt hc continuous_const
  have hmem : {y : Fin d → ℝ | ∑ i, y i ^ 2 < ∑ i, y₀ i ^ 2 + 1} ∈ nhds y₀ :=
    hopen.mem_nhds (by show ∑ i, y₀ i ^ 2 < ∑ i, y₀ i ^ 2 + 1; linarith)
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ => Real.exp ((∑ i, y₀ i ^ 2 + 1) / 2)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y =>
      (GwQ9.measurable_oracleLik_left y).aestronglyMeasurable
  · filter_upwards [hmem] with y hy
    refine Filter.Eventually.of_forall fun m => ?_
    rw [Real.norm_of_nonneg (sbOracleLik_pos m y).le]
    refine (sbOracleLik_le m y).trans (Real.exp_le_exp.2 ?_)
    have hy' : ∑ i, y i ^ 2 < ∑ i, y₀ i ^ 2 + 1 := hy
    linarith
  · exact integrable_const _
  · refine Filter.Eventually.of_forall fun m => ?_
    exact ((GwQ9.continuous_oracleLik2.comp
      (continuous_const.prodMk continuous_id)).continuousAt)

end GwPaper.Sg
