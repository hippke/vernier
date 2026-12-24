-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbLmixReal: the real-valued `GWCeiling.Q11.Lmix` versus the `ℝ≥0∞`-valued `GwQ9.Lmix`

Source: GwQ9/Radial.lean (`Lmix_le`: `oracleLik m y ≤ exp(|y|²/2)`).

## Proof plan
* `sbOracleLik_le`: as in `GwQ9.Lmix_le`: `GwQ9.oracleLik_eq`, `Real.exp_le_exp`, and
  `2 ⟨m,y⟩ ≤ |m|² + |y|²` termwise (`nlinarith [sq_nonneg (m i - y i)]`, `Finset.sum_le_sum`).
* `sbOracleLik_pos`: `Real.exp_pos`.
* `sbOracleLik_integrable`: `Integrable.of_bound`-style: `MeasureTheory.Integrable.mono'
  (integrable_const (exp (Σ y²/2)))` with `(GwQ7.measurable_oracleLik_left ..)` — use
  `GwQ9.measurable_oracleLik_left y`.aestronglyMeasurable, bound `‖oracleLik m y‖ = oracleLik m y ≤ ..`
  (`Real.norm_of_nonneg`).
* `sbLmix_nonneg`: `integral_nonneg fun m => (Real.exp_pos _).le` after `unfold GWCeiling.Q11.Lmix GwQ7.oracleLik`.
* `sbLmix_ofReal`: `unfold GwQ9.Lmix GWCeiling.Q11.Lmix`; `(ofReal_integral_eq_lintegral_ofReal
  (sbOracleLik_integrable P y) (ae_of_all _ fun m => (sbOracleLik_pos m y).le)).symm`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

variable {d : ℕ}

theorem sbOracleLik_le (m y : Fin d → ℝ) : GwQ7.oracleLik m y ≤ Real.exp ((∑ i, y i ^ 2) / 2) := by
  unfold GwQ7.oracleLik
  refine Real.exp_le_exp.2 ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (m i - y i)]

theorem sbOracleLik_pos (m y : Fin d → ℝ) : 0 < GwQ7.oracleLik m y := by
  unfold GwQ7.oracleLik
  exact Real.exp_pos _

theorem sbOracleLik_integrable (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (y : Fin d → ℝ) :
    Integrable (fun m => GwQ7.oracleLik m y) P := by
  refine Integrable.mono' (integrable_const (Real.exp ((∑ i, y i ^ 2) / 2))) ?_ ?_
  · exact (GwQ9.measurable_oracleLik_left y).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun m => ?_
    rw [Real.norm_of_nonneg (sbOracleLik_pos m y).le]
    exact sbOracleLik_le m y

theorem sbLmix_nonneg (P : Measure (Fin d → ℝ)) (y : Fin d → ℝ) : 0 ≤ GWCeiling.Q11.Lmix P y := by
  unfold GWCeiling.Q11.Lmix
  exact integral_nonneg fun m => (sbOracleLik_pos m y).le

theorem sbLmix_ofReal (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (y : Fin d → ℝ) :
    GwQ9.Lmix P y = ENNReal.ofReal (GWCeiling.Q11.Lmix P y) := by
  unfold GwQ9.Lmix GWCeiling.Q11.Lmix
  exact (ofReal_integral_eq_lintegral_ofReal (sbOracleLik_integrable P y)
    (Filter.Eventually.of_forall fun m => (sbOracleLik_pos m y).le)).symm

end GwPaper.Sg
