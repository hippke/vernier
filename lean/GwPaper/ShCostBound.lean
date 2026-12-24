-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShCount
import GwPaper.ShInstDesign

/-!
# ShCostBound: expected samples of the instant-lazy design versus expected operations


Statements (`samplesGW dd τ = E₀[τ (dd.tr x)] / 2`, paper samples):
* `samples_inst_le`: `samplesGW (instDesign p hp) (ordStop p instOrd) ≤ (4/3) · E₀[cost]`.
* `samples_inst_le_whole`: for programs using whole instants, `≤ (1/3) · E₀[cost]`.

## Proof plan (pattern: `hcost'` in `GWCeiling.Q13.ops_power_lt`)
`unfold samplesGW`; rewrite the integrand pointwise with `instStop_tr` (`simp only [instStop_tr]`
or `integral_congr_ae (ae_of_all _ fun x => by rw [instStop_tr])`). Pointwise real bound:
from `inst_cost_le` (cast with `exact_mod_cast`, `push_cast`):
`(4 · #inst : ℝ) ≤ (8/3) · cost`. Then
`integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hcostI.const_mul (8/3)) (ae_of_all _ h)`,
`integral_const_mul`, divide by 2 (`div_le_iff₀`, `linarith`). Whole case identical with
`inst_cost_le_whole` and constant `2/3`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem samples_inst_le (p : Prog Coord) (hp : MeasProg p) (hWF : WF 2 p)
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ))) :
    samplesGW (instDesign p hp) (ordStop p instOrd) ≤
      4 / 3 * ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) := by
  unfold samplesGW
  have hpt : ∀ x, ((ordStop p instOrd ((instDesign p hp).tr x) : ℕ) : ℝ) ≤
      (8 / 3 : ℝ) * (cost p x : ℝ) := by
    intro x
    rw [instStop_tr]
    have h := inst_cost_le p hWF x
    have h' : (3 : ℝ) * (4 * ((instsOf (used p x)).length : ℝ)) ≤ 8 * (cost p x : ℝ) := by
      exact_mod_cast h
    push_cast
    linarith
  have hint : ∫ x, ((ordStop p instOrd ((instDesign p hp).tr x) : ℕ) : ℝ)
      ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤
      ∫ x, (8 / 3 : ℝ) * (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => Nat.cast_nonneg _)
      (hcostI.const_mul (8 / 3)) (ae_of_all _ hpt)
  rw [integral_const_mul] at hint
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem samples_inst_le_whole (p : Prog Coord) (hp : MeasProg p) (hWF : WF 2 p)
    (hw : ∀ x q, q ∈ used p x → ∀ a : Fin 4, (q.1, a) ∈ used p x)
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : Coord → ℝ))) :
    samplesGW (instDesign p hp) (ordStop p instOrd) ≤
      1 / 3 * ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) := by
  unfold samplesGW
  have hpt : ∀ x, ((ordStop p instOrd ((instDesign p hp).tr x) : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (cost p x : ℝ) := by
    intro x
    rw [instStop_tr]
    have h := inst_cost_le_whole p hWF hw x
    have h' : (3 : ℝ) * (4 * ((instsOf (used p x)).length : ℝ)) ≤ 2 * (cost p x : ℝ) := by
      exact_mod_cast h
    push_cast
    linarith
  have hint : ∫ x, ((ordStop p instOrd ((instDesign p hp).tr x) : ℕ) : ℝ)
      ∂GwQ7.dataLaw (0 : Coord → ℝ) ≤
      ∫ x, (2 / 3 : ℝ) * (cost p x : ℝ) ∂GwQ7.dataLaw (0 : Coord → ℝ) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => Nat.cast_nonneg _)
      (hcostI.const_mul (2 / 3)) (ae_of_all _ hpt)
  rw [integral_const_mul] at hint
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

end GwPaper.Sg
