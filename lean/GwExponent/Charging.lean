-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Lemmas

/-!
# Null reach weights are paid for by actual work

Outside the alarm event every activated gate is evaluated
(`Search.exhaustive`), so pointwise `∑ᵢ 1[x ∈ Eᵢ \ A] ≤ cost x` (the run is `Nodup`, so distinct
gates occupy distinct positions: use `List.toFinset` and `List.toFinset_card_of_nodup`).
Integrate (`lintegral_finset_sum`, `PosEvent.measurableSet_set`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of gates whose reach set contains `x` (outside the alarm event) is at most the
number of evaluated gates: each such gate is evaluated, and the run has no repetitions. -/
private lemma indicator_sum_le_cost (S : Search d ι) (x : Sp d) :
    ∑ i, ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0).indicator (1 : Sp d → ℝ≥0∞) x ≤
      (S.cost x : ℝ≥0∞) := by
  have hterm : ∀ i, ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0).indicator
      (1 : Sp d → ℝ≥0∞) x ≤ if i ∈ S.run x then 1 else 0 := by
    intro i
    by_cases hi : x ∈ (S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0
    · have hev : i ∈ S.run x := S.exhaustive x hi.2 i hi.1
      rw [Set.indicator_of_mem hi]
      simp [hev]
    · rw [Set.indicator_of_notMem hi]
      exact bot_le
  calc ∑ i, ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0).indicator (1 : Sp d → ℝ≥0∞) x
      ≤ ∑ i, (if i ∈ S.run x then (1 : ℝ≥0∞) else 0) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ (S.run x).toFinset, (1 : ℝ≥0∞) := by
        have hf : (Finset.univ.filter fun i => i ∈ S.run x) = (S.run x).toFinset := by
          ext j
          simp
        rw [← Finset.sum_filter, hf]
    _ = (S.cost x : ℝ≥0∞) := by
        simp [Search.cost, List.toFinset_card_of_nodup (S.run_nodup x)]

/-- Null reach weights are paid for by actual work: the total null mass of the reach sets
`Eᵢ \ A` is at most the expected cost. -/
theorem sum_reach_le_cost (S : Search d ι) (μ : Measure (Sp d)) :
    ∑ i, μ ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂μ := by
  have hm : ∀ i, MeasurableSet ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) := fun i =>
    (S.act i).measurableSet_set S.bank 0 |>.diff (S.alarmEv.measurableSet_set S.bank 0)
  calc ∑ i, μ ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0)
      = ∑ i, ∫⁻ x, ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0).indicator
          (1 : Sp d → ℝ≥0∞) x ∂μ :=
        Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hm i)).symm
    _ = ∫⁻ x, ∑ i, ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0).indicator
          (1 : Sp d → ℝ≥0∞) x ∂μ :=
        (lintegral_finsetSum _ fun i _ => measurable_const.indicator (hm i)).symm
    _ ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂μ := lintegral_mono fun x => indicator_sum_le_cost S x

end GwExponent
