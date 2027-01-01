-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfPoisUni

/-!
# CfCell: one cell of the lower Riemann sum

For `0 ≤ a ≤ b`: `(b - a) · min (cfF j a) (cfF j b) ≤ ∫_a^b cfF j`. Source: the U9 population-mixture notes, Sect. 1.2.

## Plan
* `cfF_continuous`: `cfF j c = exp(-s c) * s c ^ j / j!` with `s` a polynomial in `c` (`unfold cfF cfS GwQ1.poisW
  GwQ1.lamOf GwQ1.gOrient`; `fun_prop` / `continuity`).
* `cfF_nonneg`: `GwQ1.poisW_nonneg` with `0 ≤ cfS c` (`GwQ1.lamOf_nonneg`).
* `cf_cell_lower`: `intervalIntegral.integral_const` gives `∫_a^b m = (b - a) • m`; then
  `intervalIntegral.integral_mono_on hab` (integrability from `cfF_continuous.intervalIntegrable`, constants
  `intervalIntegrable_const`) with pointwise bound `cfF_min_le j ha hc.1 hc.2` for `c ∈ Icc a b`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfF_continuous (j : ℕ) : Continuous (cfF j) := by
  unfold cfF GwQ1.poisW cfS GwQ1.lamOf GwQ1.gOrient
  fun_prop

theorem cfF_nonneg (j : ℕ) (c : ℝ) : 0 ≤ cfF j c := by
  unfold cfF
  refine GwQ1.poisW_nonneg ?_ j
  unfold cfS
  have := GwQ1.lamOf_nonneg (D := 143) (c := c)
  linarith

theorem cf_cell_lower (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * min (cfF j a) (cfF j b) ≤ ∫ c in a..b, cfF j c := by
  have h1 : ∫ c in a..b, min (cfF j a) (cfF j b) = (b - a) * min (cfF j a) (cfF j b) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← h1]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((cfF_continuous j).intervalIntegrable a b) ?_
  intro c hc
  exact cfF_min_le j ha hc.1 hc.2

end GwPaper.Cr
