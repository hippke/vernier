-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbRamp: the clamp `sbClamp z = max 0 (min 1 z)`


## Proof plan
All by `unfold sbClamp` and `max`/`min` lemmas: `continuous_const.max (continuous_const.min continuous_id)`;
`le_max_left`, `max_le (zero_le_one) (min_le_left _ _)`; `max_eq_left (min_le_of_right_le hz)`;
`min_eq_left hz`, `max_eq_right zero_le_one`. `sbClamp_eq_self`: `min_eq_right h1`, `max_eq_right h0`.
-/

set_option linter.unusedVariables false

noncomputable section

namespace GwPaper.Sg

theorem sbClamp_continuous : Continuous sbClamp := by
  unfold sbClamp
  exact continuous_const.max (continuous_const.min continuous_id)

theorem sbClamp_nonneg (z : ℝ) : 0 ≤ sbClamp z := by
  unfold sbClamp
  exact le_max_left _ _

theorem sbClamp_le_one (z : ℝ) : sbClamp z ≤ 1 := by
  unfold sbClamp
  exact max_le zero_le_one (min_le_left _ _)

theorem sbClamp_of_nonpos {z : ℝ} (hz : z ≤ 0) : sbClamp z = 0 := by
  unfold sbClamp
  rw [max_eq_left (min_le_of_right_le hz)]

theorem sbClamp_of_one_le {z : ℝ} (hz : 1 ≤ z) : sbClamp z = 1 := by
  unfold sbClamp
  rw [min_eq_left hz, max_eq_right zero_le_one]

theorem sbClamp_eq_self {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : sbClamp z = z := by
  unfold sbClamp
  rw [min_eq_right h1, max_eq_right h0]

end GwPaper.Sg
