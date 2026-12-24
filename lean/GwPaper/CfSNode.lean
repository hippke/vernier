-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfSNode: the nodes `s(i/2000) = cfA i / cfB` and monotonicity of `s`

`s(c) = lamOf 143 c / 2 = Rdepth 143 · gOrient c / 2 = (1182600/20449)(1 + 6c² + c⁴)`
(`Rdepth 143 = 7568640/20449`, `gOrient c = (5/4)((1+c²)²/4 + c²) = (5/16)(1 + 6c² + c⁴)`).
Source: GwQ1/MaxTest.lean (`lamOf`, `Rdepth`, `gOrient`), CfDefs (`cfA`, `cfB`, `cfN = 2000`).

## Plan
* `cfS_node`: `unfold cfS GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient cfA cfB cfN; push_cast; field_simp; ring`.
* `cfS_monotoneOn`: `GwQ1.gOrient_monotoneOn` times the positive constant `Rdepth 143 / 2`
  (`mul_le_mul_of_nonneg_left`, `GwQ1.Rdepth_nonneg`), then `div_le_div_of_nonneg_right`.
* `cfS_nonneg`: `GwQ1.lamOf_nonneg`, `div_nonneg`.
* `cfA_mono`: `Nat.mul_le_mul_left`, `Nat.pow_le_pow_left`, `Nat.add_le_add` (`gcongr` closes it after `unfold cfA`).
* `cfB_pos`: `unfold cfB cfN; norm_num`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfS_node (i : ℕ) : cfS ((i : ℝ) / cfN) = (cfA i : ℝ) / cfB := by
  unfold cfS GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient cfA cfB cfN
  push_cast
  field_simp
  ring

theorem cfS_monotoneOn : MonotoneOn cfS (Set.Ici 0) := by
  intro a ha b hb hab
  have h := GwQ1.lamOf_monotoneOn 143 ha hb hab
  unfold cfS
  linarith

theorem cfS_nonneg (c : ℝ) : 0 ≤ cfS c := by
  have h := GwQ1.lamOf_nonneg 143 c
  unfold cfS
  linarith

theorem cfA_mono {i k : ℕ} (h : i ≤ k) : cfA i ≤ cfA k := by
  unfold cfA
  gcongr

theorem cfB_pos : 0 < cfB := by
  unfold cfB cfN
  norm_num

end GwPaper.Cr
