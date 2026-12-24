-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfPowDefs

/-!
# Tf package `TfPowBlock6` (numeric leaf: power check of orientation nodes 300..349)

Statement: the exact scaled sum `tfBlockVal[6]` (second design, identical integer emulation) is at most the
checker's block sum `tfBlockSum 300 50` (nodes `i = 300 .. 349`, `c = i/400`).

Proof plan: `decide +kernel` (block 0 measured: 41 s wall including ~20 s of imports; add
`set_option maxRecDepth 100000 in` if needed).
-/

namespace GwPaper.Ct

theorem tf_block6 : tfBlockVal.getD 6 0 ≤ tfBlockSum 300 50 := by
  decide +kernel

end GwPaper.Ct
