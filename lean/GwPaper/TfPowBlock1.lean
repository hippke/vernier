-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfPowDefs

/-!
# Tf package `TfPowBlock1` (numeric leaf: power check of orientation nodes 50..99)

Statement: the exact scaled sum `tfBlockVal[1]` (second design, identical integer emulation) is at most the
checker's block sum `tfBlockSum 50 50` (nodes `i = 50 .. 99`, `c = i/400`).

Proof plan: `decide +kernel` (block 0 measured: 41 s wall including ~20 s of imports; add
`set_option maxRecDepth 100000 in` if needed).
-/

namespace GwPaper.Ct

theorem tf_block1 : tfBlockVal.getD 1 0 ≤ tfBlockSum 50 50 := by
  decide +kernel

end GwPaper.Ct
