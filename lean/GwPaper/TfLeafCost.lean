-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs

/-!
# Tf package `TfLeafCost` (numeric leaf: the cost recursion of the row)

Statement: `c0 + a_0 NB_0 + a_1 (m_max · NB_0 · q_0) ≤ C_incl` with the second design's rounded-up `NB_0 =
2506413419 · 10^12` and the guarded stage-0 tail bound `q_0 = 6.6521e-6`:
`1.2176e21 + 9.4117e22 + 8.3762e23 = 9.3291e23 ≤ 1.3453455701245933e24` (the certificate's own
cost uses the EXPECTED child count 2838 instead of the bound 4290; `C_incl` contains further planner overheads).

Proof plan: `norm_num`.
-/

namespace GwPaper.Ct

theorem tf_cost_leaf :
    (12176496872496484 * 10 ^ 5 : ℝ) + 3755060585103755 / 10 ^ 14 * (2506413419 * 10 ^ 12) +
      11709891100011711 / 10 ^ 12 * (4290 * ((2506413419 * 10 ^ 12) * (66521 / 10 ^ 10))) ≤
      13453455701245933 * 10 ^ 8 := by
  norm_num

end GwPaper.Ct
