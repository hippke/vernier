-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgNumTau: the two numeric facts about the spin-down age `τ = tauSD`

Used by `CgBounds` (face tangents differ from the coordinate axes by at most `1/τ + 5/τ²`; the box has
`ℓ¹`-width at most `1480 + 1500/τ + 7500/τ²` in the three coordinates) and `CgFacePart` (`τ > 0`).
Numbers: `τ = 330 · 365.25 · 86400 = 1.0414e10`, `1/τ + 5/τ² = 9.60e-11 ≤ 1e-6`, `1500/τ + 7500/τ² = 1.44e-7 ≤ 1`
(mpmath, 50 digits).

## Proof plan
* `cg_tauSD_pos`: `unfold tauSD; norm_num`.
* `cg_num_tau`: `unfold tauSD`, then `constructor <;> norm_num` (pure rational arithmetic; `rw [div_add_div _ _ (by positivity)
  (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]` then `norm_num` if `norm_num` alone stalls).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_tauSD_pos : 0 < tauSD := by
  unfold tauSD
  norm_num

theorem cg_num_tau : 1 / tauSD + 5 / tauSD ^ 2 ≤ 1 / 10 ^ 6 ∧ 1500 / tauSD + 7500 / tauSD ^ 2 ≤ 1 := by
  unfold tauSD
  constructor <;> norm_num

end GwPaper.Cr
