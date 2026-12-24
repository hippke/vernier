-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerE2: kernel check, upper bound `cfE2N` of the second-moment sum

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 14 s, 4.6 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerE2 : Nat.ble (cfE2 cfWList cfWList 0 1) cfE2N = true := by
  decide +kernel

end GwPaper.Cr
