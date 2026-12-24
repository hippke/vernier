-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerA0: kernel check, lower bound `A0lo` of `A_0` (radMean part)

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 28 s, 4.4 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerA0 : Nat.ble cfA0lo (cfDot cfWList (cfSTab.drop 1) 0 1).1 = true := by
  decide +kernel

end GwPaper.Cr
