-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerVS0: kernel check, chaos orders 1..100

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 49 s, 4.8 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerVS0 : Nat.ble (cfVSR (cfUTab cfWList 101) cfMUList cfML 0 100) cfVS0 = true := by
  decide +kernel

end GwPaper.Cr
