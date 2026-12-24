-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerVS1: kernel check, chaos orders 101..150

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 117 s, 4.9 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerVS1 : Nat.ble (cfVSR (cfUTab cfWList 151) cfMUList cfML 100 50) cfVS1 = true := by
  decide +kernel

end GwPaper.Cr
