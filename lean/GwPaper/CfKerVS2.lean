-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerVS2: kernel check, chaos orders 151..200

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 130 s, 5.1 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerVS2 : Nat.ble (cfVSR (cfUTab cfWList 201) cfMUList cfML 150 50) cfVS2 = true := by
  decide +kernel

end GwPaper.Cr
