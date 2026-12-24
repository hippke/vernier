-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerMu: kernel check, the `muHat` table checks

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 10 s, 4.4 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerMu : cfMuAll cfMUList cfML cfCU cfCL = true := by
  decide +kernel

end GwPaper.Cr
