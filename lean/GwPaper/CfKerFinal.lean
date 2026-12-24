-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerFinal: kernel check, the final integer inequality

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, 10 s, 4.0 GB peak RSS (Mathlib import alone 4.25 GB), under
the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerFinal : cfFinal cfA0lo cfE2N (cfVS0 + cfVS1 + cfVS2) (cfMUList.getD 201 0) cfEXlo cfEXhi = true := by
  decide +kernel

end GwPaper.Cr
