-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerW3: kernel check of weight block 3 (cells `i ∈ [900, 1200)`)

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, ~50-70 s, peak RSS ~5.0 GB (Mathlib import alone 4.25 GB),
under the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerW3 : cfWCheck 900 300 (cfEbl.getD 3 0) (cfEbl.getD 4 0) cfT3 = true := by
  decide +kernel

end GwPaper.Cr
