-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerW2: kernel check of weight block 2 (cells `i ∈ [600, 900)`)

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, ~50-70 s, peak RSS ~5.0 GB (Mathlib import alone 4.25 GB),
under the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerW2 : cfWCheck 600 300 (cfEbl.getD 2 0) (cfEbl.getD 3 0) cfT2 = true := by
  decide +kernel

end GwPaper.Cr
