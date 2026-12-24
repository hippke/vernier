-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerW0: kernel check of weight block 0 (cells `i ∈ [0, 300)`)

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, ~50-70 s, peak RSS ~5.0 GB (Mathlib import alone 4.25 GB),
under the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerW0 : cfWCheck 0 300 (cfEbl.getD 0 0) (cfEbl.getD 1 0) cfT0 = true := by
  decide +kernel

end GwPaper.Cr
