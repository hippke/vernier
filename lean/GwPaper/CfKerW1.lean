-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfKerW1: kernel check of weight block 1 (cells `i ∈ [300, 600)`)

## Plan
`decide +kernel`. Verified at design time (2026-12-23): passes, ~50-70 s, peak RSS ~5.0 GB (Mathlib import alone 4.25 GB),
under the 6 GB cap. Do not change the statement or the data in `CfData.lean`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfKerW1 : cfWCheck 300 300 (cfEbl.getD 1 0) (cfEbl.getD 2 0) cfT1 = true := by
  decide +kernel

end GwPaper.Cr
