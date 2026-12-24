-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta: own definitions (sub-part Ta of group Ct)

* `taTau n i`: the `i`-th point of the uniform midpoint grid of `n` samples on the unit segment `[-1/2, 1/2]`,
  `(i + 1/2)/n - 1/2 = (2i + 1 - n)/(2n)`. The midpoint grid of a segment of length `T` is `T * taTau n i`
  (`TaMain.ta_moments_midgrid` writes it out inline).
* `taS4 x`: the four-term sum `Σ_{k=-1}^{2} 1/(x - k)²` of the 4-tap capture (`ta_d4_capture`): for `0 < x < 1`,
  `Σ_{m<4} sincN (x - (m-1))² = sin²(π x)/π² · taS4 x`.
Fully defined; no hypotheses.
-/

namespace GwPaper.Ct

/-- Uniform midpoint grid on `[-1/2, 1/2]` with `n` points. -/
noncomputable def taTau (n i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) / n - 1 / 2

/-- `Σ_{k ∈ {-1,0,1,2}} 1/(x - k)²`. -/
noncomputable def taS4 (x : ℝ) : ℝ := 1 / (x + 1) ^ 2 + 1 / x ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2

end GwPaper.Ct
