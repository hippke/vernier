-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmSamples: the sample count `n ≈ 9.3e10`

Source: paper Sect. 2.3: "2 × 1480 complex samples per second across the band, or n ≈ 9.3 × 10¹⁰ live samples per year".
`2 · 1480 · 365 d = 93 346 560 000` exactly. Report: this counts both detectors over the full 365-day span at 100 % duty;
at the paper's duty factor 0.75 the live count is `70 009 920 000 ≈ 7.0e10`. Either "live" or the number should change
(GwQ9/Model.lean uses the 9.33e10 convention, `T'(C) = min(T_obs, C/2960)`).

Proof plan: `unfold nSamples Tyear day; norm_num`.
-/

noncomputable section

namespace GwPaper.Pm

theorem nSamples_year : nSamples Tyear = 93346560000 := by
  unfold nSamples Tyear day; norm_num

theorem nSamples_year_bounds : 9.3e10 ≤ nSamples Tyear ∧ nSamples Tyear ≤ 9.35e10 := by
  unfold nSamples Tyear day; norm_num

theorem nSamples_year_live : 0.75 * nSamples Tyear = 70009920000 := by
  unfold nSamples Tyear day; norm_num

end GwPaper.Pm
