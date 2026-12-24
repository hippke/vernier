-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaNearest`: nearest-bin lookup

* `ta_nearest_bin_core` (= `TaMain.ta_nearest_bin`): in a spectrum of bin width `1/(PT)` the rounded bin leaves a
  frequency residual `≤ 1/(2PT)`. This is the lookup of the executor (`coh_segcomb.c` `rec` kernel,
  `b = floor(ν/df - u_s + 0.5)`, and `incoh_direct.c`), with `df = 1/(P T_seg)` (`spectra.c` l. 563,
  `geom->df_out = 1.0 / (spec->P * spec->T_seg)`), `P` the SPECTRA's oversampling.

## Proof plan
`x := ν * (P*T)`, `PT > 0`. `ν - round x / (PT) = (x - round x)/(PT)` (`field_simp`); `abs_div`,
`abs_of_pos`; `abs_sub_round x : |x - round x| ≤ 1/2`; `div_le_div_of_nonneg_right`; `1/(2PT) = (1/2)/(PT)`
(`field_simp`/`ring`).
-/

namespace GwPaper.Ct

theorem ta_nearest_bin_core (P T ν : ℝ) (hP : 0 < P) (hT : 0 < T) :
    |ν - (round (ν * (P * T)) : ℝ) / (P * T)| ≤ 1 / (2 * P * T) := by
  have hPT : 0 < P * T := mul_pos hP hT
  have hPTne : P * T ≠ 0 := hPT.ne'
  have hPne : P ≠ 0 := hP.ne'
  have hTne : T ≠ 0 := hT.ne'
  have key : ν - (round (ν * (P * T)) : ℝ) / (P * T)
      = (ν * (P * T) - (round (ν * (P * T)) : ℝ)) / (P * T) := by
    field_simp
  rw [key, abs_div, abs_of_pos hPT]
  have h := abs_sub_round (ν * (P * T))
  have h2 : |ν * (P * T) - (round (ν * (P * T)) : ℝ)| / (P * T) ≤ (1 / 2) / (P * T) := by
    gcongr
  have h3 : (1 / 2 : ℝ) / (P * T) = 1 / (2 * P * T) := by
    field_simp
  linarith [h2, h3]

end GwPaper.Ct
