-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdSplit
import GwPaper.CdOutX10
import GwPaper.CdOutX16

/-!
# CdJbound: `cdJ m ≤ cdCoreB m + cdTail m` for `m ≥ 10` (package)

Plan. `cd_J_split`; for `m < 16`: `cd_out_extrap m 10` and `cd_out_X10` (`2 * 10 = 20`); for `m ≥ 16`:
`cd_out_extrap m 16` and `cd_out_X16` (`2 * 16 = 32`); `ENNReal.ofReal_mul`, `ENNReal.ofReal_add` (both terms ≥ 0:
`cdCoreB m ≥ 0` from `intervalIntegral.integral_nonneg` and `cd_P_pos`; `cdTail m ≥ 0` by `positivity` after unfolding).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_J_le (m : ℕ) (hm : 10 ≤ m) : cdJ m ≤ ENNReal.ofReal (cdCoreB m + cdTail m) := by
  have hC : 0 ≤ cdCoreB m := by
    unfold cdCoreB
    refine mul_nonneg ?_ ?_
    · unfold cdD0; positivity
    · refine intervalIntegral.integral_nonneg ?_ ?_
      · unfold cdRc; norm_num
      · intro u _
        exact mul_nonneg (sq_nonneg u) (pow_nonneg (cd_P_pos _).le m)
  have hT : 0 ≤ cdTail m := by
    unfold cdTail cdShat cdX10 cdX16
    split_ifs <;> positivity
  have hout : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) ≤ ENNReal.ofReal (cdTail m) := by
    by_cases h16 : m < 16
    · have h := cd_out_extrap m 10 hm
      have h20 : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * 10) ≤ ENNReal.ofReal cdX10 := cd_out_X10
      have hpos : 0 ≤ cdShat ^ (2 * (m - 10)) := by unfold cdShat; positivity
      unfold cdTail
      rw [if_pos h16]
      calc ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m)
          ≤ ENNReal.ofReal (cdShat ^ (2 * (m - 10))) * ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * 10) := h
        _ ≤ ENNReal.ofReal (cdShat ^ (2 * (m - 10))) * ENNReal.ofReal cdX10 := by gcongr
        _ = ENNReal.ofReal (cdShat ^ (2 * (m - 10)) * cdX10) := (ENNReal.ofReal_mul hpos).symm
    · have hm16 : 16 ≤ m := by omega
      have h := cd_out_extrap m 16 hm16
      have h32 : ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * 16) ≤ ENNReal.ofReal cdX16 := cd_out_X16
      have hpos : 0 ≤ cdShat ^ (2 * (m - 16)) := by unfold cdShat; positivity
      unfold cdTail
      rw [if_neg h16]
      calc ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m)
          ≤ ENNReal.ofReal (cdShat ^ (2 * (m - 16))) * ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * 16) := h
        _ ≤ ENNReal.ofReal (cdShat ^ (2 * (m - 16))) * ENNReal.ofReal cdX16 := by gcongr
        _ = ENNReal.ofReal (cdShat ^ (2 * (m - 16)) * cdX16) := (ENNReal.ofReal_mul hpos).symm
  calc cdJ m ≤ ENNReal.ofReal (cdCoreB m) + ∫⁻ y in cdOut, (‖cdG y‖₊ : ℝ≥0∞) ^ (2 * m) :=
        cd_J_split m
    _ ≤ ENNReal.ofReal (cdCoreB m) + ENNReal.ofReal (cdTail m) := add_le_add le_rfl hout
    _ = ENNReal.ofReal (cdCoreB m + cdTail m) := (ENNReal.ofReal_add hC hT).symm

end GwPaper.Cr
