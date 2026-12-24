-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdOvJ
import GwPaper.CdJbound
import GwPaper.CdCoreRiemann
import GwPaper.CdCoreNumA
import GwPaper.CdCoreNumB
import GwPaper.CdCoreNumC

/-!
# CdAssemble: `ovMom m ≤ IhatW m / volgK` for `10 ≤ m ≤ 201` (package)

Plan. `cd_J_le` gives `cdJ m ≤ ofReal (cdCoreB m + cdTail m) < ∞`, so `cd_ovMom_le_J` applies and
`(cdJ m).toReal ≤ cdCoreB m + cdTail m ≤ cdCoreRS m + cdTail m ≤ cdD0 · IhatW m` (`ENNReal.toReal_le_of_le_ofReal`,
`cd_coreB_le_RS`, `cd_core_num_A/B/C` by cases on the block). Divide by `cdD0 · volgK > 0`
(`cdD0 > 0`: `Real.sqrt_pos`; `volgK > 0`: `sqrtDetG > 0` (`pi_pos`, `Tspan > 0`, `Real.sqrt_pos`) and
`fHi^3 > fLo^3`, `tauSD > 0` by `norm_num`); `div_le_div_of_nonneg_right`, `mul_div_mul_left`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_ovMom_le_big (m : ℕ) (hm : m ∈ Finset.Icc 10 201) : ovMom m ≤ IhatW m / volgK := by
  rw [Finset.mem_Icc] at hm
  obtain ⟨h1, h2⟩ := hm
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
  have hfin : cdJ m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cd_J_le m h1)
  have hto : (cdJ m).toReal ≤ cdCoreB m + cdTail m :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg hC hT) (cd_J_le m h1)
  have hcore : cdCoreB m + cdTail m ≤ cdD0 * IhatW m := by
    have hRS : cdCoreB m ≤ cdCoreRS m := cd_coreB_le_RS m
    have hblk : cdCoreRS m + cdTail m ≤ cdD0 * IhatW m := by
      by_cases hA : m ≤ 20
      · exact cd_core_num_A m (Finset.mem_Icc.mpr ⟨h1, hA⟩)
      · by_cases hB : m ≤ 80
        · exact cd_core_num_B m (Finset.mem_Icc.mpr ⟨by omega, hB⟩)
        · exact cd_core_num_C m (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
    linarith
  have hD0 : 0 < cdD0 := by unfold cdD0; positivity
  have hvol : 0 < volgK := by
    unfold volgK sqrtDetG tauSD Tspan fHi fLo
    have hsq : 0 < Real.sqrt 13608000 := Real.sqrt_pos.mpr (by norm_num)
    have hpi : 0 < π := Real.pi_pos
    have h3 : 0 < π ^ 3 * (365 * 86400 : ℝ) ^ 6 / Real.sqrt 13608000 := by positivity
    refine mul_pos h3 ?_
    norm_num
  have hJ := cd_ovMom_le_J m hfin
  have hden : 0 < cdD0 * volgK := mul_pos hD0 hvol
  calc ovMom m ≤ (cdJ m).toReal / (cdD0 * volgK) := hJ
    _ ≤ (cdCoreB m + cdTail m) / (cdD0 * volgK) := div_le_div_of_nonneg_right hto hden.le
    _ ≤ (cdD0 * IhatW m) / (cdD0 * volgK) := div_le_div_of_nonneg_right hcore hden.le
    _ = IhatW m / volgK := mul_div_mul_left _ _ hD0.ne'

end GwPaper.Cr
