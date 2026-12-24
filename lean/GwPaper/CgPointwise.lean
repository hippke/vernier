-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgCover
import GwPaper.CgSlice
import GwPaper.CgArea
import GwPaper.CgRiceA

/-!
# CgPointwise: deterministic Kac-Rice inequality for one C² path

If `G` is C², `ε > 0` and `max_K G ≥ u`, then
`1 ≤ Σ_J (2ε)^{-k_J} ∫_{faceU J} cgRiceVal G J u ε (faceEmb J v) dv`.

## Proof plan
Let `S_J = Φ_J '' cgA G J u ε`.
1. `cgCube ε ⊆ ⋃ J, cgCube ε ∩ (cgW J)⁻¹ S_J` (`cg_cover`).
2. `ofReal((2ε)³) = vol(cgCube ε) ≤ Σ_J vol(cgCube ε ∩ (cgW J)⁻¹ S_J)` (`cg_volume_cube`, `measure_mono`,
   `measure_iUnion_fintype_le`) `≤ Σ_J ofReal((2ε)^{3-k}) vol S_J` (`cg_slice`)
   `≤ Σ_J ofReal((2ε)^{3-k}) ∫_{faceU J} ...` (`cg_area`, `cg_lintegral_faceU_eq`, `gcongr`).
3. Divide by `ofReal((2ε)³) ∈ (0, ∞)`: `ENNReal.ofReal((2ε)^{3-k}) = ofReal((2ε)³) * ofReal((2ε)^{-k})` since `k ≤ 3`
   (`Fintype.card_subtype_le` / `Fintype.card_le_of_injective` with `Subtype.val`; `Real.rpow_natCast`, `← Real.rpow_add`,
   `Nat.cast_sub`, `ENNReal.ofReal_mul`); `Finset.mul_sum`; `ENNReal.mul_le_mul_left` with `ofReal((2ε)³) ≠ 0, ≠ ∞`
   (`ENNReal.ofReal_pos`, `ENNReal.ofReal_ne_top`), `mul_one`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_pointwise {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) {u ε : ℝ} (hε : 0 < ε) (hsup : ∃ θ ∈ Kbox, u ≤ G θ) :
    1 ≤ ∑ J : Face, ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
      ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal G J u ε (faceEmb J v)) := by
  set c : ℝ := (2 * ε) ^ 3 with hc
  have hcpos : 0 < c := by positivity
  have hcover : cgCube ε ⊆ ⋃ J : Face, cgCube ε ∩ cgW J ⁻¹'
      ((fun v => cgGrad G J (faceEmb J v)) '' cgA G J u ε) := by
    intro z hz
    obtain ⟨J, hJ⟩ := cg_cover hG hε hsup hz
    exact Set.mem_iUnion.mpr ⟨J, hz, hJ⟩
  have key : ENNReal.ofReal c ≤ ∑ J : Face, ENNReal.ofReal c *
      (ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
        ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal G J u ε (faceEmb J v))) := by
    calc ENNReal.ofReal c = volume (cgCube ε) := (cg_volume_cube hε.le).symm
      _ ≤ volume (⋃ J : Face, cgCube ε ∩ cgW J ⁻¹'
          ((fun v => cgGrad G J (faceEmb J v)) '' cgA G J u ε)) := measure_mono hcover
      _ ≤ ∑ J : Face, volume (cgCube ε ∩ cgW J ⁻¹'
          ((fun v => cgGrad G J (faceEmb J v)) '' cgA G J u ε)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ J : Face, ENNReal.ofReal ((2 * ε) ^ (3 - Fintype.card (FreeIdx J))) *
          volume ((fun v => cgGrad G J (faceEmb J v)) '' cgA G J u ε) :=
        Finset.sum_le_sum fun J _ => cg_slice J hε.le _
      _ ≤ ∑ J : Face, ENNReal.ofReal c *
          (ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) *
            ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal G J u ε (faceEmb J v))) := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [cg_lintegral_faceU_eq hG J u ε]
        have hk : Fintype.card (FreeIdx J) ≤ 3 := by
          calc Fintype.card (FreeIdx J) ≤ Fintype.card (Fin 3) :=
                Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            _ = 3 := Fintype.card_fin 3
        have hpow : ENNReal.ofReal ((2 * ε) ^ (3 - Fintype.card (FreeIdx J))) =
            ENNReal.ofReal c * ENNReal.ofReal ((2 * ε) ^ (-(Fintype.card (FreeIdx J) : ℝ))) := by
          rw [← ENNReal.ofReal_mul hcpos.le]
          congr 1
          have h2 : (0 : ℝ) < 2 * ε := by positivity
          rw [hc, ← Real.rpow_natCast (2 * ε) 3, ← Real.rpow_add h2,
            ← Real.rpow_natCast (2 * ε) (3 - Fintype.card (FreeIdx J)), Nat.cast_sub hk]
          congr 1
        rw [hpow, mul_assoc]
        gcongr
        exact cg_area hG J u ε
  rw [← Finset.mul_sum] at key
  have hne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hnet : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← mul_one (ENNReal.ofReal c)] at key
  exact (ENNReal.mul_le_mul_iff_right hne0 hnet).mp (by simpa using key)

end GwPaper.Cr
