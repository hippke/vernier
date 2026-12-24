-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgAMeas

/-!
# CgRiceA: the Rice integrand over `faceU J` is `|det H|` over the Rice set

`∫_{faceU J} cgRiceVal G J u ε (faceEmb J v) dv = ∫_{cgA G J u ε} |det cgHess G J (faceEmb J v)| dv`.

## Proof plan
RHS: `← setLIntegral_indicator (cg_cgA_measurable hG J u ε)` is over `univ`; better: since `cgA ⊆ faceU`,
`∫⁻ v in cgA, f = ∫⁻ v in faceU J, (cgA).indicator f` (`setLIntegral_indicator` + `Measure.restrict_restrict` +
`Set.inter_eq_left.mpr (cg_cgA_sub ..)`). Then `setLIntegral_congr_fun (cg_faceU_measurable J)`: for `v ∈ faceU J`,
`ENNReal.ofReal (cgRiceVal ..) = (cgA ..).indicator (fun v => ENNReal.ofReal |det ..|) v`: unfold `cgRiceVal`, `cgA`, `cgGrad`;
`by_cases` on the condition; `simp [Set.indicator, hv, *]` (the `if` condition of `cgRiceVal` is the tail of the
membership condition of `cgA`, with `cgGrad G J θ i = fderiv ℝ G θ (faceTan J i)` by `rfl`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_lintegral_faceU_eq {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) (u ε : ℝ) :
    ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal G J u ε (faceEmb J v)) =
      ∫⁻ v in cgA G J u ε, ENNReal.ofReal |(cgHess G J (faceEmb J v)).det| := by
  have hA : MeasurableSet (cgA G J u ε) := cg_cgA_measurable hG J u ε
  have hsub : cgA G J u ε ⊆ faceU J := cg_cgA_sub G J u ε
  calc ∫⁻ v in faceU J, ENNReal.ofReal (cgRiceVal G J u ε (faceEmb J v))
      = ∫⁻ v in faceU J, (cgA G J u ε).indicator
          (fun v => ENNReal.ofReal |(cgHess G J (faceEmb J v)).det|) v := by
        refine setLIntegral_congr_fun (cg_faceU_measurable J) fun v hv => ?_
        by_cases h : (∀ i : FreeIdx J, |fderiv ℝ G (faceEmb J v) (faceTan J i)| ≤ (1 + 1 / 10 ^ 6) * ε) ∧
            (-(cgHess G J (faceEmb J v))).PosSemidef ∧ u - 1500 * ε ≤ G (faceEmb J v)
        · have hmem : v ∈ cgA G J u ε := ⟨hv, h.1, h.2.1, h.2.2⟩
          rw [Set.indicator_of_mem hmem]
          simp only [cgRiceVal, if_pos h]
        · have hnot : v ∉ cgA G J u ε := fun hm => h ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
          rw [Set.indicator_of_notMem hnot]
          simp only [cgRiceVal, if_neg h, ENNReal.ofReal_zero]
    _ = ∫⁻ v in cgA G J u ε ∩ faceU J,
          ENNReal.ofReal |(cgHess G J (faceEmb J v)).det| :=
        setLIntegral_indicator hA _
    _ = ∫⁻ v in cgA G J u ε, ENNReal.ofReal |(cgHess G J (faceEmb J v)).det| := by
        rw [Set.inter_eq_left.mpr hsub]

end GwPaper.Cr
