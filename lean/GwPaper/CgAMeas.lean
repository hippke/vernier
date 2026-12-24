-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgGradDeriv
import GwPaper.CgPsdClosed
import GwPaper.CgFaceSet

/-!
# CgAMeas: the Rice set `cgA G J u ε` is measurable and contained in `faceU J`

## Proof plan
* `cg_cgA_sub`: `fun v hv => hv.1`.
* `cg_cgA_measurable`: `cgA = faceU J ∩ (⋂ i, {v | |Φ v i| ≤ c}) ∩ {v | (-(H (faceEmb J v))).PosSemidef} ∩ {v | u - 1500ε ≤ G (faceEmb J v)}`
  (`ext; simp [cgA, and_assoc]`). `faceU J`: `cg_faceU_measurable`. The others are closed: continuity of
  `v ↦ cgGrad G J (faceEmb J v) i` (`cg_grad_continuous` ∘ `cg_faceEmb_continuous`), of `v ↦ -(cgHess G J (faceEmb J v))`
  (`cg_hess_continuous`, `.neg`) with `cg_measurableSet_preimage_posSemidef`, and of `G ∘ faceEmb J` (`hG.continuous`).
  `measurableSet_le` / `IsClosed.measurableSet`, `MeasurableSet.iInter`, `.inter`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_cgA_sub (G : Θ → ℝ) (J : Face) (u ε : ℝ) : cgA G J u ε ⊆ faceU J := by
  intro v hv
  exact hv.1

theorem cg_cgA_measurable {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) (J : Face) (u ε : ℝ) :
    MeasurableSet (cgA G J u ε) := by
  have hE : Continuous (faceEmb J) := cg_faceEmb_continuous J
  have hgrad : Continuous (fun v => cgGrad G J (faceEmb J v)) :=
    (cg_grad_continuous hG J).comp hE
  have hhess : Continuous (fun v => -(cgHess G J (faceEmb J v))) :=
    ((cg_hess_continuous hG J).comp hE).neg
  have hGv : Continuous (fun v => G (faceEmb J v)) := hG.continuous.comp hE
  have hset : cgA G J u ε = faceU J ∩ (⋂ i : FreeIdx J, {v | |cgGrad G J (faceEmb J v) i| ≤ (1 + 1 / 10 ^ 6) * ε})
      ∩ {v | (-(cgHess G J (faceEmb J v))).PosSemidef} ∩ {v | u - 1500 * ε ≤ G (faceEmb J v)} := by
    ext v
    simp only [cgA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter (cg_faceU_measurable J) ?_)
    ?_) ?_
  · refine MeasurableSet.iInter fun i => ?_
    have hi : Continuous (fun v => |cgGrad G J (faceEmb J v) i|) :=
      continuous_abs.comp ((continuous_apply i).comp hgrad)
    exact measurableSet_le hi.measurable measurable_const
  · exact cg_measurableSet_preimage_posSemidef hhess
  · exact measurableSet_le measurable_const hGv.measurable

end GwPaper.Cr
