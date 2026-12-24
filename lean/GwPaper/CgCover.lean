-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgFaceSet
import GwPaper.CgFacePart
import GwPaper.CgBounds
import GwPaper.CgFirstOrder
import GwPaper.CgHessNeg

/-!
# CgCover: every perturbation `z ∈ Q_ε` is hit by some face gradient on the Rice set

If `G` is C² and `max_K G ≥ u`, then for every `z ∈ Q_ε` there is a face `J` with
`cgW J z ∈ Φ_J '' cgA G J u ε`, `Φ_J v = cgGrad G J (faceEmb J v)`. (Design notes step 1; U5 Lemma R1's perturbation idea.)

## Proof plan
`obtain ⟨θs, hθs, hu⟩ := hsup`. `g θ := G θ - cgDot z θ` is continuous (`hG.continuous`, `cgDot` is a finite sum of
products: `continuous_finset_sum`, `fun_prop`). `obtain ⟨θz, hθz, hmax⟩ := cg_kbox_compact.exists_isMaxOn cg_kbox_nonempty
g.continuousOn`. `obtain ⟨J, v₀, hv₀, rfl⟩ := cg_face_cover hθz`. `hloc := cg_isLocalMax_face G z J hv₀ hmax`.
Refine `⟨J, v₀, ⟨hv₀, ?grad, ?hess, ?level⟩, cg_first_order hG.differentiable (by norm_num) hloc⟩`:
* grad: rewrite `cgGrad G J (faceEmb J v₀) = cgW J z` (`cg_first_order`), then `cg_cgW_bound hε.le hz J i`.
* hess: `cg_hess_negSemidef hG hloc`.
* level: `hmax hθs : g θs ≤ g θz`, so `G θz ≥ G θs - (cgDot z θs - cgDot z θz) ≥ u - 1481 ε ≥ u - 1500 ε`
  (`cg_dot_diff_bound hε.le hz hθs hθz`, `abs_le`, `linarith`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_cover {G : Θ → ℝ} (hG : ContDiff ℝ 2 G) {u ε : ℝ} (hε : 0 < ε) (hsup : ∃ θ ∈ Kbox, u ≤ G θ)
    {z : Θ} (hz : z ∈ cgCube ε) :
    ∃ J : Face, cgW J z ∈ (fun v => cgGrad G J (faceEmb J v)) '' cgA G J u ε := by
  obtain ⟨θs, hθs, hu⟩ := hsup
  have hcont : Continuous fun θ : Θ => G θ - cgDot z θ := by
    have : Continuous fun θ : Θ => cgDot z θ := by
      unfold cgDot
      fun_prop
    exact hG.continuous.sub this
  obtain ⟨θz, hθz, hmax⟩ := cg_kbox_compact.exists_isMaxOn cg_kbox_nonempty hcont.continuousOn
  obtain ⟨J, v₀, hv₀, rfl⟩ := cg_face_cover hθz
  have hloc := cg_isLocalMax_face G z J hv₀ hmax
  have hfo := cg_first_order (hG.differentiable (by norm_num)) hloc
  refine ⟨J, v₀, ⟨hv₀, ?_, cg_hess_negSemidef hG hloc, ?_⟩, hfo⟩
  · intro i
    rw [hfo]
    exact cg_cgW_bound hε.le hz J i
  · have h1 : G θs - cgDot z θs ≤ G (faceEmb J v₀) - cgDot z (faceEmb J v₀) := hmax hθs
    have h2 := abs_le.mp (cg_dot_diff_bound hε.le hz hθs hθz)
    linarith [h2.1, h2.2]

end GwPaper.Cr
