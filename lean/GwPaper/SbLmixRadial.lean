-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbLmixCont

/-!
# SbLmixRadial: `Lmix (isoPrior 4 λ)` is a continuous function of `|y|²`

`Lmix (isoPrior 4 λ) y = sbLr λ |y|²` with `sbLr λ r = Lmix (isoPrior 4 λ) (√r, 0, 0, 0)`, and `sbLr λ`
is continuous on `ℝ`.

Source: GwQ9/Radial.lean (Householder invariance `isoPrior_map_refl`, `refl_map`,
`oracleLik_refl`), the design notes of part Sb step 1.

## Proof plan
* `sbNsq_ray`: `Fin.sum_univ_four`, `sbRay`, `if_pos rfl`, the other three entries are `0`
  (`Fin.ext_iff`/`decide`), `Real.sq_sqrt hr`.
* `sbLmix_refl`: `unfold GWCeiling.Q11.Lmix`; `simp_rw [GwQ9.oracleLik_refl]`; then
  `conv_rhs => rw [← GwQ9.isoPrior_map_refl lam v]` and
  `integral_map (GwQ9.measurable_refl v).aemeasurable (GwQ9.measurable_oracleLik_left y).aestronglyMeasurable`.
* `sbLmix_radial`: put `b := sbRay (Σ yᵢ²)`; `GwQ9.nsq y = GwQ9.nsq b` (`sbNsq_ray`, `GwQ9.nsq` unfolds to
  `Σ yᵢ²`); `GwQ9.refl_map h : refl (y - b) y = b`; so `sbLr lam (Σ yᵢ²) = Lmix (refl (y-b) y) = Lmix y`
  by `sbLmix_refl`.
* `sbLr_continuous`: `(sbLmix_continuous _).comp (continuous_pi fun i => ?_)` — each coordinate of `sbRay` is
  `Real.continuous_sqrt` or `continuous_const` (`by fin_cases i <;> simp [sbRay] <;> fun_prop`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbNsq_ray {r : ℝ} (hr : 0 ≤ r) : ∑ i, sbRay r i ^ 2 = r := by
  simp [sbRay, Real.sq_sqrt hr]

theorem sbLmix_refl (lam : ℝ) (v y : Fin 4 → ℝ) :
    GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) (GwQ9.refl v y) =
      GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y := by
  unfold GWCeiling.Q11.Lmix
  simp_rw [GwQ9.oracleLik_refl]
  conv_rhs => rw [← GwQ9.isoPrior_map_refl lam v]
  rw [integral_map (GwQ9.measurable_refl v).aemeasurable
    (GwQ9.measurable_oracleLik_left y).aestronglyMeasurable]

theorem sbLmix_radial (lam : ℝ) (y : Fin 4 → ℝ) :
    GWCeiling.Q11.Lmix (GwQ7.isoPrior 4 lam) y = sbLr lam (∑ i, y i ^ 2) := by
  have hn : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnb : GwQ9.nsq y = GwQ9.nsq (sbRay (∑ i, y i ^ 2)) := by
    unfold GwQ9.nsq
    rw [sbNsq_ray hn]
  have hmap := GwQ9.refl_map hnb
  unfold sbLr
  rw [← hmap]
  exact (sbLmix_refl lam _ y).symm

theorem sbLr_continuous (lam : ℝ) : Continuous (sbLr lam) := by
  unfold sbLr
  refine (sbLmix_continuous (GwQ7.isoPrior 4 lam)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa [sbRay] using Real.continuous_sqrt
  all_goals (simp [sbRay]; fun_prop)

end GwPaper.Sg
