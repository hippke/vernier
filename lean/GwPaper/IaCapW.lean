-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IkDefs

/-!
# Ia (group Ik), package `IaCapW`: the capped likelihood ratio `capW λ t` is an admissible weight

(elementary facts about `min`, bounded measurable function on a probability space).

Paper Sect. 4.1, Eq. (capped): the weight is `w = min(Λ, τ)` with `τ = Λ(t)` (`IkDefs.capW`). The hypotheses of
`GWCeiling.integral_test_indepCellMixture_le_truncated_cov` on `w` are: measurable, `0 ≤ w`, `w ≤ Λ`, `w²` integrable.

## Statements
`ia_measurable_capW`, `ia_capW_nonneg`, `ia_capW_le` (`w ≤ Λ`), `ia_capW_le_cap` (`w ≤ Λ t`),
`ia_integrable_capW_sq`, `ia_integrable_capW` (for `chi4`).

## Proof plan
* `ia_measurable_capW`: `unfold capW; exact (GwQ1.measurable_ncx2LR lam).min measurable_const`
  (`Measurable.min`).
* `ia_capW_nonneg`: `le_min (GwQ1.ncx2LR_nonneg lam y) (GwQ1.ncx2LR_nonneg lam t)`.
* `ia_capW_le`: `min_le_left _ _`. `ia_capW_le_cap`: `min_le_right _ _`.
* `ia_integrable_capW_sq`: `Integrable.of_bound` (or `Integrable.mono' (integrable_const (Λ t ^ 2))`) with
  `((ia_measurable_capW lam t).pow_const 2).aestronglyMeasurable`, bound `GwQ1.ncx2LR lam t ^ 2`:
  `‖capW y ^ 2‖ = capW y ^ 2 ≤ Λ(t)²` by `Real.norm_eq_abs`, `abs_of_nonneg (sq_nonneg _)`,
  `pow_le_pow_left₀ (ia_capW_nonneg ..) (ia_capW_le_cap ..) 2`. `chi4` is a probability measure
  (`GwQ2.chi4_isProbabilityMeasure`).
* `ia_integrable_capW`: same with bound `GwQ1.ncx2LR lam t` (`abs_of_nonneg (ia_capW_nonneg ..)`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

theorem ia_measurable_capW (lam : ℝ≥0) (t : ℝ) : Measurable (capW lam t) := by
  unfold capW
  exact (GwQ1.measurable_ncx2LR lam).min measurable_const

theorem ia_capW_nonneg (lam : ℝ≥0) (t y : ℝ) : 0 ≤ capW lam t y := by
  unfold capW
  exact le_min (GwQ1.ncx2LR_nonneg lam y) (GwQ1.ncx2LR_nonneg lam t)

theorem ia_capW_le (lam : ℝ≥0) (t y : ℝ) : capW lam t y ≤ GwQ1.ncx2LR lam y := by
  unfold capW
  exact min_le_left _ _

theorem ia_capW_le_cap (lam : ℝ≥0) (t y : ℝ) : capW lam t y ≤ GwQ1.ncx2LR lam t := by
  unfold capW
  exact min_le_right _ _

theorem ia_integrable_capW_sq (lam : ℝ≥0) (t : ℝ) :
    Integrable (fun y => capW lam t y ^ 2) GwQ2.chi4 := by
  refine Integrable.mono' (integrable_const (GwQ1.ncx2LR lam t ^ 2)) ?_ ?_
  · exact ((ia_measurable_capW lam t).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (ia_capW_nonneg lam t y) (ia_capW_le_cap lam t y) 2

theorem ia_integrable_capW (lam : ℝ≥0) (t : ℝ) : Integrable (capW lam t) GwQ2.chi4 := by
  refine Integrable.mono' (integrable_const (GwQ1.ncx2LR lam t)) ?_ ?_
  · exact (ia_measurable_capW lam t).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ia_capW_nonneg lam t y)]
    exact ia_capW_le_cap lam t y

end GwPaper.Ik
