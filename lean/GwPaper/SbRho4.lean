-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbDefs

/-!
# SbRho4: the χ²₄ density `rho4 y = (y/4) e^{-y/2}` and the law `GwQ1.chi2 1`

Source: SgDefs (`rho4`), GwQ1/Erlang.lean (`chi2`, `densF`).

## Proof plan
* `sbRho4_nonneg`, `sbRho4_pos`: `unfold rho4; positivity`.
* `sbDensF_one`: `unfold GwQ1.densF rho4; simp [Nat.factorial]; ring_nf` (`-(y/2) = -y/2`: `neg_div`).
* `sbChi2_one`: `unfold GwQ1.chi2`; `GwQ1.chiDens 1 = (Set.Ioi 0).indicator (fun y => rho4 y)` pointwise
  (`Set.indicator_apply`, `sbDensF_one`), hence the density is `(Ioi 0).indicator (ofReal ∘ rho4)`
  (`Set.indicator_comp_of_zero` with `ENNReal.ofReal_zero`); then `withDensity_indicator measurableSet_Ioi`.
* `sbRho4_integrableOn`: `(GwQ1.integrableOn_densF 1 le_rfl).congr_fun` with `sbDensF_one` on `Ioi 0`.
* `sbRho4_integral`: `setIntegral_congr_fun measurableSet_Ioi` (`sbDensF_one`), `GwQ1.integral_Ioi_densF 1 le_rfl`,
  `GwQ1.chiSf_zero_right`.
* `sbRho4_mul_integrableOn`: `integrable_of_isBigO_exp_neg (b := 1/4)` with continuity on `Ici 0`
  (`fun_prop`) and `y * rho4 y = (y²/4) e^{-y/2} =O[atTop] e^{-y/4}`: from
  `(isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ) < 1/4)).isBigO` (`y² = o(e^{y/4})`) multiplied by
  `e^{-y/2}` (`Asymptotics.IsBigO.mul`, `Real.exp_add`); finish with `IsBigO.congr'`/`EventuallyEq` algebra.
  Alternative: `Real.GammaIntegral_convergent (s := 3)` and the substitution `y = 2x`
  (`MeasureTheory.IntegrableOn` of `comp_mul_left`).
* `sbRho4_sq_integrableOn`: same with power 3 (used for nothing heavier than bounds `y² rho4`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbRho4_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ rho4 y := by
  unfold rho4; positivity

theorem sbRho4_pos {y : ℝ} (hy : 0 < y) : 0 < rho4 y := by
  unfold rho4; positivity

theorem sbDensF_one (y : ℝ) : GwQ1.densF 1 y = rho4 y := by
  unfold GwQ1.densF rho4
  simp only [Nat.factorial, pow_one, Nat.cast_succ, Nat.cast_zero]
  rw [show -y / 2 = -(y / 2) by ring]
  ring

theorem sbChi2_one :
    GwQ1.chi2 1 = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun y => ENNReal.ofReal (rho4 y)) := by
  unfold GwQ1.chi2
  have h : (fun x => ENNReal.ofReal (GwQ1.chiDens 1 x)) =
      (Set.Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (rho4 y)) := by
    funext x
    by_cases hx : 0 < x
    · simp [GwQ1.chiDens, hx, sbDensF_one]
    · simp [GwQ1.chiDens, hx]
  rw [h, withDensity_indicator measurableSet_Ioi]

theorem sbRho4_integrableOn : IntegrableOn rho4 (Set.Ioi 0) := by
  refine (GwQ1.integrableOn_densF 1 le_rfl).congr_fun (fun y _ => sbDensF_one y) measurableSet_Ioi

theorem sbRho4_integral : ∫ y in Set.Ioi (0 : ℝ), rho4 y = 1 := by
  rw [← GwQ1.chiSf_zero_right 1, ← GwQ1.integral_Ioi_densF 1 le_rfl]
  exact (setIntegral_congr_fun measurableSet_Ioi (fun y _ => sbDensF_one y)).symm

theorem sbRho4_mul_integrableOn : IntegrableOn (fun y => y * rho4 y) (Set.Ioi 0) := by
  have h : IntegrableOn (fun y => 4 * GwQ1.densF 2 y) (Set.Ioi 0) :=
    (GwQ1.integrableOn_densF 2 le_rfl).const_mul 4
  refine IntegrableOn.congr_fun h (fun y _ => ?_) measurableSet_Ioi
  simp only [GwQ1.densF, rho4, Nat.factorial, Nat.cast_succ, Nat.cast_zero]
  rw [show -y / 2 = -(y / 2) by ring]
  ring

end GwPaper.Sg
