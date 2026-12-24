-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapReg
import GwPaper.SbCapInteg
import GwPaper.SbRadialLaw

/-!
# SbCapEnergy: the gradient energy of the smoothed cap is at most `capE`

Source: SgDefs (`capE = ∫_0^∞ 4y capProfD² rho4`, `|∇H(|x|²)|² = 4|x|² H'(|x|²)²`).

## Proof plan
`integral_congr_ae`/`integral_congr` with `sbCapFun_gradSq lam s η R ht` turns the energy into
`∫ F(Σ zᵢ²) dμn 4` with `F y := 4 * y * sbCapG λ t s η R y ^ 2` (measurable: continuous); `sbIntegral_radial`
gives `∫_{Ioi 0} F · rho4`. Pointwise on `y > 0`: `0 ≤ sbCapG ≤ capProfD` (`sbCapG_nonneg`, `sbCapG_le_D`), hence
`sbCapG² ≤ capProfD²` (`pow_le_pow_left₀`) and `F y · rho4 y ≤ 4y capProfD² rho4` (`mul_le_mul_of_nonneg_left/right`,
`sbRho4_nonneg`). `setIntegral_mono_on measurableSet_Ioi` with integrability: RHS `sbCapE_integrable`;
LHS by `Integrable.mono'` against the RHS (both nonnegative; measurability from continuity of `sbCapG`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCap_energy {lam t s η R : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) (hη : 0 < η)
    (hR : t ≤ R) :
    ∫ z, ∑ i, GWCeiling.Q10.grad (sbCapFun lam t s η R) z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤
      capE lam t s := by
  have hF : Measurable (fun y : ℝ => 4 * y * sbCapG lam t s η R y ^ 2) :=
    ((measurable_const.mul measurable_id).mul
      ((sbCapG_continuous lam s η R ht).measurable.pow_const 2))
  have hrho : Measurable rho4 := by unfold rho4; fun_prop
  have hint := sbCapE_integrable hlam ht hs
  have hpt : ∀ y ∈ Set.Ioi (0 : ℝ), 4 * y * sbCapG lam t s η R y ^ 2 * rho4 y ≤
      4 * y * capProfD lam t s y ^ 2 * rho4 y := by
    intro y hy
    have hy' : 0 < y := hy
    have h0 := sbCapG_nonneg (η := η) (R := R) hlam ht hs hy'.le
    have h1 := sbCapG_le_D (η := η) (R := R) hlam ht hs hη hy'
    have hsq : sbCapG lam t s η R y ^ 2 ≤ capProfD lam t s y ^ 2 := pow_le_pow_left₀ h0 h1 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (sbRho4_nonneg hy'.le)
  have hintL : IntegrableOn (fun y => 4 * y * sbCapG lam t s η R y ^ 2 * rho4 y) (Set.Ioi 0) := by
    refine Integrable.mono' hint ((hF.mul hrho).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun y hy => ?_)
    have hy' : 0 < y := hy
    have h0 := sbCapG_nonneg (η := η) (R := R) hlam ht hs hy'.le
    have hnn : 0 ≤ 4 * y * sbCapG lam t s η R y ^ 2 * rho4 y :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sbRho4_nonneg hy'.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt y hy
  have h1 : ∫ z, ∑ i, GWCeiling.Q10.grad (sbCapFun lam t s η R) z i ^ 2 ∂(GWCeiling.Q10.μn 4) =
      ∫ z, (fun y : ℝ => 4 * y * sbCapG lam t s η R y ^ 2) (∑ i, z i ^ 2)
        ∂(GWCeiling.Q10.μn 4) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by
      simp only
      exact sbCapFun_gradSq lam s η R ht z)
  rw [h1, sbIntegral_radial _ hF]
  unfold capE
  exact setIntegral_mono_on hintL hint measurableSet_Ioi hpt

end GwPaper.Sg
