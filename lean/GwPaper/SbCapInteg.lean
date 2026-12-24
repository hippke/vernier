-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbCapProf
import GwPaper.SbRho4

/-!
# SbCapInteg: integrability of the cap mass and energy integrands; signs; the degenerate cap `t = 0`

Source: SgDefs (`capH0`, `capE`).

## Proof plan
* `sbCapE_nonneg`: `setIntegral_nonneg measurableSet_Ioi` and for `y > 0`: `4 * y ≥ 0`, `sq_nonneg`,
  `sbRho4_nonneg` (`mul_nonneg`). No hypothesis needed.
* `sbCapH0_integrable`: `Integrable.mono' (g := fun y => (ell λ t) * rho4 y + (s (t+2)/(2t²)) * (y * rho4 y))`
  (integrable: `sbRho4_integrableOn.const_mul`, `sbRho4_mul_integrableOn.const_mul`, `.add`); measurability
  `((sbCapProf_measurable _ _ _).mul (measurable rho4)).aestronglyMeasurable`; bound on `Ioi 0`
  (`ae_restrict_iff' measurableSet_Ioi`): `|capProf · rho4| = capProf · rho4` (`sbCapProf_ge` gives `≥ 0`) and
  `sbCapProf_le_lin`, `mul_le_mul_of_nonneg_right`, `ring_nf`.
* `sbCapE_integrable`: bound `4 M² (y · rho4 y)` (`M = sbCapM λ t s`): for `y > 0`,
  `0 ≤ capProfD ≤ M` (`sbCapProfD_nonneg`, `sbCapProfD_le_M`) so `capProfD² ≤ M²` (`pow_le_pow_left₀`);
  `sbRho4_mul_integrableOn.const_mul (4 * M^2)`.
* `sbCapH0_zero`: `setIntegral_congr_fun measurableSet_Ioi` with `sbCapProf_zero`, `integral_const_mul`
  (`integral_mul_left`), `sbRho4_integral`, `mul_one`.
* `sbCapE_zero`: integrand vanishes on `Ioi 0`: `capProfD λ 0 0 y = 0 * _ / _ = 0` for `y > 0` (`if_neg`);
  `setIntegral_congr_fun`, `integral_zero`.
* `sbCapH0_nonneg'`: case `t = 0`: `s = 0` by `ht0`, `sbCapH0_zero`, `exp_pos`; case `t > 0`:
  `setIntegral_nonneg measurableSet_Ioi` with `sbCapProf_ge` (`exp_pos`) and `sbRho4_nonneg`.
  NOTE: the frozen `capH0_nonneg` of SbMain lacks `t = 0 → s = 0` and is FALSE (`capH0 0 0 3 = -1/2`);
  this is the corrected statement.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapE_nonneg (lam t s : ℝ) : 0 ≤ capE lam t s := by
  unfold capE
  refine setIntegral_nonneg measurableSet_Ioi (fun y hy => ?_)
  have hy' : 0 < y := hy
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sbRho4_nonneg hy'.le)

theorem sbCapH0_integrable {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) :
    IntegrableOn (fun y => capProf lam t s y * rho4 y) (Set.Ioi 0) := by
  have hint : IntegrableOn (fun y => ell lam t * rho4 y
      + (s * (t + 2) / (2 * t ^ 2)) * (y * rho4 y)) (Set.Ioi 0) :=
    (sbRho4_integrableOn.const_mul _).add (sbRho4_mul_integrableOn.const_mul _)
  refine Integrable.mono' hint
    (((sbCapProf_measurable lam t s).mul (by unfold rho4; fun_prop)).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hy' : 0 < y := hy
  have h0 : 0 ≤ capProf lam t s y :=
    le_trans (Real.exp_pos _).le (sbCapProf_ge hlam ht hs hy'.le)
  have hr := sbRho4_nonneg hy'.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hr)]
  have := mul_le_mul_of_nonneg_right (sbCapProf_le_lin hlam ht hs hy'.le) hr
  calc _ ≤ _ := this
    _ = _ := by ring

theorem sbCapE_integrable {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) :
    IntegrableOn (fun y => 4 * y * capProfD lam t s y ^ 2 * rho4 y) (Set.Ioi 0) := by
  have hint : IntegrableOn (fun y => (4 * sbCapM lam t s ^ 2) * (y * rho4 y)) (Set.Ioi 0) :=
    sbRho4_mul_integrableOn.const_mul _
  refine Integrable.mono' hint
    ((((measurable_const.mul measurable_id).mul
      ((sbCapProfD_measurable lam t s).pow_const 2)).mul
      (by unfold rho4; fun_prop)).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hy' : 0 < y := hy
  have hr := sbRho4_nonneg hy'.le
  have hD0 := sbCapProfD_nonneg hlam ht hs hy'
  have hD1 := sbCapProfD_le_M hlam ht hs hy'
  have hsq : capProfD lam t s y ^ 2 ≤ sbCapM lam t s ^ 2 := pow_le_pow_left₀ hD0 hD1 2
  have hnn : 0 ≤ 4 * y * capProfD lam t s y ^ 2 * rho4 y :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hr
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h4y : 0 ≤ 4 * y * rho4 y := by positivity
  calc 4 * y * capProfD lam t s y ^ 2 * rho4 y
      = (4 * y * rho4 y) * capProfD lam t s y ^ 2 := by ring
    _ ≤ (4 * y * rho4 y) * sbCapM lam t s ^ 2 := mul_le_mul_of_nonneg_left hsq h4y
    _ = _ := by ring

theorem sbCapH0_zero (lam : ℝ) : capH0 lam 0 0 = Real.exp (-lam / 2) := by
  unfold capH0
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun y => Real.exp (-lam / 2) * rho4 y) (fun y hy => by
      show capProf lam 0 0 y * rho4 y = _
      rw [sbCapProf_zero lam hy]),
    integral_const_mul, sbRho4_integral, mul_one]

theorem sbCapE_zero (lam : ℝ) : capE lam 0 0 = 0 := by
  unfold capE
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun y hy => by
    have hy' : (0 : ℝ) < y := hy
    show 4 * y * capProfD lam 0 0 y ^ 2 * rho4 y = 0
    unfold capProfD
    rw [if_neg (not_le.2 hy')]
    simp)]
  simp

theorem sbCapH0_nonneg' {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ht0 : t = 0 → s = 0) : 0 ≤ capH0 lam t s := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [ht0 rfl, sbCapH0_zero]
    exact (Real.exp_pos _).le
  · unfold capH0
    refine setIntegral_nonneg measurableSet_Ioi (fun y hy => ?_)
    have hy' : 0 < y := hy
    exact mul_nonneg (le_trans (Real.exp_pos _).le (sbCapProf_ge hlam h hs hy'.le))
      (sbRho4_nonneg hy'.le)

end GwPaper.Sg
