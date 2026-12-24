-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbEllMass
import GwPaper.SbCapInteg
import GwPaper.SbEllConvex

/-!
# SbH0Bounds: `e^{-λ/2} ≤ capH0 λ t s` and the vacuity guard `capH0 λ t 0 < 1` (`λ > 0`, `t > 0`)

Source: the design notes of part Sb step 5.

## Proof plan
* `sbCapH0_ge`: `e^{-λ/2} = ∫_{Ioi 0} e^{-λ/2} rho4` (`integral_mul_left`, `sbRho4_integral`);
  `setIntegral_mono_on measurableSet_Ioi` with integrability (`sbRho4_integrableOn.const_mul`,
  `sbCapH0_integrable hlam ht hs`) and pointwise `sbCapProf_ge hlam ht hs hy.le` times `sbRho4_nonneg`.
* `sbCapH0_lt_one`: `1 - capH0 λ t 0 = ∫_{Ioi 0} (ell λ y - capProf λ t 0 y) rho4 y`
  (`sbEll_integral hlam.le`, `integral_sub (sbEll_integrableOn _) (sbCapH0_integrable ..)`, `sub_mul`).
  Integrand `g ≥ 0` on `Ioi 0`: `sbCapProf_le_ell hlam.le ht le_rfl (sTan ≥ 0: sbEll_deriv, sbEll1_nonneg,
  positivity)`, times `rho4 ≥ 0`. Positivity of the integral: `integral_pos_iff_support_of_nonneg_ae`
  (w.r.t. `volume.restrict (Ioi 0)`); the support contains `Ioi t`: for `y > t`,
  `capProf λ t 0 y = ell λ t` (`if_neg`, `zero_mul`, `add_zero`) `< ell λ y` (`sbEll_strictMonoOn hlam`),
  `rho4 y > 0` (`sbRho4_pos`); `Measure.restrict_apply`, `volume (Ioi t ∩ Ioi 0) = ∞ > 0`
  (`Set.Ioi_inter_Ioi`, `Real.volume_Ioi`), `measure_mono`. Conclude with `linarith`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators

namespace GwPaper.Sg

theorem sbCapH0_ge {lam t s : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 ≤ s) :
    Real.exp (-lam / 2) ≤ capH0 lam t s := by
  have h1 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-lam / 2) * rho4 y = Real.exp (-lam / 2) := by
    rw [integral_const_mul, sbRho4_integral, mul_one]
  rw [← h1]
  unfold capH0
  refine setIntegral_mono_on (sbRho4_integrableOn.const_mul _)
    (sbCapH0_integrable hlam ht hs) measurableSet_Ioi (fun y hy => ?_)
  exact mul_le_mul_of_nonneg_right (sbCapProf_ge hlam ht hs (le_of_lt hy))
    (sbRho4_nonneg (le_of_lt hy))

theorem sbCapH0_lt_one {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : capH0 lam t 0 < 1 := by
  have hs0 : (0 : ℝ) ≤ sTan lam t := by
    unfold sTan
    rw [sbEll_deriv]
    have := sbEll1_nonneg hlam.le ht.le
    positivity
  have hint := sbCapH0_integrable hlam.le ht le_rfl (s := 0)
  have hE := sbEll_integrableOn hlam.le
  have hg : (∫ y in Set.Ioi (0 : ℝ), (ell lam y * rho4 y - capProf lam t 0 y * rho4 y)) =
      1 - capH0 lam t 0 := by
    rw [integral_sub hE hint, sbEll_integral hlam.le]; rfl
  have hnn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ ell lam y * rho4 y - capProf lam t 0 y * rho4 y := by
    intro y hy
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (sbCapProf_le_ell hlam.le ht le_rfl
      (by simpa using hs0) (le_of_lt hy))) (sbRho4_nonneg (le_of_lt hy))
  have hpos : 0 < ∫ y in Set.Ioi (0 : ℝ), (ell lam y * rho4 y - capProf lam t 0 y * rho4 y) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hnn)) (hE.sub hint)]
    have hsub : Set.Ioi t ⊆ Function.support
        (fun y => ell lam y * rho4 y - capProf lam t 0 y * rho4 y) := by
      intro y hy
      have hyt : t < y := hy
      have hy0 : 0 < y := ht.trans hyt
      have hc : capProf lam t 0 y = ell lam t := by
        unfold capProf
        rw [if_neg (not_le.2 hyt)]; simp
      have hlt : ell lam t < ell lam y :=
        sbEll_strictMonoOn hlam (Set.mem_Ici.2 ht.le) (Set.mem_Ici.2 hy0.le) hyt
      simp only [Function.mem_support]
      rw [← sub_mul, hc]
      exact mul_ne_zero (sub_ne_zero.2 hlt.ne') (sbRho4_pos hy0).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply' measurableSet_Ioi, Set.Ioi_inter_Ioi]
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  linarith

end GwPaper.Sg
