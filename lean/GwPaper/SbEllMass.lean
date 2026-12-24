-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbNcx2Dens

/-!
# SbEllMass: `∫_0^∞ ell λ · rho4 = 1` (the mixture likelihood ratio has unit mass under H0)

Source: SgDefs (`ell`, `rho4`); used for the vacuity guard `capH0_pos_lt_one`.

## Proof plan
* `sbEll_lintegral`: `ncx2 λ` is a probability measure (instance in GwQ1/Noncentral.lean), so
  `1 = ncx2 λ univ = (chi2 1).withDensity (ofReal ∘ ell λ) univ` (`sbNcx2_eq_withDensity hlam`,
  `withDensity_apply _ MeasurableSet.univ`, `Measure.restrict_univ`); `sbChi2_one` and
  `lintegral_withDensity_eq_lintegral_mul` turn it into `∫⁻ y in Ioi 0, ofReal (rho4 y) * ofReal (ell λ y)`;
  `ENNReal.ofReal_mul` (`sbRho4_nonneg`), `mul_comm`.
* `sbEll_integrableOn`: `⟨measurability (continuous), (hasFiniteIntegral from sbEll_lintegral)⟩`:
  `HasFiniteIntegral` via `ofReal_norm`/`Real.norm_of_nonneg` on `Ioi 0` (`setLIntegral_congr_fun`) and
  the value `1 < ∞`. Nonnegativity: `0 ≤ ell λ y` (`sbEll_ge`, `exp_pos`), `sbRho4_nonneg`.
* `sbEll_integral`: `integral_eq_lintegral_of_nonneg_ae` (on `volume.restrict (Ioi 0)`, `ae_restrict_iff'`),
  `sbEll_lintegral`, `ENNReal.toReal_one`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbEll_lintegral {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (ell lam y * rho4 y) = 1 := by
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (rho4 y)) := by
    unfold rho4; fun_prop
  have hl : Measurable (fun y : ℝ => ENNReal.ofReal (ell lam y)) :=
    (sbEll_continuous lam).measurable.ennreal_ofReal
  have h1 : GwQ1.ncx2 lam.toNNReal Set.univ = 1 := measure_univ
  rw [sbNcx2_eq_withDensity hlam, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    sbChi2_one, lintegral_withDensity_eq_lintegral_mul _ hmeas hl] at h1
  rw [← h1]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy' : 0 ≤ y := le_of_lt hy
  show _ = ENNReal.ofReal (rho4 y) * ENNReal.ofReal (ell lam y)
  rw [← ENNReal.ofReal_mul (sbRho4_nonneg hy'), mul_comm]

private lemma sbEllMass_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {y : ℝ} (hy : 0 < y) :
    0 ≤ ell lam y * rho4 y :=
  mul_nonneg ((Real.exp_pos _).le.trans (sbEll_ge hlam hy.le)) (sbRho4_nonneg hy.le)

theorem sbEll_integrableOn {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun y => ell lam y * rho4 y) (Set.Ioi 0) := by
  have hc : Measurable (fun y : ℝ => ell lam y * rho4 y) := by
    have : Measurable rho4 := by unfold rho4; fun_prop
    exact (sbEll_continuous lam).measurable.mul this
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have : ∫⁻ y in Set.Ioi 0, ‖ell lam y * rho4 y‖ₑ =
      ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (ell lam y * rho4 y) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [← ofReal_norm, Real.norm_of_nonneg (sbEllMass_nonneg hlam hy)]
  show ∫⁻ y in Set.Ioi 0, ‖ell lam y * rho4 y‖ₑ < ⊤
  rw [this, sbEll_lintegral hlam]
  exact ENNReal.one_lt_top

theorem sbEll_integral {lam : ℝ} (hlam : 0 ≤ lam) : ∫ y in Set.Ioi (0 : ℝ), ell lam y * rho4 y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [sbEll_lintegral hlam]; simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    exact sbEllMass_nonneg hlam hy
  · have : Measurable rho4 := by unfold rho4; fun_prop
    exact ((sbEll_continuous lam).measurable.mul this).aestronglyMeasurable

end GwPaper.Sg
