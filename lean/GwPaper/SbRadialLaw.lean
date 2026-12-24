-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbRho4

/-!
# SbRadialLaw: radial integrals under `N(0, I₄)` are χ²₄ integrals

`∫ F(|x|²) dμn 4 = ∫_0^∞ F(y) rho4(y) dy` (Bochner, no integrability needed: both sides are the same
integral after `integral_map`), and the `lintegral` version.

Source: the design notes of part Sb step 3 (the original plan used polar coordinates; not needed: the law of
`|g|²` is already proved in `GwQ1.law_sumsq_eq_ncx2`, central case `GwQ1.ncx2_zero`).

## Proof plan
* `sbGaussC_eq`: `rfl` (both are `Measure.pi fun _ => gaussianReal 0 1`).
* `sbMap_nsq`: `have := GwQ1.law_sumsq_eq_ncx2 (0 : Fin 4 → ℝ) 0 (by simp)`; `simp only [Pi.zero_apply,
  add_zero] at this`; `rw [GwQ1.ncx2_zero] at this`; `exact this`.
* `sbLintegral_radial`: `rw [← lintegral_map hG sbNsq_meas,
  sbMap_nsq, sbChi2_one, lintegral_withDensity_eq_lintegral_mul _ (sbRho4_meas.ennreal_ofReal) hG]`; `rfl`/`simp [Pi.mul_apply]`.
* `sbIntegral_radial`: `rw [← integral_map (by fun_prop : AEMeasurable ..) hF.aestronglyMeasurable, sbMap_nsq,
  sbChi2_one, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]`;
  then `setIntegral_congr_fun measurableSet_Ioi` with `ENNReal.toReal_ofReal (sbRho4_nonneg hy.le)`, `smul_eq_mul`,
  `mul_comm`.
* `sbIntegrable_radial`: `integrable_map_measure` (`MeasureTheory.integrable_map_measure`) with `sbMap_nsq`,
  `sbChi2_one`, then `integrable_withDensity_iff_integrable_smul'`-type lemma
  (`MeasureTheory.integrable_withDensity_iff_integrable_smul₀`), and `IntegrableOn` = integrable w.r.t. the
  restricted measure; `ENNReal.toReal_ofReal`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

private lemma sbRho4_meas : Measurable rho4 := by
  unfold rho4; fun_prop

private lemma sbNsq_meas : Measurable fun x : Fin 4 → ℝ => ∑ i, x i ^ 2 := by fun_prop

theorem sbGaussC_eq : GwQ7.gaussC 4 = GWCeiling.Q10.μn 4 := by
  rfl

theorem sbMap_nsq :
    (GWCeiling.Q10.μn 4).map (fun x : Fin 4 → ℝ => ∑ i, x i ^ 2) = GwQ1.chi2 1 := by
  have := GwQ1.law_sumsq_eq_ncx2 (0 : Fin 4 → ℝ) 0 (by simp)
  simp only [Pi.zero_apply, add_zero] at this
  rw [GwQ1.ncx2_zero] at this
  exact this

theorem sbLintegral_radial (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G (∑ i, x i ^ 2) ∂GWCeiling.Q10.μn 4 =
      ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (rho4 y) * G y := by
  rw [← lintegral_map hG sbNsq_meas,
    sbMap_nsq, sbChi2_one,
    lintegral_withDensity_eq_lintegral_mul _ (sbRho4_meas.ennreal_ofReal) hG]
  rfl

theorem sbIntegral_radial (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ x, F (∑ i, x i ^ 2) ∂GWCeiling.Q10.μn 4 = ∫ y in Set.Ioi 0, F y * rho4 y := by
  rw [← integral_map sbNsq_meas.aemeasurable
    hF.aestronglyMeasurable, sbMap_nsq, sbChi2_one,
    integral_withDensity_eq_integral_toReal_smul (sbRho4_meas.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  rw [ENNReal.toReal_ofReal (sbRho4_nonneg (le_of_lt hy)), smul_eq_mul, mul_comm]

theorem sbIntegrable_radial (F : ℝ → ℝ) (hF : Measurable F) :
    Integrable (fun x => F (∑ i, x i ^ 2)) (GWCeiling.Q10.μn 4) ↔
      IntegrableOn (fun y => F y * rho4 y) (Set.Ioi 0) := by
  have hm : AEMeasurable (fun x : Fin 4 → ℝ => ∑ i, x i ^ 2) (GWCeiling.Q10.μn 4) := sbNsq_meas.aemeasurable
  have h1 := integrable_map_measure (μ := GWCeiling.Q10.μn 4) (g := F)
    hF.aestronglyMeasurable hm
  rw [sbMap_nsq, sbChi2_one] at h1
  rw [← Function.comp_def F, ← h1,
    integrable_withDensity_iff_integrable_smul' (sbRho4_meas.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold IntegrableOn
  refine integrable_congr (g := fun y => F y * rho4 y) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
  simp only []
  rw [ENNReal.toReal_ofReal (sbRho4_nonneg (le_of_lt hy)), smul_eq_mul, mul_comm]

end GwPaper.Sg
