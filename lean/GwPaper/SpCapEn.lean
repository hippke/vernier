-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapH
import GwPaper.SpRho2

/-!
# SpCapEn

Energy: `en2 (spCapH λ t η) ≤ spEnIdeal λ t`.
Plan: `deriv (spCapH …) = spCapG` (`sp_capH_deriv`); `spCapG = 0` on `[t,∞)`, so `en2 = ∫_{Ioc 0 t} 4u spCapG² rho2`
(`setIntegral_eq_of_subset`-type split of `Ioi 0 = Ioc 0 t ∪ Ioi t`); pointwise `spCapG² ≤ ℓ₂'²` on `[0,t]`
(`sp_capG_nonneg`, `sp_capG_le_D`); integrability: continuous on the compact `Icc 0 t`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_capH_en {lam t η : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) :
    en2 (spCapH lam t η) ≤ spEnIdeal lam t := by
  have hrc : Continuous rho2 := by unfold rho2; fun_prop
  have hD := sp_continuous_ell2D lam
  have hG := sp_capG_continuous lam t η
  have hcont1 : Continuous fun u : ℝ => 4 * u * spCapG lam t η u ^ 2 * rho2 u := by fun_prop
  have hcont2 : Continuous fun u : ℝ => 4 * u * spEll2D lam u ^ 2 * rho2 u := by fun_prop
  have hderiv : ∀ u, deriv (spCapH lam t η) u = spCapG lam t η u := fun u => by
    rw [sp_capH_deriv]
  simp only [en2, hderiv]
  have hsplit : ∫ u in Ioi (0 : ℝ), 4 * u * spCapG lam t η u ^ 2 * rho2 u =
      ∫ u in Ioc (0 : ℝ) t, 4 * u * spCapG lam t η u ^ 2 * rho2 u := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact Ioc_subset_Ioi_self
    · intro u hu
      have : t ≤ u := by
        by_contra h
        exact hu.2 ⟨hu.1, not_le.mp h |>.le⟩
      rw [sp_capG_of_ge hη this]; simp
  rw [hsplit]
  unfold spEnIdeal
  apply setIntegral_mono_on
  · exact (hcont1.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (hcont2.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact measurableSet_Ioc
  · intro u hu
    have h0 := sp_capG_nonneg (t := t) hlam hη u
    have h1 := sp_capG_le_D (t := t) (η := η) hlam hu.1.le
    have hsq : spCapG lam t η u ^ 2 ≤ spEll2D lam u ^ 2 := pow_le_pow_left₀ h0 h1 2
    have hr := sp_rho2_nonneg u
    have hu0 : 0 ≤ 4 * u := by linarith [hu.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hu0) hr

end GwPaper.Sp
