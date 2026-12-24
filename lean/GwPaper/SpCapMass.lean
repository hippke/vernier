-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapDeficit
import GwPaper.SpRho2

/-!
# SpCapMass

Mass of the smoothed cap: `mass2 (spCapH λ t η) ≥ spMassIdeal λ t - 2 η ℓ₂'(t)`.
Plan: both integrands are bounded continuous times `rho2` (`sp_integrableOn_bdd_mul_rho2`; bounds `spCapH ≤ spCapH t`,
`spProfP ≤ ell2 λ t`); `setIntegral_mono_on` with `sp_capH_deficit`; `∫_{Ioi 0} rho2 = 1`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_capH_mass {lam t η : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) (hηt : η ≤ t / 2) :
    spMassIdeal lam t - 2 * η * spEll2D lam t ≤ mass2 (spCapH lam t η) := by
  have hη' : 0 < η := hη
  have hP : Measurable (spProfP lam t) := by
    unfold spProfP
    exact (sp_continuous_ell2 lam).measurable.comp (measurable_id.min measurable_const)
  have hHm : Measurable (spCapH lam t η) :=
    (continuous_iff_continuousAt.2 fun y => (sp_capH_hasDerivAt lam t η y).continuousAt).measurable
  have hPi : IntegrableOn (fun u => spProfP lam t u * rho2 u) (Ioi 0) := by
    refine sp_integrableOn_bdd_mul_rho2 hP (B := ell2 lam t) ?_
    intro u hu
    have h0 := sp_prof_nonneg hlam ht hu
    rw [abs_of_nonneg h0]
    unfold spProfP
    exact sp_ell2_monoOn hlam (le_min hu ht.le) ht.le (min_le_right _ _)
  have hHi : IntegrableOn (fun u => spCapH lam t η u * rho2 u) (Ioi 0) := by
    refine sp_integrableOn_bdd_mul_rho2 hHm (B := spCapH lam t η t) ?_
    intro u hu
    have h1 := sp_capH_ge (t := t) hlam hη u
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans h1)]
    exact sp_capH_le_top hlam ht hη u
  have hr : IntegrableOn rho2 (Ioi 0) := sp_integrableOn_rho2 (le_refl (0 : ℝ))
  have hc : IntegrableOn (fun u => 2 * η * spEll2D lam t * rho2 u) (Ioi 0) := hr.const_mul _
  have hmono : ∫ u in Ioi (0:ℝ), (spProfP lam t u * rho2 u - 2 * η * spEll2D lam t * rho2 u)
      ≤ ∫ u in Ioi (0:ℝ), spCapH lam t η u * rho2 u := by
    refine setIntegral_mono_on (hPi.sub hc) hHi measurableSet_Ioi ?_
    intro u hu
    have hd := sp_capH_deficit hlam ht hη hηt (le_of_lt hu)
    have := sp_rho2_nonneg u
    nlinarith
  rw [integral_sub hPi hc, integral_const_mul, sp_integral_Ioi_rho2 (le_refl (0:ℝ))] at hmono
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one] at hmono
  unfold mass2 spMassIdeal
  exact hmono

end GwPaper.Sp
