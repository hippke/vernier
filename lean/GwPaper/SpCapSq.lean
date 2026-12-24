-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapFeas
import GwPaper.SpRho2

/-!
# SpCapSq

Second moment: `sq2 (spCapH λ t η) ≤ spSqIdeal λ t` (`0 ≤ spCapH ≤ spProfP` on `[0,∞)`).
Plan: `setIntegral_mono_on` on `Ioi 0` with `pow_le_pow_left` and the integrability lemmas of `SpRho2`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_capH_sq {lam t η : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) :
    sq2 (spCapH lam t η) ≤ spSqIdeal lam t := by
  have hHc : Continuous (spCapH lam t η) :=
    continuous_iff_continuousAt.2 fun y => (sp_capH_hasDerivAt lam t η y).continuousAt
  have hPc : Continuous (spProfP lam t) :=
    (sp_continuous_ell2 lam).comp (continuous_id.min continuous_const)
  have hPle : ∀ u, 0 ≤ u → spProfP lam t u ≤ ell2 lam t := fun u hu => by
    unfold spProfP
    exact sp_ell2_monoOn hlam (le_min hu ht.le) ht.le (min_le_right _ _)
  have hHnn : ∀ u, 0 ≤ u → 0 ≤ spCapH lam t η u := fun u _ =>
    (Real.exp_pos _).le.trans (sp_capH_ge hlam hη u)
  have hHle : ∀ u, 0 ≤ u → spCapH lam t η u ≤ ell2 lam t := fun u hu =>
    (sp_capH_le_prof hlam ht hη hu).trans (hPle u hu)
  have hPnn : ∀ u, 0 ≤ u → 0 ≤ spProfP lam t u := fun u hu => sp_prof_nonneg hlam ht hu
  have hBH : ∀ u, 0 ≤ u → |spCapH lam t η u ^ 2| ≤ ell2 lam t ^ 2 := fun u hu => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h0 := hHnn u hu
    have h1 := hHle u hu
    nlinarith
  have hBP : ∀ u, 0 ≤ u → |spProfP lam t u ^ 2| ≤ ell2 lam t ^ 2 := fun u hu => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h0 := hPnn u hu
    have h1 := hPle u hu
    nlinarith
  have hIH : IntegrableOn (fun u => spCapH lam t η u ^ 2 * rho2 u) (Ioi 0) :=
    sp_integrableOn_bdd_mul_rho2 (hHc.pow 2).measurable hBH
  have hIP : IntegrableOn (fun u => spProfP lam t u ^ 2 * rho2 u) (Ioi 0) :=
    sp_integrableOn_bdd_mul_rho2 (hPc.pow 2).measurable hBP
  unfold sq2 spSqIdeal
  apply setIntegral_mono_on hIH hIP measurableSet_Ioi
  intro u hu
  have hu0 : 0 ≤ u := (Set.mem_Ioi.1 hu).le
  apply mul_le_mul_of_nonneg_right _ (sp_rho2_nonneg u)
  have h0 := hHnn u hu0
  have h1 := sp_capH_le_prof hlam ht hη hu0
  have h2 := hPnn u hu0
  nlinarith

end GwPaper.Sp
