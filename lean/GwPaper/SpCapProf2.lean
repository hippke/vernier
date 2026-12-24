-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapFeas

/-!
# SpCapProf2

The smoothed cap is admissible: `Op.Prof2 λ (spCapH λ t η)`.
Plan: `smooth` = `sp_capH_contDiff`; `nonneg` from `sp_capH_ge` and `exp_pos`; `bdd` with `B = spCapH λ t η t`
(`sp_capH_le_top`); `gbdd` with `B = t ℓ₂'(t)²`: `deriv = spCapG` (`sp_capH_deriv`), zero for `u ≥ t`,
`u spCapG² ≤ t ℓ₂'(t)²` on `[0,t]` (`sp_capG_le_M`, `sp_capG_nonneg`); `le_ell` = `sp_capH_le_prof` + `sp_prof_le_ell2`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_capH_prof2 {lam t η : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) : Prof2 lam (spCapH lam t η) := by
  refine ⟨sp_capH_contDiff lam t η, fun u => (Real.exp_pos _).le.trans (sp_capH_ge hlam hη u),
    ⟨spCapH lam t η t, fun u => sp_capH_le_top hlam ht hη u⟩,
    ⟨t * spEll2D lam t ^ 2, fun u hu => ?_⟩, fun u hu => sp_capH_le_prof hlam ht hη hu |>.trans (sp_prof_le_ell2 hlam ht hu)⟩
  rw [sp_capH_deriv]
  rcases le_total t u with h | h
  · rw [sp_capG_of_ge hη h]
    have h0 : (0 : ℝ) ≤ t * spEll2D lam t ^ 2 := mul_nonneg ht.le (sq_nonneg _)
    nlinarith [h0]
  · have hG0 := sp_capG_nonneg (t := t) hlam hη u
    have hG := sp_capG_le_D (t := t) (η := η) hlam hu
    have hmono : spEll2D lam u ≤ spEll2D lam t :=
      sp_ell2D_monoOn hlam (Set.mem_Ici.2 hu) (Set.mem_Ici.2 ht.le) h
    have hsq : spCapG lam t η u ^ 2 ≤ spEll2D lam t ^ 2 :=
      pow_le_pow_left₀ hG0 (hG.trans hmono) 2
    exact mul_le_mul h hsq (sq_nonneg _) ht.le

end GwPaper.Sp
