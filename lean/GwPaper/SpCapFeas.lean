-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapH

/-!
# SpCapFeas

Feasibility: `spCapH ≤ spProfP ≤ ell2` on `[0,∞)`.
Plan: on `[0,t]`: `D(u) = ell2 λ u - spCapH λ t η u` has `D(0) = 0` and `D' = ℓ₂' - spCapG ≥ 0`
(`sp_capG_le_D`), so `D ≥ 0` (`monotoneOn_of_deriv_nonneg` on `Icc 0 t`). For `u ≥ t`: `spCapH u = spCapH t ≤ ell2 t
= spProfP u`. `spProfP ≤ ell2`: `min u t ≤ u` and `sp_ell2_monoOn`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_prof_le_ell2 {lam t u : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hu : 0 ≤ u) : spProfP lam t u ≤ ell2 lam u := by
  unfold spProfP
  exact sp_ell2_monoOn hlam (le_min hu ht.le) hu (min_le_left _ _)

theorem sp_prof_nonneg {lam t u : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ spProfP lam t u := by
  unfold spProfP
  exact (sp_ell2_pos lam _ hlam (le_min hu ht.le)).le

theorem sp_capH_le_prof {lam t η u : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) (hu : 0 ≤ u) :
    spCapH lam t η u ≤ spProfP lam t u := by
  have hHc : Continuous (spCapH lam t η) :=
    continuous_iff_continuousAt.2 fun y => (sp_capH_hasDerivAt lam t η y).continuousAt
  have h1 : MonotoneOn (fun y => ell2 lam y - spCapH lam t η y) (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact (sp_continuous_ell2 lam).continuousOn.sub hHc.continuousOn
    · intro x hx
      exact (((sp_hasDerivAt_ell2 lam x).sub (sp_capH_hasDerivAt lam t η x)).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y => ell2 lam y - spCapH lam t η y) (spEll2D lam x - spCapG lam t η x) x :=
        (sp_hasDerivAt_ell2 lam x).sub (sp_capH_hasDerivAt lam t η x)
      rw [hd.deriv]
      have := sp_capG_le_D (t := t) (η := η) hlam hx.1.le
      linarith
  have hF0 : ell2 lam 0 - spCapH lam t η 0 = 0 := by
    rw [sp_capH_zero, sp_ell2_zero]; ring
  have hFt : 0 ≤ ell2 lam t - spCapH lam t η t := by
    have := h1 (Set.left_mem_Icc.2 ht.le) (Set.right_mem_Icc.2 ht.le) ht.le
    simp only at this
    linarith
  unfold spProfP
  rcases le_or_gt u t with hut | hut
  · have := h1 (Set.left_mem_Icc.2 ht.le) ⟨hu, hut⟩ hu
    simp only at this
    rw [min_eq_left hut]
    linarith
  · rw [min_eq_right hut.le, sp_capH_of_ge ht hη hut.le]
    linarith

end GwPaper.Sp
