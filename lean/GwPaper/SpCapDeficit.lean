-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapFeas
import GwPaper.SpCapH

/-!
# SpCapDeficit

Mass deficit of the smoothing: `spProfP - spCapH ≤ 2 η ℓ₂'(t)` on `[0,∞)`.
Plan: `spProfP u - spCapH u = ∫_0^{min u t} (ℓ₂' - spCapG)`; the integrand vanishes on `[η, t-η]`
(`sp_capG_eq_inner`) and is `≤ ℓ₂'(t)` elsewhere (`sp_ell2D_monoOn`); two intervals of length `≤ η`
(`intervalIntegral.integral_mono_on`, or the mean value bound `Convex.image_sub_le_mul_sub_of_deriv_le` on
`[0,η]` and `[t-η,t]` as in `SbCapDeficit`). Needs `η ≤ t/2`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

private theorem spdef_step {lam t η C a b : ℝ} (hab : a ≤ b)
    (hC : ∀ x, a < x → x < b → spEll2D lam x - spCapG lam t η x ≤ C) :
    (ell2 lam b - spCapH lam t η b) - (ell2 lam a - spCapH lam t η a) ≤ C * (b - a) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (f := fun y => ell2 lam y - spCapH lam t η y) (C := C) ?_ ?_ ?_ a (Set.left_mem_Icc.2 hab) b
    (Set.right_mem_Icc.2 hab) hab
  · exact ((sp_continuous_ell2 lam).sub (sp_capH_contDiff lam t η).continuous).continuousOn
  · intro x _
    exact (((sp_hasDerivAt_ell2 lam x).sub (sp_capH_hasDerivAt lam t η x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun y => ell2 lam y - spCapH lam t η y)
        (spEll2D lam x - spCapG lam t η x) x :=
      (sp_hasDerivAt_ell2 lam x).sub (sp_capH_hasDerivAt lam t η x)
    rw [hd.deriv]
    exact hC x hx.1 hx.2

theorem sp_capH_deficit {lam t η u : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) (hηt : η ≤ t / 2)
    (hu : 0 ≤ u) : spProfP lam t u - spCapH lam t η u ≤ 2 * η * spEll2D lam t := by
  have hD0 : 0 ≤ spEll2D lam t := sp_ell2D_nonneg hlam ht.le
  have hF0 : ell2 lam 0 - spCapH lam t η 0 = 0 := by
    rw [sp_capH_zero, sp_ell2_zero]; ring
  have hLM : ∀ x, 0 ≤ x → x < t → spEll2D lam x - spCapG lam t η x ≤ spEll2D lam t := by
    intro x hx0 hxt
    have h1 := sp_capG_nonneg (t := t) hlam hη x
    have h2 := sp_ell2D_monoOn hlam (Set.mem_Ici.2 hx0) (Set.mem_Ici.2 ht.le) hxt.le
    linarith
  have hmain : ∀ v, 0 ≤ v → v ≤ t →
      ell2 lam v - spCapH lam t η v ≤ 2 * η * spEll2D lam t := by
    intro v hv hvt
    rcases le_or_gt v η with h1 | h1
    · have := spdef_step (lam := lam) (t := t) (η := η) (C := spEll2D lam t) hv
        (fun x hx0 hx1 => hLM x hx0.le (by linarith))
      rw [hF0] at this
      nlinarith [mul_nonneg hD0 hη.le, mul_nonneg hD0 (by linarith : 0 ≤ η - v)]
    have hA := spdef_step (lam := lam) (t := t) (η := η) (C := spEll2D lam t) (a := 0) (b := η) hη.le
      (fun x hx0 hx1 => hLM x hx0.le (by linarith))
    rw [hF0] at hA
    have hB := spdef_step (lam := lam) (t := t) (η := η) (C := 0) (a := η) (b := min v (t - η))
      (le_min h1.le (by linarith))
      (fun x hx0 hx1 => by
        have := lt_of_lt_of_le hx1 (min_le_right _ _)
        rw [sp_capG_eq_inner hη hx0.le this.le]; simp)
    rcases le_or_gt v (t - η) with h2 | h2
    · rw [min_eq_left h2] at hB
      nlinarith [mul_nonneg hD0 hη.le]
    · rw [min_eq_right h2.le] at hB
      have hC := spdef_step (lam := lam) (t := t) (η := η) (C := spEll2D lam t) (a := t - η) (b := v) h2.le
        (fun x hx0 hx1 => hLM x (by linarith) (by linarith))
      nlinarith [mul_nonneg hD0 hη.le, mul_nonneg hD0 (by linarith : 0 ≤ t - v)]
  rcases le_or_gt u t with h | h
  · have : spProfP lam t u = ell2 lam u := by unfold spProfP; rw [min_eq_left h]
    rw [this]; exact hmain u hu h
  · have e1 : spProfP lam t u = ell2 lam t := by unfold spProfP; rw [min_eq_right h.le]
    have e2 : spCapH lam t η u = spCapH lam t η t := by
      rw [sp_capH_of_ge ht hη h.le, sp_capH_of_ge ht hη le_rfl]
    rw [e1, e2]; exact hmain t ht.le le_rfl

end GwPaper.Sp
