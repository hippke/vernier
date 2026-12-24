-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SbRamp
import GwPaper.SpEll2

/-!
# SpCapG

The derivative profile `spCapG λ t η u = clamp(u/η) clamp((t-u)/η) ℓ₂'(u)` (t > 0, η > 0).
Plan: copy of `SbCapG` with the extra left ramp. Continuity: products of `sbClamp_continuous ∘ affine` and
`sp_continuous_ell2D`. Zero for `u ≤ 0` (`sbClamp_of_nonpos`) and for `u ≥ t`. Bounds: clamps in `[0,1]`
(`SbRamp`), `ℓ₂' ≥ 0` and monotone on `[0,∞)` (`SpEll2`), so `spCapG ≤ ℓ₂'(u) ≤ ℓ₂'(t)` on `[0,t]`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_capG_continuous (lam t η : ℝ) : Continuous (spCapG lam t η) := by
  unfold spCapG
  have h1 : Continuous fun u : ℝ => sbClamp (u / η) := sbClamp_continuous.comp (by fun_prop)
  have h2 : Continuous fun u : ℝ => sbClamp ((t - u) / η) := sbClamp_continuous.comp (by fun_prop)
  exact (h1.mul h2).mul (sp_continuous_ell2D lam)

theorem sp_capG_of_nonpos {lam t η u : ℝ} (hη : 0 < η) (hu : u ≤ 0) : spCapG lam t η u = 0 := by
  unfold spCapG
  rw [sbClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hη.le)]
  simp

theorem sp_capG_of_ge {lam t η u : ℝ} (hη : 0 < η) (hu : t ≤ u) : spCapG lam t η u = 0 := by
  unfold spCapG
  rw [sbClamp_of_nonpos (z := (t - u) / η) (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
  simp

theorem sp_capG_nonneg {lam t η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (u : ℝ) : 0 ≤ spCapG lam t η u := by
  rcases le_or_gt u 0 with h | h
  · rw [sp_capG_of_nonpos hη h]
  · unfold spCapG
    exact mul_nonneg (mul_nonneg (sbClamp_nonneg _) (sbClamp_nonneg _)) (sp_ell2D_nonneg hlam h.le)

theorem sp_capG_le_D {lam t η u : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) : spCapG lam t η u ≤ spEll2D lam u := by
  unfold spCapG
  have hc : sbClamp (u / η) * sbClamp ((t - u) / η) ≤ 1 :=
    (mul_le_of_le_one_left (sbClamp_nonneg _) (sbClamp_le_one _)).trans (sbClamp_le_one _)
  exact mul_le_of_le_one_left (sp_ell2D_nonneg hlam hu) hc

theorem sp_capG_le_M {lam t η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (ht : 0 ≤ t) (u : ℝ) :
    spCapG lam t η u ≤ spEll2D lam t := by
  rcases le_total u 0 with hu | hu
  · rw [sp_capG_of_nonpos hη hu]; exact sp_ell2D_nonneg hlam ht
  rcases le_total t u with htu | htu
  · rw [sp_capG_of_ge hη htu]; exact sp_ell2D_nonneg hlam ht
  exact (sp_capG_le_D hlam hu).trans (sp_ell2D_monoOn hlam (Set.mem_Ici.2 hu) (Set.mem_Ici.2 ht) htu)

theorem sp_capG_eq_inner {lam t η u : ℝ} (hη : 0 < η) (h1 : η ≤ u) (h2 : u ≤ t - η) :
    spCapG lam t η u = spEll2D lam u := by
  unfold spCapG
  have a : sbClamp (u / η) = 1 := sbClamp_of_one_le (by rw [le_div_iff₀ hη]; linarith)
  have b : sbClamp ((t - u) / η) = 1 := sbClamp_of_one_le (by rw [le_div_iff₀ hη]; linarith)
  rw [a, b]; ring

end GwPaper.Sp
