-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpCapG

/-!
# SpCapH

The smoothed profile `spCapH λ t η u = e^{-λ/2} + ∫_0^u spCapG` is `C¹` with derivative `spCapG`.
Plan: copy of `SbCapH`: FTC `Continuous.integral_hasStrictDerivAt`; `contDiff_one_iff_deriv`; monotone on `ℝ`
(`spCapG ≥ 0`); constant on `(-∞,0]` and on `[t,∞)` (integral of `0`, `sp_capG_of_nonpos/_of_ge`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_capH_hasDerivAt (lam t η u : ℝ) : HasDerivAt (spCapH lam t η) (spCapG lam t η u) u := by
  unfold spCapH
  exact ((sp_capG_continuous lam t η).integral_hasStrictDerivAt 0 u).hasDerivAt.const_add _

theorem sp_capH_deriv (lam t η : ℝ) : deriv (spCapH lam t η) = spCapG lam t η := by
  funext u
  exact (sp_capH_hasDerivAt lam t η u).deriv

theorem sp_capH_contDiff (lam t η : ℝ) : ContDiff ℝ 1 (spCapH lam t η) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (sp_capH_hasDerivAt lam t η u).differentiableAt, ?_⟩
  rw [sp_capH_deriv]
  exact sp_capG_continuous lam t η

theorem sp_capH_zero (lam t η : ℝ) : spCapH lam t η 0 = Real.exp (-lam / 2) := by
  unfold spCapH
  rw [intervalIntegral.integral_same, add_zero]

theorem sp_capH_mono {lam t η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) : Monotone (spCapH lam t η) := by
  have hd : Differentiable ℝ (spCapH lam t η) := fun u => (sp_capH_hasDerivAt lam t η u).differentiableAt
  refine monotone_of_deriv_nonneg hd (fun u => ?_)
  rw [sp_capH_deriv]
  exact sp_capG_nonneg hlam hη u

theorem sp_capH_of_nonpos {lam t η u : ℝ} (hη : 0 < η) (hu : u ≤ 0) : spCapH lam t η u = Real.exp (-lam / 2) := by
  unfold spCapH
  have hz : ∫ v in (0 : ℝ)..u, spCapG lam t η v = ∫ v in (0 : ℝ)..u, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_ge hu] at hx
    exact sp_capG_of_nonpos hη hx.2
  rw [hz, intervalIntegral.integral_zero, add_zero]

theorem sp_capH_of_ge {lam t η u : ℝ} (ht : 0 < t) (hη : 0 < η) (hu : t ≤ u) :
    spCapH lam t η u = spCapH lam t η t := by
  unfold spCapH
  have hcont := sp_capG_continuous lam t η
  have h1 : IntervalIntegrable (spCapG lam t η) MeasureTheory.volume 0 t := hcont.intervalIntegrable _ _
  have h2 : IntervalIntegrable (spCapG lam t η) MeasureTheory.volume t u := hcont.intervalIntegrable _ _
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hz : ∫ v in t..u, spCapG lam t η v = ∫ v in t..u, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hu] at hx
    exact sp_capG_of_ge hη hx.1
  rw [← hadj, hz, intervalIntegral.integral_zero, add_zero]

theorem sp_capH_ge {lam t η : ℝ} (hlam : 0 ≤ lam) (hη : 0 < η) (u : ℝ) : Real.exp (-lam / 2) ≤ spCapH lam t η u := by
  rcases le_total u 0 with h | h
  · rw [sp_capH_of_nonpos hη h]
  · have := sp_capH_mono (t := t) hlam hη h
    rw [sp_capH_zero] at this
    exact this

theorem sp_capH_le_top {lam t η : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) (hη : 0 < η) (u : ℝ) :
    spCapH lam t η u ≤ spCapH lam t η t := by
  rcases le_total u t with h | h
  · exact sp_capH_mono hlam hη h
  · exact (sp_capH_of_ge (lam := lam) ht hη h).le

end GwPaper.Sp
