-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaParseval

/-!
# Ca: the circle inner product of the even extensions is `γ`; Parseval in final form

**Plan.**
* uses `ca_caTri_eq` (CaParseval).
* `ca_inner_gam`: split `∫_0^{2T} = ∫_0^T + ∫_T^{2T}` (`intervalIntegral.integral_add_adjacent_intervals`), the second
  half by `x ↦ 2T - x` (`intervalIntegral.integral_comp_sub_left`) equals the first, the first by `x = t + T/2`
  (`intervalIntegral.integral_comp_add_right`) is `∫_{-T/2}^{T/2} caE θ t conj (caE θ' t)`;
  `(2T)⁻¹ · 2 = T⁻¹` and `ca_gam_inner`. Integrals agree on the intervals by `intervalIntegral.integral_congr`
  (pointwise on `uIcc`).
* `ca_parseval`: `ca_parseval_circle` and `ca_inner_gam`. About 100 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caCirc_T_pos : 0 < Tspan := by unfold Tspan; norm_num

theorem ca_inner_gam (θ θ' : Θ) :
    ((2 * Tspan : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * Tspan), caGfun θ x * starRingEnd ℂ (caGfun θ' x) =
      gam (θ' - θ) := by
  have hT := caCirc_T_pos
  set h : ℝ → ℂ := fun t => caE θ t * starRingEnd ℂ (caE θ' t) with hh
  have h1 : ∫ x in (0 : ℝ)..Tspan, caGfun θ x * starRingEnd ℂ (caGfun θ' x) =
      ∫ x in (0 : ℝ)..Tspan, h (x - Tspan / 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hT.le] at hx
    simp only [caGfun, hh]
    rw [ca_caTri_eq hx.1 (by linarith [hx.2]), if_pos hx.2]
  have h2 : ∫ x in Tspan..(2 * Tspan), caGfun θ x * starRingEnd ℂ (caGfun θ' x) =
      ∫ x in Tspan..(2 * Tspan), h (3 * Tspan / 2 - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [caGfun, hh]
    rw [ca_caTri_eq (by linarith [hx.1]) hx.2]
    by_cases hxT : x ≤ Tspan
    · have : x = Tspan := le_antisymm hxT hx.1
      subst this
      rw [if_pos le_rfl]
      have : Tspan - Tspan / 2 = 3 * Tspan / 2 - Tspan := by ring
      rw [this]
    · rw [if_neg hxT]
      have : 2 * Tspan - x - Tspan / 2 = 3 * Tspan / 2 - x := by ring
      rw [this]
  have hc : Continuous h := by
    have hE : ∀ φ : Θ, Continuous (caE φ) := fun φ => by
      unfold caE phase
      fun_prop
    exact (hE θ).mul (Complex.continuous_conj.comp (hE θ'))
  have i1 : ∫ x in (0 : ℝ)..Tspan, h (x - Tspan / 2) = ∫ x in (-(Tspan / 2))..(Tspan / 2), h x := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => h x)]
    congr 1 <;> ring
  have i2 : ∫ x in Tspan..(2 * Tspan), h (3 * Tspan / 2 - x) = ∫ x in (-(Tspan / 2))..(Tspan / 2), h x := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => h x)]
    congr 1 <;> ring
  have hF : Continuous fun x => caGfun θ x * starRingEnd ℂ (caGfun θ' x) :=
    (ca_caGfun_continuous θ).mul (Complex.continuous_conj.comp (ca_caGfun_continuous θ'))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Tspan)
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    h1, h2, i1, i2, ca_gam_inner θ θ']
  push_cast
  have : (Tspan : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

theorem ca_parseval (θ θ' : Θ) :
    HasSum (fun n : ℤ => caCoef θ n * starRingEnd ℂ (caCoef θ' n)) (gam (θ' - θ)) := by
  rw [← ca_inner_gam]
  exact ca_parseval_circle θ θ'

end GwPaper.Cr
