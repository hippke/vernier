-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgMeasDeriv: measurability of derivatives of random fields (generic)

For `u : Θ → Ω → F` (`F` a finite-dimensional real normed space, e.g. `ℝ`) with measurable `u θ`:
* `cg_measurable_fderiv_apply`: if every path `u · ω` is differentiable, then `ω ↦ fderiv (u · ω) θ a` is measurable.
* `cg_measurable_uncurry`: if every path is continuous, `(ω, θ) ↦ u θ ω` is jointly measurable (Carathéodory).

## Proof plan
* `cg_measurable_fderiv_apply`: `HasFDerivAt.lim` (Mathlib/Analysis/Calculus/FDeriv/Basic.lean) with `c n = (n : ℝ) + 1`
  (`‖c n‖ → ∞`: `tendsto_natCast_atTop_atTop` + `tendsto_atTop_add_const_right`, `Real.norm_of_nonneg`) gives
  `Tendsto (fun n => c n • (u (θ + (c n)⁻¹ • a) ω - u θ ω)) atTop (𝓝 (fderiv (u · ω) θ a))` for every `ω`; each term is
  measurable in `ω` (`(hmeas _).sub (hmeas _)`, `.const_smul`); conclude with `measurable_of_tendsto_metrizable`
  (`tendsto_pi_nhds.mpr`).
* `cg_measurable_uncurry`: `measurable_uncurry_of_continuous_of_measurable` (Mathlib/MeasureTheory/Function/StronglyMeasurable/
  Basic.lean) gives `Measurable (Function.uncurry u)` on `Θ × Ω`; compose with `measurable_swap`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cg_measurable_fderiv_apply {Ω : Type*} [MeasurableSpace Ω] {u : Θ → Ω → ℝ}
    (hmeas : ∀ θ, Measurable (u θ)) (hdiff : ∀ ω, Differentiable ℝ (fun θ => u θ ω)) (θ a : Θ) :
    Measurable (fun ω => fderiv ℝ (fun θ' => u θ' ω) θ a) := by
  have hc : Tendsto (fun n : ℕ => ‖((n : ℝ) + 1)‖) atTop atTop := by
    have : (fun n : ℕ => ‖((n : ℝ) + 1)‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      exact Real.norm_of_nonneg (by positivity)
    rw [this]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) ω => ((n : ℝ) + 1) • (u (θ + (((n : ℝ) + 1))⁻¹ • a) ω - u θ ω)) ?_ ?_
  · intro n
    have h1 : Measurable (fun ω => u (θ + (((n : ℝ) + 1))⁻¹ • a) ω - u θ ω) :=
      (hmeas _).sub (hmeas _)
    exact h1.const_smul ((n : ℝ) + 1)
  · refine tendsto_pi_nhds.mpr fun ω => ?_
    exact ((hdiff ω) θ).hasFDerivAt.lim a hc

theorem cg_measurable_uncurry {Ω : Type*} [MeasurableSpace Ω] {u : Θ → Ω → ℝ}
    (hmeas : ∀ θ, Measurable (u θ)) (hcont : ∀ ω, Continuous (fun θ => u θ ω)) :
    Measurable (fun q : Ω × Θ => u q.2 q.1) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := u) hcont hmeas
  exact h.comp measurable_swap

end GwPaper.Cr
