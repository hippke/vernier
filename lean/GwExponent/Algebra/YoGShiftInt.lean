-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoGaussDens
import GwExponent.Algebra.YoPiDens
import GwExponent.Algebra.GaussEquiv

/-!
# The Gaussian alternative as a density against N(0, I) (package `YoGShiftInt`, part Yo)

Statement. For every `μ : ι → ℝ` and every `g`: `∫ g dN(μ, I) = ∫ g · gDens μ dN(0, I)`,
`gDens μ y = ∏ⱼ exp(μⱼ yⱼ - μⱼ²/2)`.

Proof plan. `gShift_eq_pi μ` (`GaussEquiv.lean`: `gShift μ = Measure.pi (fun j => gaussianReal (μ j) 1)`); rewrite each
factor with `yo_gaussianReal_eq_withDensity (μ j)` (`congr`/`funext` under `Measure.pi`, or `simp_rw`); then
`yo_integral_pi_withDensity (fun _ => gaussianReal 0 1) (fun j t => exp (μ j * t - μ j ^ 2 / 2))`
(measurable by `fun_prop`, nonneg by `Real.exp_pos`, integrable by `yo_integrable_exp (μ j) (-(μ j ^ 2 / 2))` after
`sub_eq_add_neg`); finally `unfold gDens gNull`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem yo_integral_gShift {ι : Type*} [Fintype ι] (μ : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ y, g y ∂(gShift μ) = ∫ y, g y * gDens μ y ∂(gNull ι) := by
  rw [gShift_eq_pi]
  have hpi : (fun j => gaussianReal (μ j) 1) = fun j =>
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (μ j * y - μ j ^ 2 / 2))) :=
    funext fun j => yo_gaussianReal_eq_withDensity (μ j)
  rw [hpi]
  have hint : ∀ j, Integrable (fun t : ℝ => Real.exp (μ j * t - μ j ^ 2 / 2)) (gaussianReal 0 1) := by
    intro j
    simpa [sub_eq_add_neg] using yo_integrable_exp (μ j) (-(μ j ^ 2 / 2))
  rw [yo_integral_pi_withDensity (fun _ => gaussianReal 0 1)
    (fun j t => Real.exp (μ j * t - μ j ^ 2 / 2)) (fun j => by fun_prop)
    (fun j t => (Real.exp_pos _).le) hint g]
  unfold gDens gNull
  rfl

end GwExponent.Algebra
