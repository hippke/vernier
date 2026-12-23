-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDensBasic

/-!
# Chi-square of product densities factorises (package `YoChiProd`, part Yo)

Statement. `∫ Q²/P dN(0, I) = ∏ⱼ ∫ qⱼ(t)²/pⱼ(t) dN(0,1)` with `pⱼ(t) = 1 + μⱼ clip(t)`, `qⱼ(t) = exp(μⱼ t - μⱼ²/2)`
(ONE_BIT.md: "KL ... adds over coordinates"; here `1 + χ²` multiplies over coordinates).

Proof plan. `integral_congr_ae (ae_of_all _ (yo_ratio_prod L μ))`, then `unfold gNull` and
`MeasureTheory.integral_fintype_prod_eq_prod (fun j t => exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t))`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem yo_chi_prod {ι : Type*} [Fintype ι] (L : ℝ) (μ : ι → ℝ) :
    ∫ y, gDens μ y ^ 2 / simDens L μ y ∂(gNull ι) =
      ∏ j, ∫ t, Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t) ∂(gaussianReal 0 1) := by
  rw [integral_congr_ae (ae_of_all _ (yo_ratio_prod L μ))]
  unfold gNull
  exact integral_fintype_prod_eq_prod
    (fun j t => Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t))

end GwExponent.Algebra
