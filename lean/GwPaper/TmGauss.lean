-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: the two-dimensional standard Gaussian

`gauss2` is a probability measure and E exp(a g₁ + b g₂) = exp((a² + b²)/2).

Proof plan.
* instance: `Measure.prod.instIsProbabilityMeasure` (both factors are `gaussianReal`, an instance).
* `integrable_exp_gauss2`: the integrand is the product `exp(a g₁) * exp(b g₂)` (`Real.exp_add`);
  `Integrable.mul_prod` (`MeasureTheory.Integrable.prod_mul`) of the one-dimensional integrable functions
  (`ProbabilityTheory.integrable_exp_mul_of_le`-type lemmas, or `integrable_exp_mul_gaussianReal`; the mgf of a
  Gaussian is finite: `ProbabilityTheory.mgf_fun_id_gaussianReal` plus `integrable_exp_mul_of_mgf`/`
  ProbabilityTheory.integrable_exp_mul_gaussianReal` if available).
* `integral_exp_gauss2`: `MeasureTheory.integral_prod_mul` gives (∫ exp(a x) dγ)(∫ exp(b y) dγ); each factor is
  `mgf id (gaussianReal 0 1) a = exp(a²/2)` (`ProbabilityTheory.mgf_fun_id_gaussianReal`, unfold `mgf`). Combine with
  `Real.exp_add`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

instance isProbabilityMeasure_gauss2 : IsProbabilityMeasure gauss2 := by
  unfold gauss2
  infer_instance

theorem integrable_exp_gauss2 (a b : ℝ) :
    Integrable (fun g : ℝ × ℝ => Real.exp (a * g.1 + b * g.2)) gauss2 := by
  have h : (fun g : ℝ × ℝ => Real.exp (a * g.1 + b * g.2)) =
      fun g => Real.exp (a * g.1) * Real.exp (b * g.2) := by
    funext g; rw [Real.exp_add]
  rw [h]
  exact Integrable.mul_prod (integrable_exp_mul_gaussianReal a) (integrable_exp_mul_gaussianReal b)

theorem integral_exp_gauss2 (a b : ℝ) :
    ∫ g, Real.exp (a * g.1 + b * g.2) ∂gauss2 = Real.exp ((a ^ 2 + b ^ 2) / 2) := by
  have h : (fun g : ℝ × ℝ => Real.exp (a * g.1 + b * g.2)) =
      fun g => Real.exp (a * g.1) * Real.exp (b * g.2) := by
    funext g; rw [Real.exp_add]
  have hm : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    intro t
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simp only [mgf] at this
    rw [show (fun x : ℝ => Real.exp (t * x)) = fun x => Real.exp (t * x) from rfl]
    simpa [mul_comm] using this
  unfold gauss2
  rw [h]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (a * x)) (fun y : ℝ => Real.exp (b * y))]
  rw [hm a, hm b, ← Real.exp_add]
  congr 1; ring

end GwPaper.Tm
