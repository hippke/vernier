-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdNorm: `‖cdG y‖ ≤ 1`, continuity of `cdG` (package)

Plan.
* `cd_norm_G_le_one`: `‖½ ∫_{-1}^{1} e^{iφ}‖ ≤ ½ ∫_{-1}^{1} ‖e^{iφ}‖ = ½ · 2 = 1`:
  `intervalIntegral.norm_integral_le_of_norm_le_const` (bound `1`, `Complex.norm_exp_ofReal_mul_I`;
  rewrite `Complex.I * ↑x = ↑x * Complex.I` by `mul_comm`), then `norm_mul`, `norm_div`, `norm_one`.
* `cd_continuous_G`: `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous` (or
  `continuous_parametric_intervalIntegral_of_continuous'`) with the jointly continuous integrand
  `(y, s) ↦ exp(I * (y 0 * s + y 1 * s^2 + y 2 * s^3))` (`fun_prop`/`continuity`), times a constant.
* `cd_measurable_nnnorm_G`: from continuity (`Continuous.measurable`, `.nnnorm`, `ENNReal.continuous_coe`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_norm_G_le_one (y : Θ) : ‖cdG y‖ ≤ 1 := by
  unfold cdG
  have hn : ∀ s : ℝ, ‖Complex.exp (Complex.I * (cdPhi y s : ℂ))‖ ≤ 1 := fun s => by
    rw [mul_comm]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 : ℝ)) (b := 1) (C := 1)
    (f := fun s : ℝ => Complex.exp (Complex.I * (cdPhi y s : ℂ))) (fun s _ => hn s)
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one]
    norm_num
  rw [norm_mul, h2]
  norm_num at hI
  nlinarith [norm_nonneg (∫ s in (-1 : ℝ)..1, Complex.exp (Complex.I * (cdPhi y s : ℂ)))]

theorem cd_continuous_G : Continuous cdG := by
  unfold cdG
  apply Continuous.mul continuous_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
  unfold Function.uncurry cdPhi
  fun_prop

theorem cd_measurable_pow_G (k : ℕ) : Measurable fun y : Θ => (‖cdG y‖₊ : ℝ≥0∞) ^ k := by
  have hc : Continuous fun y : Θ => (‖cdG y‖₊ : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (continuous_nnNorm.comp cd_continuous_G)
  exact hc.measurable.pow_const k

end GwPaper.Cr
