-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# One-dimensional Gaussian facts: shift density and moments (package `YoGaussDens`, part Yo)

Statements (`γ = N(0,1) = gaussianReal 0 1`, `q_c(y) = exp(c y - c²/2)`):
* `yo_gaussianReal_eq_withDensity`: `N(c, 1) = γ.withDensity q_c`.
* `yo_integral_gaussianReal_shift`: `∫ f dN(c,1) = ∫ f q_c dγ` for every `f` (no integrability needed).
* integrability under `γ` of `exp(c y + d)`, `y`, `y²`, `y exp(c y + d)`;
* moments `∫ q_c dγ = 1`, `∫ q_c² dγ = exp(c²)`, `∫ y q_c dγ = c`, `∫ y dγ = 0`, `∫ y² dγ = 1`.
Source: ONE_BIT.md sect. "From B observations ..." (the density ratio `Q = exp(μ y - μ²/2)`).

Proof plan.
* `yo_gaussianReal_eq_withDensity`: `gaussianReal_of_var_ne_zero c one_ne_zero` and the same at `0` give
  `volume.withDensity (gaussianPDF · 1)`. Rewrite the right side with `← withDensity_mul volume
  (measurable_gaussianPDF 0 1) (hq : Measurable fun y => ENNReal.ofReal (exp (c*y - c^2/2)))` (measurability:
  `ENNReal.measurable_ofReal.comp (by fun_prop)`), then `congr 1; funext y`; `Pi.mul_apply`, `gaussianPDF`,
  `← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)`, `congr 1`; unfold `gaussianPDFReal`, push the `NNReal`
  coercion `((1 : ℝ≥0) : ℝ) = 1` (`NNReal.coe_one`), `← Real.exp_add`, `congr 1` / `ring_nf`
  (exponent identity `-(y-c)²/2 = -y²/2 + (c y - c²/2)`).
* `yo_integral_gaussianReal_shift`: rewrite with the first lemma, `integral_withDensity_eq_integral_toReal_smul`
  (density measurable, `ENNReal.ofReal_lt_top`), `ENNReal.toReal_ofReal (Real.exp_pos _).le`, `smul_eq_mul`, `mul_comm`.
* integrability: `integrable_exp_mul_gaussianReal` (Mathlib, `Real.exp (t * x)`), times the constant `exp d`
  (`Real.exp_add`, `Integrable.const_mul`); `y`, `y²`: `memLp_id_gaussianReal` with `p = 1, 2`
  (`MemLp.integrable_sq`, `memLp_one_iff_integrable`); `y exp(cy+d)`: `|y e| ≤ (y² + e²)/2` (`two_mul_le_add_sq`),
  `e² = exp(2cy + 2d)` (`← Real.exp_add`/`Real.exp_nat_mul`), `Integrable.mono'`, measurability by `fun_prop`.
* moments: `∫ q_c dγ = ∫ 1 dN(c,1) = 1` (shift lemma with `f = 1`, `measure_univ`); `q_c² = exp(c²) q_{2c}`
  (`← Real.exp_add`, `ring_nf`), so `∫ q_c² = exp(c²)` by `integral_mul_left` and the first moment at `2c`;
  `∫ y q_c dγ = ∫ y dN(c,1) = c` (`integral_id_gaussianReal`); `∫ y dγ = 0` same lemma at `0`;
  `∫ y² dγ = 1`: `variance_fun_id_gaussianReal`/`variance_def'` or `integral_id_gaussianReal` with
  `ProbabilityTheory.variance_eq_integral` (mean `0`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem yo_gaussianReal_eq_withDensity (c : ℝ) :
    gaussianReal c 1 =
      (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2))) := by
  have hq : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [gaussianReal_of_var_ne_zero c one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hq]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem yo_integral_gaussianReal_shift (c : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(gaussianReal c 1) = ∫ y, f y * Real.exp (c * y - c ^ 2 / 2) ∂(gaussianReal 0 1) := by
  have hq : Measurable fun y : ℝ => Real.exp (c * y - c ^ 2 / 2) := by fun_prop
  rw [yo_gaussianReal_eq_withDensity c]
  have := integral_withDensity_eq_integral_toReal_smul (μ := gaussianReal 0 1)
    (f := fun y => ENNReal.ofReal (Real.exp (c * y - c ^ 2 / 2)))
    (ENNReal.measurable_ofReal.comp hq)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
  refine this.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  ring

theorem yo_integrable_exp (c d : ℝ) :
    Integrable (fun y => Real.exp (c * y + d)) (gaussianReal 0 1) := by
  simp_rw [Real.exp_add]
  exact (integrable_exp_mul_gaussianReal c).mul_const _

theorem yo_integrable_id : Integrable (fun y : ℝ => y) (gaussianReal 0 1) := by
  exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

theorem yo_integrable_sq : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := by
  exact (memLp_id_gaussianReal 2).integrable_sq

theorem yo_integrable_id_exp (c d : ℝ) :
    Integrable (fun y => y * Real.exp (c * y + d)) (gaussianReal 0 1) := by
  have h2 : Integrable (fun y : ℝ => Real.exp (2 * c * y + 2 * d)) (gaussianReal 0 1) :=
    yo_integrable_exp (2 * c) (2 * d)
  refine ((yo_integrable_sq.add h2).div_const 2).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  have he : Real.exp (2 * c * y + 2 * d) = Real.exp (c * y + d) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply, he]
  nlinarith [sq_nonneg (|y| - Real.exp (c * y + d)), sq_abs y]

theorem yo_gauss_int_q (c : ℝ) :
    ∫ y, Real.exp (c * y - c ^ 2 / 2) ∂(gaussianReal 0 1) = 1 := by
  have := yo_integral_gaussianReal_shift c (fun _ => 1)
  simpa using this.symm

theorem yo_gauss_int_q_sq (c : ℝ) :
    ∫ y, Real.exp (c * y - c ^ 2 / 2) ^ 2 ∂(gaussianReal 0 1) = Real.exp (c ^ 2) := by
  have h : ∀ y : ℝ, Real.exp (c * y - c ^ 2 / 2) ^ 2
      = Real.exp (c ^ 2) * Real.exp ((2 * c) * y - (2 * c) ^ 2 / 2) := by
    intro y
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [h]
  rw [integral_const_mul, yo_gauss_int_q, mul_one]

theorem yo_gauss_int_y_q (c : ℝ) :
    ∫ y, y * Real.exp (c * y - c ^ 2 / 2) ∂(gaussianReal 0 1) = c := by
  have := yo_integral_gaussianReal_shift c (fun y => y)
  simpa using this.symm

theorem yo_gauss_int_y : ∫ y, y ∂(gaussianReal 0 1) = 0 := by
  simp

theorem yo_gauss_int_y_sq : ∫ y, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

end GwExponent.Algebra
