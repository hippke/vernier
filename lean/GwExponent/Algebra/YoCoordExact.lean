-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoGaussDens

/-!
# The unclipped first Hermite term (package `YoCoordExact`, part Yo)

Statement. For every `μ`, under `γ = N(0,1)`: `∫ (1 + μt - exp(μt - μ²/2))² dγ = e^{μ²} - 1 - μ²`.
Source: ONE_BIT.md ("This compares the first Hermite term exactly").

Proof plan. Expand `(1 + μt - q)² = 1 + 2μt + μ²t² - 2q - 2μ t q + q²` (`ring`), integrate term by term
(`integral_add`, `integral_sub`, `integral_mul_left`, integrability from `yo_integrable_id`, `yo_integrable_sq`,
`yo_integrable_exp`, `yo_integrable_id_exp`, `integrable_const`; write `q = exp(μ t + (-(μ²/2)))` to match):
`1 + 0 + μ² - 2 - 2μ·μ + e^{μ²}` by `integral_const` (`measure_univ`), `yo_gauss_int_y`, `yo_gauss_int_y_sq`,
`yo_gauss_int_q`, `yo_gauss_int_y_q`, `yo_gauss_int_q_sq`; `ring`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The six pieces of the expanded square, as integrable functions on `γ`. -/
private lemma yo_coord_integrable_q (μ : ℝ) :
    Integrable (fun t => Real.exp (μ * t - μ ^ 2 / 2)) (gaussianReal 0 1) := by
  simpa [sub_eq_add_neg] using yo_integrable_exp μ (-(μ ^ 2 / 2))

private lemma yo_coord_integrable_tq (μ : ℝ) :
    Integrable (fun t => t * Real.exp (μ * t - μ ^ 2 / 2)) (gaussianReal 0 1) := by
  simpa [sub_eq_add_neg] using yo_integrable_id_exp μ (-(μ ^ 2 / 2))

private lemma yo_coord_integrable_q_sq (μ : ℝ) :
    Integrable (fun t => Real.exp (μ * t - μ ^ 2 / 2) ^ 2) (gaussianReal 0 1) := by
  have h := yo_integrable_exp (2 * μ) (-(μ ^ 2))
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The expansion of the square into the six integrable pieces. -/
private lemma yo_coord_expand (μ t : ℝ) :
    (1 + μ * t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 =
      1 + 2 * μ * t + μ ^ 2 * t ^ 2 - 2 * Real.exp (μ * t - μ ^ 2 / 2)
        - 2 * μ * (t * Real.exp (μ * t - μ ^ 2 / 2)) + Real.exp (μ * t - μ ^ 2 / 2) ^ 2 := by
  ring

theorem yo_coord_main_integrable (μ : ℝ) :
    Integrable (fun t => (1 + μ * t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2) (gaussianReal 0 1) := by
  simp only [yo_coord_expand]
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const _
  exact ((((h1.add (yo_integrable_id.const_mul (2 * μ))).add (yo_integrable_sq.const_mul (μ ^ 2))).sub
    ((yo_coord_integrable_q μ).const_mul 2)).sub ((yo_coord_integrable_tq μ).const_mul (2 * μ))).add
    (yo_coord_integrable_q_sq μ)

theorem yo_coord_main_exact (μ : ℝ) :
    ∫ t, (1 + μ * t - Real.exp (μ * t - μ ^ 2 / 2)) ^ 2 ∂(gaussianReal 0 1) =
      Real.exp (μ ^ 2) - 1 - μ ^ 2 := by
  simp only [yo_coord_expand]
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const _
  have i2 := yo_integrable_id.const_mul (2 * μ)
  have i3 := yo_integrable_sq.const_mul (μ ^ 2)
  have i4 := (yo_coord_integrable_q μ).const_mul 2
  have i5 := (yo_coord_integrable_tq μ).const_mul (2 * μ)
  have i6 := yo_coord_integrable_q_sq μ
  have j1 : Integrable (fun t : ℝ => 1 + 2 * μ * t) (gaussianReal 0 1) := h1.add i2
  have j2 : Integrable (fun t : ℝ => 1 + 2 * μ * t + μ ^ 2 * t ^ 2) (gaussianReal 0 1) := j1.add i3
  have j3 : Integrable (fun t : ℝ => 1 + 2 * μ * t + μ ^ 2 * t ^ 2 - 2 * Real.exp (μ * t - μ ^ 2 / 2))
      (gaussianReal 0 1) := j2.sub i4
  have j4 : Integrable (fun t : ℝ => 1 + 2 * μ * t + μ ^ 2 * t ^ 2 - 2 * Real.exp (μ * t - μ ^ 2 / 2)
      - 2 * μ * (t * Real.exp (μ * t - μ ^ 2 / 2))) (gaussianReal 0 1) := j3.sub i5
  rw [integral_add j4 i6, integral_sub j3 i5, integral_sub j2 i4, integral_add j1 i3,
    integral_add h1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, yo_gauss_int_y, yo_gauss_int_y_sq,
    yo_gauss_int_q, yo_gauss_int_y_q, yo_gauss_int_q_sq]
  ring

end GwExponent.Algebra
