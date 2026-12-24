-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnMom1: one-dimensional moments of the mixture factor `h_b(y) = cosh(b y) e^{-b²/2}` under `N(0,1)`

Statements (for every real `b`).
* `pn_integrable_exp_mul`: `y ↦ e^{t y}` is integrable under `N(0,1)`, and `pn_integral_exp_mul`: `∫ e^{t y} dN(0,1) = e^{t²/2}`.
* `pn_integrable_flipFactor`, `pn_integrable_flipFactor_sq`: `h_b` and `h_b²` are integrable under `N(0,1)`.
* `pn_integral_flipFactor`: `∫ h_b dN(0,1) = 1`.
* `pn_integral_flipFactor_sq`: `∫ h_b² dN(0,1) = cosh(b²)`.

Proof plan.
* `pn_integrable_exp_mul`: `ProbabilityTheory.integrable_exp_mul_gaussianReal t`.
* `pn_integral_exp_mul`: `ProbabilityTheory.mgf_fun_id_gaussianReal` (`mgf (fun x ↦ x) (gaussianReal μ v) =
  fun t ↦ rexp (μ * t + v * t ^ 2 / 2)`) and `ProbabilityTheory.mgf` unfolds to `∫ x, rexp (t * x) ∂μ`
  (`congrFun ... t`, `simp [mgf]`); `0 * t + 1 * t²/2 = t²/2` (`ring`/`simp`).
* `cosh(b y) = (e^{b y} + e^{-b y})/2` (`Real.cosh_eq`; `-(b y) = (-b) y`), so `h_b` is a linear combination of `e^{b y}` and
  `e^{(-b) y}`: integrable (`Integrable.add`, `Integrable.const_mul`, `Integrable.mul_const`), integral
  `(e^{b²/2} + e^{b²/2})/2 · e^{-b²/2} = 1` (`integral_add`, `integral_mul_const`, `integral_const_mul`, `← Real.exp_add`, `ring_nf`,
  `Real.exp_zero`).
* `h_b² = (e^{2 b y} + e^{-2 b y} + 2)/4 · e^{-b²}` (`Real.cosh_eq`, `← Real.exp_add`, `Real.exp_zero`, `ring_nf`): integrable
  (`integrable_const` for the constant term), integral `(e^{2b²} + e^{2b²} + 2)/4 · e^{-b²} = (e^{b²} + e^{-b²})/2 = cosh(b²)`
  (`(2b)²/2 = 2b²`; `Real.cosh_eq`; `← Real.exp_add`; `ring_nf`). Work with `funext` rewriting the integrand first.

Helper lemmas: `private` or prefix `pnMom1_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_integrable_exp_mul (t : ℝ) : Integrable (fun y => Real.exp (t * y)) (gaussianReal 0 1) := by
  exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t

theorem pn_integral_exp_mul (t : ℝ) : ∫ y, Real.exp (t * y) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h : mgf (fun x : ℝ => x) (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := by
    rw [mgf_fun_id_gaussianReal]
    simp
  unfold mgf at h
  simpa using h

theorem pn_integrable_flipFactor (b : ℝ) :
    Integrable (fun y => Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) (gaussianReal 0 1) := by
  have key : (fun y => Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) =
      fun y => (1 / 2) * (Real.exp (b * y) * Real.exp (-b ^ 2 / 2) + Real.exp ((-b) * y) * Real.exp (-b ^ 2 / 2)) := by
    funext y
    rw [Real.cosh_eq, neg_mul]
    ring
  rw [key]
  exact (((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b).mul_const _).add
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-b)).mul_const _)).const_mul _

theorem pn_integrable_flipFactor_sq (b : ℝ) :
    Integrable (fun y => (Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) ^ 2) (gaussianReal 0 1) := by
  have key : (fun y => (Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) ^ 2) =
      fun y => (1 / 4 * Real.exp (-b ^ 2)) * (Real.exp ((2 * b) * y) + Real.exp ((-(2 * b)) * y) + 2) := by
    funext y
    have h1 : Real.exp ((2 * b) * y) = Real.exp (b * y) * Real.exp (b * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((-(2 * b)) * y) = Real.exp (-(b * y)) * Real.exp (-(b * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (b * y) * Real.exp (-(b * y)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : Real.exp (-b ^ 2) = Real.exp (-b ^ 2 / 2) * Real.exp (-b ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, h4, Real.cosh_eq]
    linear_combination (Real.exp (-b ^ 2 / 2) * Real.exp (-b ^ 2 / 2) / 2) * h3
  rw [key]
  have hA := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * b)).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(2 * b)))
  exact (hA.add (integrable_const (2 : ℝ))).const_mul _

theorem pn_integral_flipFactor (b : ℝ) :
    ∫ y, Real.cosh (b * y) * Real.exp (-b ^ 2 / 2) ∂(gaussianReal 0 1) = 1 := by
  have key : (fun y => Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) =
      fun y => (1 / 2) * (Real.exp (b * y) * Real.exp (-b ^ 2 / 2) + Real.exp ((-b) * y) * Real.exp (-b ^ 2 / 2)) := by
    funext y
    rw [Real.cosh_eq, neg_mul]
    ring
  have hA := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) b).mul_const (Real.exp (-b ^ 2 / 2))
  have hB := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-b)).mul_const (Real.exp (-b ^ 2 / 2))
  have hF : Real.exp (b ^ 2 / 2) * Real.exp (-b ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show b ^ 2 / 2 + -b ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [key, integral_const_mul, integral_add hA hB, integral_mul_const, integral_mul_const,
    pn_integral_exp_mul b, pn_integral_exp_mul (-b), neg_sq]
  linear_combination hF

theorem pn_integral_flipFactor_sq (b : ℝ) :
    ∫ y, (Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) ^ 2 ∂(gaussianReal 0 1) = Real.cosh (b ^ 2) := by
  have key : (fun y => (Real.cosh (b * y) * Real.exp (-b ^ 2 / 2)) ^ 2) =
      fun y => (1 / 4 * Real.exp (-b ^ 2)) * (Real.exp ((2 * b) * y) + Real.exp ((-(2 * b)) * y) + 2) := by
    funext y
    have h1 : Real.exp ((2 * b) * y) = Real.exp (b * y) * Real.exp (b * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((-(2 * b)) * y) = Real.exp (-(b * y)) * Real.exp (-(b * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (b * y) * Real.exp (-(b * y)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : Real.exp (-b ^ 2) = Real.exp (-b ^ 2 / 2) * Real.exp (-b ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, h4, Real.cosh_eq]
    linear_combination (Real.exp (-b ^ 2 / 2) * Real.exp (-b ^ 2 / 2) / 2) * h3
  have hA1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * b)
  have hA2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(2 * b))
  have hK := integrable_const (μ := gaussianReal 0 1) (2 : ℝ)
  have hI : ∫ y, (Real.exp ((2 * b) * y) + Real.exp ((-(2 * b)) * y) + 2) ∂(gaussianReal 0 1)
      = Real.exp (2 * b ^ 2) + Real.exp (2 * b ^ 2) + 2 := by
    have hA : Integrable (fun y => Real.exp ((2 * b) * y) + Real.exp ((-(2 * b)) * y)) (gaussianReal 0 1) :=
      hA1.add hA2
    rw [integral_add hA hK, integral_add hA1 hA2, pn_integral_exp_mul, pn_integral_exp_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [show (2 * b) ^ 2 / 2 = 2 * b ^ 2 by ring, show (-(2 * b)) ^ 2 / 2 = 2 * b ^ 2 by ring]
  have F1 : Real.exp (2 * b ^ 2) * Real.exp (-b ^ 2) = Real.exp (b ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [key, integral_const_mul, hI, Real.cosh_eq]
  linear_combination (1 / 2 : ℝ) * F1

end GwPaper.Pm
