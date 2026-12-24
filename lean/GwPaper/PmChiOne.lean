-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmGaussMom

/-!
# PmChiOne: mean and variance of `(x + a)²`, `x ~ N(0,1)`

`E (x+a)² = 1 + a²`, `Var (x+a)² = 2 + 4a²`, and `(x+a)²` is in `L²`.

Proof plan:
* `memLp_sq_shift`: `(x+a)²` is a polynomial; `MemLp` of polynomials from `PmGaussMom.gauss_integrable_pow` (square of `(x+a)²`
  is a degree-4 polynomial; `memLp_two_iff_integrable_sq` with measurability `by fun_prop`), or `MemLp.add`, `MemLp.const_mul` of
  `x^k` (from `memLp_id_gaussianReal`).
* `integral_sq_shift`: expand `(x+a)² = x² + 2a x + a²`; `integral_add`, `integral_const_mul`, `integral_const`
  (probability measure: `measure_univ`, `smul_eq_mul`), moments 1 and 2.
* `variance_sq_shift`: `variance_def'` (`Var Y = E Y² - (E Y)²`, needs `MemLp Y 2`); `E (x+a)⁴ = 3 + 6a² + a⁴` by expanding
  `(x+a)⁴ = x⁴ + 4a x³ + 6a² x² + 4a³ x + a⁴` and moments 1-4; `(3 + 6a² + a⁴) - (1 + a²)² = 2 + 4a²`, `ring`.

Helper lemmas: `private` or prefix `pmChi1_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private lemma pmChi1_int4 (a : ℝ) :
    Integrable (fun x : ℝ => x ^ 4 + 4 * a * x ^ 3 + 6 * a ^ 2 * x ^ 2 + 4 * a ^ 3 * x + a ^ 4)
      (gaussianReal 0 1) := by
  have h1 := gauss_integrable_pow 1
  have h2 := gauss_integrable_pow 2
  have h3 := gauss_integrable_pow 3
  have h4 := gauss_integrable_pow 4
  simp only [pow_one] at h1
  exact ((((h4.add (h3.const_mul (4 * a))).add (h2.const_mul (6 * a ^ 2))).add
    (h1.const_mul (4 * a ^ 3))).add (integrable_const (a ^ 4)))

theorem memLp_sq_shift (a : ℝ) : MemLp (fun x : ℝ => (x + a) ^ 2) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (pmChi1_int4 a).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

theorem integral_sq_shift (a : ℝ) : ∫ x, (x + a) ^ 2 ∂(gaussianReal 0 1) = 1 + a ^ 2 := by
  have h1 := gauss_integrable_pow 1
  have h2 := gauss_integrable_pow 2
  simp only [pow_one] at h1
  have : (fun x : ℝ => (x + a) ^ 2) = fun x => (x ^ 2 + 2 * a * x) + a ^ 2 := by
    funext x; ring
  have hA : Integrable (fun x : ℝ => x ^ 2 + 2 * a * x) (gaussianReal 0 1) :=
    h2.add (h1.const_mul (2 * a))
  rw [this, integral_add hA (integrable_const _)]
  have hB : ∫ x, (x ^ 2 + 2 * a * x) ∂(gaussianReal 0 1) = 1 := by
    rw [integral_add h2 (h1.const_mul (2 * a)), integral_const_mul, gauss_moment2, gauss_moment1]
    simp
  rw [hB]
  simp

theorem variance_sq_shift (a : ℝ) : variance (fun x : ℝ => (x + a) ^ 2) (gaussianReal 0 1) = 2 + 4 * a ^ 2 := by
  rw [variance_eq_sub (memLp_sq_shift a)]
  have h1 := gauss_integrable_pow 1
  have h2 := gauss_integrable_pow 2
  have h3 := gauss_integrable_pow 3
  have h4 := gauss_integrable_pow 4
  simp only [pow_one] at h1
  have e : (fun x : ℝ => ((x + a) ^ 2) ^ 2) =
      fun x => x ^ 4 + 4 * a * x ^ 3 + 6 * a ^ 2 * x ^ 2 + 4 * a ^ 3 * x + a ^ 4 := by
    funext x; ring
  have hA : Integrable (fun x : ℝ => x ^ 4 + 4 * a * x ^ 3) (gaussianReal 0 1) :=
    h4.add (h3.const_mul (4 * a))
  have hB : Integrable (fun x : ℝ => x ^ 4 + 4 * a * x ^ 3 + 6 * a ^ 2 * x ^ 2) (gaussianReal 0 1) :=
    hA.add (h2.const_mul (6 * a ^ 2))
  have hC : Integrable (fun x : ℝ => x ^ 4 + 4 * a * x ^ 3 + 6 * a ^ 2 * x ^ 2 + 4 * a ^ 3 * x)
      (gaussianReal 0 1) := hB.add (h1.const_mul (4 * a ^ 3))
  have hI : ∫ x, (x ^ 4 + 4 * a * x ^ 3 + 6 * a ^ 2 * x ^ 2 + 4 * a ^ 3 * x + a ^ 4) ∂(gaussianReal 0 1)
      = 3 + 6 * a ^ 2 + a ^ 4 := by
    rw [integral_add hC (integrable_const _), integral_add hB (h1.const_mul (4 * a ^ 3)),
      integral_add hA (h2.const_mul (6 * a ^ 2)), integral_add h4 (h3.const_mul (4 * a)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      gauss_moment4, gauss_moment3, gauss_moment2, gauss_moment1]
    simp
  simp only [Pi.pow_apply]
  rw [e, hI, integral_sq_shift]
  ring

end GwPaper.Pm
