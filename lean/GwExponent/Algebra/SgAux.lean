-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Sg (sub-Gaussian bound for biased signs), package 1: elementary facts on `D(u) = cosh u + μ sinh u`

Source: `G2PREC.md, sect. 2, Lemma H (biased Hoeffding) and its direct proof.

Statements.
* `sg_D_pos`: for `|μ| ≤ 1`, `0 < cosh u + μ * sinh u`.
* `sg_D_sq_sub`: `(cosh u + μ sinh u)^2 - (sinh u + μ cosh u)^2 = 1 - μ^2` (all real `μ`).

Proof plan.
* `sg_D_pos`: `cosh u = (exp u + exp (-u))/2`, `sinh u = (exp u - exp (-u))/2` (`Real.cosh_eq`, `Real.sinh_eq`).
  So `D = ((1+μ)/2) exp u + ((1-μ)/2) exp (-u)`. From `|μ| ≤ 1` (`abs_le.mp`) get `0 ≤ 1+μ`, `0 ≤ 1-μ`, and
  `(1+μ)+(1-μ) = 2`, so one of them is `≥ 1`; with `exp_pos` both terms are `≥ 0` and their sum is `> 0`.
  Concretely: `rw [Real.cosh_eq, Real.sinh_eq]`, then `nlinarith [Real.exp_pos u, Real.exp_pos (-u), mul_nonneg h1 (Real.exp_pos u).le,
  mul_nonneg h2 (Real.exp_pos (-u)).le]` with `h1 : 0 ≤ 1 + μ`, `h2 : 0 ≤ 1 - μ`; if nlinarith fails, case split `0 ≤ μ` / `μ < 0`
  and bound the term with coefficient `≥ 1/2` from below by `exp _ / 2 > 0`.
* `sg_D_sq_sub`: expand; uses `Real.cosh_sq_sub_sinh_sq u : cosh u ^ 2 - sinh u ^ 2 = 1`
  (Mathlib name `Real.cosh_sq_sub_sinh_sq`); `linear_combination (1 - μ ^ 2) * Real.cosh_sq_sub_sinh_sq u`.
-/

namespace GwExponent.Algebra

/-- For `|μ| ≤ 1`, `cosh u + μ sinh u = ((1+μ) e^u + (1-μ) e^{-u}) / 2` is strictly positive:
both coefficients `1 ± μ` are nonnegative and they sum to `2`, so the smaller exponential is
weighted by a positive total. -/
theorem sg_D_pos (μ u : ℝ) (hμ : |μ| ≤ 1) : 0 < Real.cosh u + μ * Real.sinh u := by
  obtain ⟨h1, h2⟩ := abs_le.mp hμ
  rw [Real.cosh_eq, Real.sinh_eq]
  have hu := Real.exp_pos u
  have hv := Real.exp_pos (-u)
  have ha : 0 ≤ (1 + μ) * Real.exp u := mul_nonneg (by linarith) hu.le
  have hb : 0 ≤ (1 - μ) * Real.exp (-u) := mul_nonneg (by linarith) hv.le
  rcases le_total (Real.exp u) (Real.exp (-u)) with h | h
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + μ) (sub_nonneg.mpr h),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - μ) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + μ) (sub_nonneg.mpr h),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - μ) (sub_nonneg.mpr h)]

/-- Lorentzian identity: `(cosh u + μ sinh u)^2 - (sinh u + μ cosh u)^2 = (1 - μ^2)(cosh^2 u - sinh^2 u)`,
which equals `1 - μ^2` by `cosh^2 - sinh^2 = 1`. -/
theorem sg_D_sq_sub (μ u : ℝ) :
    (Real.cosh u + μ * Real.sinh u) ^ 2 - (Real.sinh u + μ * Real.cosh u) ^ 2 = 1 - μ ^ 2 := by
  linear_combination (1 - μ ^ 2) * Real.cosh_sq_sub_sinh_sq u

end GwExponent.Algebra
