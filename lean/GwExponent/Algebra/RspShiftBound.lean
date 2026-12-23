-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspDefs
import GwExponent.Algebra.WchBound

/-!
# Pointwise chi-square bound at an arbitrary real point (package `RspShiftBound`)

Source: `RESPFORM.md` sect. 2.3, Thm E (a), cube-side proof (see the design report:
the notes use a Gaussian detour; on the cube the bound is the multilinear chi-square bound at the projected point).
For every cube function `f` and every REAL `y`:
  `(F(y) - F(0))² ≤ (∏ᵢ (1 + yᵢ²) - 1) Var₀ f ≤ (exp(∑ᵢ yᵢ²) - 1) Var₀ f`.

Proof plan.
* `rsp_chi2_point`: `wch_window_chi2 y (W := univ) hW` with `hW : DepOn univ f`
  (`fun x x' h => congrArg f (funext fun i => h i (Finset.mem_univ i))`); the product over `univ` is `∏ i, …` (definitional).
* `rsp_prod_le_exp`: `Real.exp_sum` turns the right side into `∏ i, Real.exp (y i ^ 2)`; `Finset.prod_le_prod`
  (factors `0 ≤ 1 + y i ^ 2` by `positivity`, and `1 + y i ^ 2 ≤ exp (y i ^ 2)` from `Real.add_one_le_exp` + `add_comm`).
* `rsp_chi2_exp`: `rsp_chi2_point`, then `mul_le_mul_of_nonneg_right` with `rsp_prod_le_exp` (minus 1) and `nullVar_nonneg`.
* `rsp_shift_zero_of_nullVar`: `rsp_chi2_point (μ θ)` with `nullVar f = 0` gives `shift² ≤ 0`; `pow_eq_zero_iff`/`nlinarith [sq_nonneg]`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Pointwise chi-square bound at a real point: the window bound with `W = univ` (the whole cube). -/
theorem rsp_chi2_point (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ (∏ i, (1 + y i ^ 2) - 1) * nullVar f := by
  have hW : DepOn univ f := fun x x' h => congrArg f (funext fun i => h i (Finset.mem_univ i))
  exact wch_window_chi2 y (W := univ) hW

/-- The product `∏ᵢ (1 + yᵢ²)` is at most `exp (∑ᵢ yᵢ²)`, factor by factor. -/
theorem rsp_prod_le_exp (y : ι → ℝ) : ∏ i, (1 + y i ^ 2) ≤ Real.exp (∑ i, y i ^ 2) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  rw [add_comm]
  exact Real.add_one_le_exp (y i ^ 2)

/-- Pointwise chi-square bound with the exponential majorant `exp (∑ᵢ yᵢ²) - 1`. -/
theorem rsp_chi2_exp (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ (Real.exp (∑ i, y i ^ 2) - 1) * nullVar f := by
  have hprod := rsp_prod_le_exp y
  exact (rsp_chi2_point f y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (nullVar_nonneg f))

/-- A cube function with zero null variance has zero shift at every label. -/
theorem rsp_shift_zero_of_nullVar (μ : Θ → ι → ℝ) {f : (ι → Bool) → ℝ} (hf : nullVar f = 0) (θ : Θ) :
    shift μ f θ = 0 := by
  have h := rsp_chi2_point f (μ θ)
  rw [hf, mul_zero] at h
  unfold shift
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))

end GwExponent.Algebra
