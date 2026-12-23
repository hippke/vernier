-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# The single-label likelihood ratio (package `LikelihoodRatio`)

For `p(X) = ∏ᵢ (1 + μ₀ᵢ Xᵢ)`: `F(y) = ∏ᵢ (1 + μ₀ᵢ yᵢ)`, `σ² = ∏ᵢ (1 + μ₀ᵢ²) - 1 ∈ [‖μ₀‖², e^{‖μ₀‖²} - 1]`,
and the elementary bound `∏ (1 + xᵢ) ≥ exp(∑ xᵢ - ∑ xᵢ²)` for `|xᵢ| ≤ 1/2`.

Source: LOWER.md sect. 1.2, Prop. 1.1 (first lines of the proof).

Proof plan.
1. `mlExt_lrFun`: `prodLaw y x * lrFun μ₀ x = ∏ᵢ ((1 + yᵢ sᵢ)(1 + μ₀ᵢ sᵢ)/2)`; the sum over `x : ι → Bool`
   of a product of one-coordinate factors is the product of the sums (`Finset.prod_univ_sum` /
   `Fintype.prod_sum` for pi types, or `Finset.prod_sum`); each factor is
   `((1 + yᵢ)(1 + μ₀ᵢ) + (1 - yᵢ)(1 - μ₀ᵢ))/2 = 1 + μ₀ᵢ yᵢ`.
2. `nullVar_lrFun`: same computation with `lrFun²`: factor `((1+μ₀ᵢ)² + (1-μ₀ᵢ)²)/2 = 1 + μ₀ᵢ²`;
   `E₀ lrFun = 1`.
3. Upper bound: `1 + t ≤ exp t` (`Real.add_one_le_exp`), `Finset.prod_le_prod`, `Real.exp_sum`.
   Lower bound: `∏ (1 + aᵢ) ≥ 1 + ∑ aᵢ` for `aᵢ ≥ 0` (induction, `Finset.prod_insert`).
4. `prod_one_add_ge_exp`: `Real.log (1 + x) ≥ x - x²` for `|x| ≤ 1/2` (from `Real.abs_log_sub_add_sum_range_le`
   or `Real.add_pow_le_pow_mul_pow_of_sq_le_sq`-free route: `Real.log_le_sub_one_of_pos` applied to
   `1/(1+x)` gives `log(1+x) ≥ 1 - 1/(1+x) = x/(1+x) ≥ x - x²` for `x ≥ -1/2`), then
   `Real.exp_log`, `Real.exp_sum`, `Finset.prod_le_prod`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum over the cube of a product of one-coordinate factors is the product of the coordinate sums. -/
private lemma sum_cube_prod (g : ι → Bool → ℝ) :
    ∑ x : ι → Bool, ∏ i, g i (x i) = ∏ i, ∑ b : Bool, g i b :=
  (Fintype.prod_sum g).symm

/-- One coordinate of the multilinear extension: `∑_b (1 + y sgn b)/2 · (1 + μ sgn b) = 1 + μ y`. -/
private lemma coord_mlExt (μ y : ℝ) :
    ∑ b : Bool, (1 + y * sgn b) / 2 * (1 + μ * sgn b) = 1 + μ * y := by
  rw [Fintype.sum_bool]
  simp [sgn]
  ring

/-- Multilinear extension of the single-label likelihood ratio: `F(y) = ∏ᵢ (1 + μ₀ᵢ yᵢ)`. -/
theorem mlExt_lrFun (μ0 y : ι → ℝ) : mlExt (lrFun μ0) y = ∏ i, (1 + μ0 i * y i) := by
  have h : ∀ x : ι → Bool, prodLaw y x * lrFun μ0 x =
      ∏ i, ((1 + y i * sgn (x i)) / 2 * (1 + μ0 i * sgn (x i))) := by
    intro x
    unfold prodLaw lrFun
    rw [Finset.prod_mul_distrib]
  unfold mlExt GwExponent.Streaming.expect
  rw [Finset.sum_congr rfl fun x _ => h x]
  refine (sum_cube_prod (fun i b => (1 + y i * sgn b) / 2 * (1 + μ0 i * sgn b))).trans ?_
  exact Finset.prod_congr rfl fun i _ => coord_mlExt (μ0 i) (y i)

/-- The likelihood ratio has mean `1` under the fair law. -/
private lemma expect_null_lrFun (μ0 : ι → ℝ) : GwExponent.Streaming.expect nullLaw (lrFun μ0) = 1 := by
  have h : mlExt (lrFun μ0) (fun _ => (0 : ℝ)) = 1 := by
    rw [mlExt_lrFun]
    simp
  exact h

/-- Second moment of the likelihood ratio under the fair law: `E₀ lrFun² = ∏ (1 + μ₀ᵢ²)`. -/
private lemma expect_null_lrFun_sq (μ0 : ι → ℝ) :
    GwExponent.Streaming.expect nullLaw (fun x => lrFun μ0 x ^ 2) = ∏ i, (1 + μ0 i ^ 2) := by
  have h : ∀ x : ι → Bool, nullLaw x * lrFun μ0 x ^ 2 =
      ∏ i, ((1 + μ0 i * sgn (x i)) ^ 2 / 2) := by
    intro x
    unfold nullLaw prodLaw lrFun
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [zero_mul]
    ring
  unfold GwExponent.Streaming.expect
  rw [Finset.sum_congr rfl fun x _ => h x]
  refine (sum_cube_prod (fun i b => (1 + μ0 i * sgn b) ^ 2 / 2)).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [sgn]
  ring

/-- Null variance of the likelihood ratio: `σ² = ∏ (1 + μ₀ᵢ²) - 1`. -/
theorem nullVar_lrFun (μ0 : ι → ℝ) : nullVar (lrFun μ0) = ∏ i, (1 + μ0 i ^ 2) - 1 := by
  unfold nullVar
  rw [expect_null_lrFun_sq, expect_null_lrFun]
  ring

/-- Upper bound `σ² ≤ e^{‖μ₀‖²} - 1`, from `1 + t ≤ eᵗ` coordinatewise. -/
theorem nullVar_lrFun_le (μ0 : ι → ℝ) : nullVar (lrFun μ0) ≤ Real.exp (∑ i, μ0 i ^ 2) - 1 := by
  rw [nullVar_lrFun, Real.exp_sum]
  have h : ∏ i, (1 + μ0 i ^ 2) ≤ ∏ i, Real.exp (μ0 i ^ 2) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => by linarith [Real.add_one_le_exp (μ0 i ^ 2)])
  linarith

/-- `1 + ∑ aᵢ ≤ ∏ (1 + aᵢ)` for nonnegative `aᵢ` (induction on the finset). -/
private lemma one_add_sum_le_prod_one_add (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [mul_nonneg (by linarith [ha j] : (0 : ℝ) ≤ 1 + a j) (sub_nonneg.mpr ih),
      mul_nonneg h1 (ha j)]

/-- Lower bound `∑ μ₀ᵢ² ≤ σ²`, from `1 + ∑ aᵢ ≤ ∏ (1 + aᵢ)`. -/
theorem nullVar_lrFun_ge (μ0 : ι → ℝ) : ∑ i, μ0 i ^ 2 ≤ nullVar (lrFun μ0) := by
  rw [nullVar_lrFun]
  have h : 1 + ∑ i, μ0 i ^ 2 ≤ ∏ i, (1 + μ0 i ^ 2) :=
    one_add_sum_le_prod_one_add univ (fun i => μ0 i ^ 2) (fun i => sq_nonneg _)
  linarith

/-- Scalar step: `exp (t - t²) ≤ 1 + t` for `|t| ≤ 1/2`. For `t ≥ 0` this follows from
`exp(-s) ≥ 1 - s` and `(1 + t)(1 - s) = 1 + t³`; for `t ≤ 0` from `exp a ≥ 1 + a + a²/2`, `a = -t + t²`. -/
private lemma exp_sub_sq_le_one_add (t : ℝ) (ht : |t| ≤ 1 / 2) :
    Real.exp (t - t ^ 2) ≤ 1 + t := by
  have hlo : -(1 / 2) ≤ t := (abs_le.mp ht).1
  have hhi : t ≤ 1 / 2 := (abs_le.mp ht).2
  rcases le_total 0 t with h0 | h0
  · have hs : 0 < 1 - (t - t ^ 2) := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hkey : Real.exp (t - t ^ 2) * (1 - (t - t ^ 2)) ≤ 1 := by
      have h1 := Real.add_one_le_exp (-(t - t ^ 2))
      have h2 : Real.exp (t - t ^ 2) * Real.exp (-(t - t ^ 2)) = 1 := by
        rw [← Real.exp_add]
        simp
      have h3 := Real.exp_pos (t - t ^ 2)
      nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
    have h4 : (1 + t) * (1 - (t - t ^ 2)) = 1 + t ^ 3 := by ring
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_lt_mul_of_pos_right hc hs, pow_nonneg h0 3]
  · have ha : 0 ≤ -t + t ^ 2 := by nlinarith [sq_nonneg t]
    have hu2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hu3 : -(1 / 8) ≤ t ^ 3 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t + 1 / 2)
        (add_nonneg (sq_nonneg (t - 1 / 4)) (by norm_num : (0 : ℝ) ≤ 3 / 16))]
    have hpoly : 0 ≤ 1 + t - t ^ 2 + t ^ 3 := by linarith
    have hq1 : 1 ≤ (1 + (-t + t ^ 2) + (-t + t ^ 2) ^ 2 / 2) * (1 + t) := by
      nlinarith [mul_nonneg (sq_nonneg t) hpoly]
    have hE : 1 + (-t + t ^ 2) + (-t + t ^ 2) ^ 2 / 2 ≤ Real.exp (-t + t ^ 2) :=
      Real.quadratic_le_exp_of_nonneg ha
    have hEF : Real.exp (-t + t ^ 2) * Real.exp (-(-t + t ^ 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hF : 0 < Real.exp (-(-t + t ^ 2)) := Real.exp_pos _
    have hE1 : 1 ≤ Real.exp (-t + t ^ 2) * (1 + t) :=
      le_trans hq1 (mul_le_mul_of_nonneg_right hE (by linarith))
    have h5 : Real.exp (-(-t + t ^ 2)) * (Real.exp (-t + t ^ 2) * (1 + t)) = 1 + t := by
      linear_combination (1 + t) * hEF
    have hrw : t - t ^ 2 = -(-t + t ^ 2) := by ring
    rw [hrw]
    linarith [mul_le_mul_of_nonneg_left hE1 hF.le]

/-- Product bound `exp(∑ xᵢ - ∑ xᵢ²) ≤ ∏ (1 + xᵢ)` for `|xᵢ| ≤ 1/2`, coordinatewise from
`exp_sub_sq_le_one_add`. -/
theorem prod_one_add_ge_exp (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1 / 2) :
    Real.exp (∑ i, x i - ∑ i, x i ^ 2) ≤ ∏ i, (1 + x i) := by
  rw [← Finset.sum_sub_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
    fun i _ => exp_sub_sq_le_one_add (x i) (hx i)

end GwExponent.Algebra
