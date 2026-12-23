-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoSignLaw
import GwExponent.Algebra.YoSignMeanBd
import GwExponent.Algebra.YoFinTV

/-!
# Gaussian to signs: the generic error bound (package `YoGaussToSign`, part Yo)

Statement. For sign means `μ` with `|μⱼ| ≤ 1/2` and any sign-side test `f : (ι → Bool) → [0,1]`: the Gaussian test
`f ∘ signVec` (take signs, run `f`) accepts under `N(√(π/2) μ, I)` with a probability within
`yoErr2 μ = ½ √(exp(π²/108 ∑ μⱼ⁶) - 1)` of `expect (prodLaw μ) f`.
Source: ONE_BIT.md "Converse": "The sum of the individual KL errors is `O(∑ |μⱼ|⁶)`" — confirmed, with the explicit
constant `π²/108` for `χ²` (hence also for KL, since `KL ≤ log(1 + χ²) ≤ χ²`).

Proof plan.
* `yo_integral_signVec (fun j => √(π/2) μⱼ) f`: the Gaussian acceptance is `expect (prodLaw a) f`,
  `aⱼ = gSignMean(√(π/2) μⱼ)`.
* `yo_prodLaw_test_le a μ (|μⱼ| ≤ 1/2 < 1) f hf01`: `≤ ½ √(chiProd a μ - 1)`.
* `chiProd a μ ≤ ∏ⱼ (1 + π²/108 μⱼ⁶) ≤ exp(π²/108 ∑ μⱼ⁶)`: per factor `(aⱼ - μⱼ)² ≤ (π/12)² μⱼ⁶`
  (`yo_gSignMean_cubic`, `sq_abs`, `pow_le_pow_left₀`, `(|x|³)² = x⁶`), `1/(1 - μⱼ²) ≤ 4/3`, `(4/3)(π²/144) = π²/108`;
  `yo_prod_le_prod`, `yo_prod_one_add_le_exp`, `Finset.mul_sum`.
* Monotonicity (`Real.sqrt_le_sqrt`, `sub_le_sub_right`), `unfold yoErr2`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-- One factor of `chiProd`: if `|a - b| ≤ (π/12)|b|³` and `|b| ≤ ½`, then
`1 + (a - b)²/(1 - b²) ≤ exp((π²/108) b⁶)`. -/
private lemma yo_chi_factor_cubic (a b : ℝ) (hb : |b| ≤ 1 / 2) (hab : |a - b| ≤ Real.pi / 12 * |b| ^ 3) :
    1 + (a - b) ^ 2 / (1 - b ^ 2) ≤ Real.exp (Real.pi ^ 2 / 108 * b ^ 6) := by
  have hb2 : b ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp hb
    nlinarith [h.1, h.2]
  have hq : 0 < 1 - b ^ 2 := by linarith
  have hinv : 1 / (1 - b ^ 2) ≤ 4 / 3 := by
    rw [div_le_iff₀ hq]
    nlinarith
  -- (a - b)² ≤ (π/12)² b⁶, using |x|² = x² and (|b|³)² = b⁶
  have hsq : (a - b) ^ 2 ≤ (Real.pi / 12) ^ 2 * b ^ 6 := by
    have h1 : (a - b) ^ 2 ≤ (Real.pi / 12 * |b| ^ 3) ^ 2 := by
      rw [← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have h2 : (|b| ^ 3) ^ 2 = b ^ 6 := by
      have : |b| ^ 2 = b ^ 2 := sq_abs b
      calc (|b| ^ 3) ^ 2 = (|b| ^ 2) ^ 3 := by ring
        _ = b ^ 6 := by rw [this]; ring
    calc (a - b) ^ 2 ≤ (Real.pi / 12 * |b| ^ 3) ^ 2 := h1
      _ = (Real.pi / 12) ^ 2 * b ^ 6 := by rw [mul_pow, h2]
  have hfrac : (a - b) ^ 2 / (1 - b ^ 2) ≤ Real.pi ^ 2 / 108 * b ^ 6 := by
    calc (a - b) ^ 2 / (1 - b ^ 2) = (a - b) ^ 2 * (1 / (1 - b ^ 2)) := by ring
      _ ≤ (Real.pi / 12) ^ 2 * b ^ 6 * (4 / 3) :=
          mul_le_mul hsq hinv (by positivity) (by positivity)
      _ = Real.pi ^ 2 / 108 * b ^ 6 := by ring
  have hexp := Real.add_one_le_exp (Real.pi ^ 2 / 108 * b ^ 6)
  linarith

/-- `chiProd a b ≤ exp((π²/108) ∑ⱼ bⱼ⁶)` under the cubic sign-mean bound. -/
private lemma yo_chiProd_cubic_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hb : ∀ j, |b j| ≤ 1 / 2)
    (hab : ∀ j, |a j - b j| ≤ Real.pi / 12 * |b j| ^ 3) :
    chiProd a b ≤ Real.exp (Real.pi ^ 2 / 108 * ∑ j, b j ^ 6) := by
  unfold chiProd
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    have hq : 0 < 1 - b j ^ 2 := by
      have h := abs_le.mp (hb j)
      nlinarith [h.1, h.2]
    exact add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hq.le)
  · intro j _
    exact yo_chi_factor_cubic (a j) (b j) (hb j) (hab j)

theorem yo_gauss_to_sign_err {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) :
    |∫ y, f (signVec y) ∂(gShift (fun j => Real.sqrt (Real.pi / 2) * μ j)) - expect (prodLaw μ) f| ≤
      yoErr2 μ := by
  have hint : ∫ y, f (signVec y) ∂(gShift (fun j => Real.sqrt (Real.pi / 2) * μ j)) =
      expect (prodLaw (fun j => gSignMean (Real.sqrt (Real.pi / 2) * μ j))) f :=
    yo_integral_signVec _ f
  rw [hint]
  have htest := yo_prodLaw_test_le (fun j => gSignMean (Real.sqrt (Real.pi / 2) * μ j)) μ
    (fun j => lt_of_le_of_lt (hμ j) (by norm_num)) f hf01
  have hchi := yo_chiProd_cubic_le (fun j => gSignMean (Real.sqrt (Real.pi / 2) * μ j)) μ hμ
    (fun j => yo_gSignMean_cubic (μ j))
  have hsq : Real.sqrt (chiProd (fun j => gSignMean (Real.sqrt (Real.pi / 2) * μ j)) μ - 1) ≤
      Real.sqrt (Real.exp (Real.pi ^ 2 / 108 * ∑ j, μ j ^ 6) - 1) :=
    Real.sqrt_le_sqrt (sub_le_sub_right hchi 1)
  unfold yoErr2
  calc _ ≤ 1 / 2 * Real.sqrt (chiProd (fun j => gSignMean (Real.sqrt (Real.pi / 2) * μ j)) μ - 1) := htest
    _ ≤ 1 / 2 * Real.sqrt (Real.exp (Real.pi ^ 2 / 108 * ∑ j, μ j ^ 6) - 1) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)

end GwExponent.Algebra
