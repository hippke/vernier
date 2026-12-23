-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoSimAvg
import GwExponent.Algebra.YoGShiftInt
import GwExponent.Algebra.YoTVHalf
import GwExponent.Algebra.YoChiL1
import GwExponent.Algebra.YoChiProd
import GwExponent.Algebra.YoCoordErr
import GwExponent.Algebra.YoProdExp

/-!
# Signs to Gaussian: the generic error bound (package `YoSignToGauss`, part Yo)

Statement. For `L ≥ 1`, a measurable Gaussian-side test `g : (ι → ℝ) → [0,1]` and Gaussian means `μ` with
`|μⱼ| L ≤ 1/2`: running `g` on the output of the product clipped kernel applied to signs with means `L μⱼ` accepts
with a probability within `yoErr1 L μ = ½ √(exp(2 yoS L μ) - 1)` of `P_{N(μ,I)}(g)`, where
`yoS L μ = 2(e-2) ∑ μⱼ⁴ + 8 e^{-L²/2}/L² ∑ μⱼ²`.
Source: ONE_BIT.md sect. "From B observations to simulated G observations" (Pinsker replaced by the direct
chi-square bound `TV ≤ ½ √χ²`; KL is not needed).

Proof plan.
* `yo_expect_simTest (by linarith) g hg hg01 (fun j => L * μ j)`; pointwise `L μⱼ c/L = μⱼ c` (`field_simp`, `L ≠ 0`):
  the left acceptance is `∫ g · simDens L μ dN(0,I)` (`integral_congr_ae`, `unfold simDens`).
* `yo_integral_gShift μ g`: the right acceptance is `∫ g · gDens μ dN(0,I)`.
* `yo_test_diff_le (gNull ι) (simDens L μ) (gDens μ) g` (`yo_integrable_simDens`, `yo_integrable_gDens`,
  `yo_integral_simDens`, `yo_integral_gDens`): `≤ ½ ∫ |P - Q|`.
* `yo_l1_le_sqrt_chi` (`yo_simDens_pos`, `yo_gDens_pos`, `yo_ratio_integrable`): `≤ ½ √(∫ Q²/P - 1)`.
* `yo_chi_prod`: `∫ Q²/P = ∏ⱼ Iⱼ`; `0 ≤ Iⱼ` (`integral_nonneg`, `div_nonneg`, `one_add_clip_ge_half`) and
  `Iⱼ ≤ 1 + 2 bⱼ` with `bⱼ = 2(e-2)μⱼ⁴ + 8μⱼ² e^{-L²/2}/L²` (`yo_coord_chi`, `yo_coord_err`, `L ≥ 1`);
  `yo_prod_le_prod`, `yo_prod_one_add_le_exp` (with `xⱼ = 2bⱼ ≥ 0`, `Real.exp_one_gt_d9` for `e - 2 > 0`):
  `∏ Iⱼ ≤ exp(∑ 2 bⱼ) = exp(2 yoS L μ)` (`Finset.sum_add_distrib`, `Finset.mul_sum`, `unfold yoS`, `ring`).
* Monotonicity of `t ↦ ½ √(t - 1)` (`Real.sqrt_le_sqrt`), `unfold yoErr1`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

theorem yo_sign_to_gauss_err {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ} (hL : 1 ≤ L)
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (μ : ι → ℝ) (hμ : ∀ j, |μ j| * L ≤ 1 / 2) :
    |expect (prodLaw (fun j => L * μ j)) (simTest L g) - ∫ y, g y ∂(gShift μ)| ≤ yoErr1 L μ := by
  have hL0 : 0 < L := by linarith
  have hL0' : (0 : ℝ) ≤ L := hL0.le
  have hμ' : ∀ j, |μ j| * L ≤ 1 / 2 := hμ
  -- the two acceptances as integrals against `N(0, I)`
  have hA : expect (prodLaw (fun j => L * μ j)) (simTest L g) = ∫ y, g y * simDens L μ y ∂(gNull ι) := by
    rw [yo_expect_simTest hL0 g hg hg01]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    unfold simDens
    show g y * ∏ j, (1 + L * μ j * clipL L (y j) / L) = g y * ∏ j, (1 + μ j * clipL L (y j))
    congr 1
    exact Finset.prod_congr rfl fun j _ => by field_simp
  rw [hA, yo_integral_gShift μ g]
  have hP := yo_integrable_simDens hL0' μ
  have hQ := yo_integrable_gDens (ι := ι) μ
  have hP0 := yo_simDens_pos hL0' hμ'
  have hQ0 : ∀ y, 0 ≤ gDens μ y := fun y => (yo_gDens_pos μ y).le
  have h1 := yo_test_diff_le (gNull ι) (simDens L μ) (gDens μ) g hP hQ hg hg01
    ((yo_integral_simDens hL0' μ).trans (yo_integral_gDens μ).symm)
  have h2 := yo_l1_le_sqrt_chi (gNull ι) (simDens L μ) (gDens μ) hP0 hQ0 hP hQ
    (yo_ratio_integrable hL0' hμ') (yo_integral_simDens hL0' μ) (yo_integral_gDens μ)
  -- the chi-square factorises and is bounded by `exp(2 yoS)`
  have hchi : ∫ y, gDens μ y ^ 2 / simDens L μ y ∂(gNull ι) ≤ Real.exp (2 * yoS L μ) := by
    rw [yo_chi_prod]
    set b : ι → ℝ := fun j => 2 * (Real.exp 1 - 2) * μ j ^ 4 + 8 * μ j ^ 2 * Real.exp (-(L ^ 2) / 2) / L ^ 2
      with hb
    have he : 0 < Real.exp 1 - 2 := by linarith [Real.exp_one_gt_d9]
    have hb0 : ∀ j, 0 ≤ b j := fun j => by
      have : 0 ≤ 8 * μ j ^ 2 * Real.exp (-(L ^ 2) / 2) / L ^ 2 := by positivity
      have : 0 ≤ 2 * (Real.exp 1 - 2) * μ j ^ 4 := by positivity
      simp only [hb]; linarith
    have hI : ∀ j, ∫ t, Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t) ∂(gaussianReal 0 1)
        ≤ 1 + 2 * b j := fun j =>
      (yo_coord_chi hL (hμ' j)).trans (by
        have := yo_coord_err hL (hμ' j)
        simp only [hb]; linarith)
    have hI0 : ∀ j, 0 ≤ ∫ t, Real.exp (μ j * t - μ j ^ 2 / 2) ^ 2 / (1 + μ j * clipL L t) ∂(gaussianReal 0 1) :=
      fun j => integral_nonneg fun t => div_nonneg (sq_nonneg _)
        (by linarith [one_add_clip_ge_half hL0' (hμ' j) t])
    calc _ ≤ ∏ j, (1 + 2 * b j) := yo_prod_le_prod _ _ hI0 hI
      _ ≤ Real.exp (∑ j, 2 * b j) := yo_prod_one_add_le_exp _ fun j => by linarith [hb0 j]
      _ = Real.exp (2 * yoS L μ) := by
          congr 1
          unfold yoS
          simp only [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
          have : ∑ j, 8 * μ j ^ 2 * Real.exp (-(L ^ 2) / 2) / L ^ 2
              = 8 * Real.exp (-(L ^ 2) / 2) / L ^ 2 * ∑ j, μ j ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [this]
  have h3 : 1 / 2 * ∫ y, |simDens L μ y - gDens μ y| ∂(gNull ι) ≤ yoErr1 L μ := by
    unfold yoErr1
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
    linarith
  exact h1.trans h3

end GwExponent.Algebra
