-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs
import GwExponent.Algebra.YoFinTV

/-!
# Yw: chi-square and test bound for finite product laws (package)

For product laws `⊗pⱼ`, `⊗qⱼ` on `ι → α` (`α` finite): `∑ₓ (∏p)²/∏q = ∏ⱼ ∑ₐ pⱼ²/qⱼ`, and every test with values in
`[0,1]` has `|E_⊗p f - E_⊗q f| ≤ ½ √(exp(∑ⱼ χ²ⱼ) - 1)`, `χ²ⱼ = ∑ₐ pⱼ²/qⱼ - 1`.

Proof plan. `yw_prod_chi`: `Fintype.prod_sum` after `mul_pow`, `Finset.prod_div_distrib`, `Finset.prod_pow`.
`yw_prod_test_le`: `yo_fin_test_diff` (equal masses: `Fintype.prod_sum` with `hp1`, `hq1`) and
`yo_fin_l1_le_sqrt_chi` (positivity of `∏ q`: `Finset.prod_pos`) give `≤ ½ √(∏ⱼ (1 + χ²ⱼ) - 1)` by `yw_prod_chi`;
then `1 + χ²ⱼ ≤ exp χ²ⱼ` (`Real.add_one_le_exp`) with `1 + χ²ⱼ ≥ 0` (sum of nonnegative terms),
`Finset.prod_le_prod`, `Real.exp_sum`, `Real.sqrt_le_sqrt`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_prod_chi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (p q : ι → α → ℝ) :
    ∑ x : ι → α, (∏ j, p j (x j)) ^ 2 / ∏ j, q j (x j) = ∏ j, ∑ a, p j a ^ 2 / q j a := by
  have h : ∀ x : ι → α, (∏ j, p j (x j)) ^ 2 / ∏ j, q j (x j) = ∏ j, (p j (x j) ^ 2 / q j (x j)) := by
    intro x
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp only [h]
  rw [Fintype.prod_sum (fun j a => p j a ^ 2 / q j a)]

theorem yw_prod_test_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (p q : ι → α → ℝ)
    (hq : ∀ j a, 0 < q j a) (hp0 : ∀ j a, 0 ≤ p j a) (hp1 : ∀ j, ∑ a, p j a = 1) (hq1 : ∀ j, ∑ a, q j a = 1)
    (f : (ι → α) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |∑ x, (∏ j, p j (x j)) * f x - ∑ x, (∏ j, q j (x j)) * f x| ≤
      1 / 2 * Real.sqrt (Real.exp (∑ j, (∑ a, p j a ^ 2 / q j a - 1)) - 1) := by
  -- masses of the product laws
  have hPs : ∑ x : ι → α, ∏ j, p j (x j) = 1 := by
    rw [← Fintype.prod_sum (fun j a => p j a)]
    exact Finset.prod_eq_one (fun j _ => hp1 j)
  have hQs : ∑ x : ι → α, ∏ j, q j (x j) = 1 := by
    rw [← Fintype.prod_sum (fun j a => q j a)]
    exact Finset.prod_eq_one (fun j _ => hq1 j)
  have hQpos : ∀ x : ι → α, 0 < ∏ j, q j (x j) := fun x =>
    Finset.prod_pos (fun j _ => hq j (x j))
  have hPnn : ∀ x : ι → α, 0 ≤ ∏ j, p j (x j) := fun x =>
    Finset.prod_nonneg (fun j _ => hp0 j (x j))
  -- step 1: test difference against total variation
  have hpq : ∑ x : ι → α, ∏ j, p j (x j) = ∑ x : ι → α, ∏ j, q j (x j) := by
    rw [hPs, hQs]
  have h1 := yo_fin_test_diff (fun x : ι → α => ∏ j, p j (x j)) (fun x : ι → α => ∏ j, q j (x j)) f hpq hf
  -- step 2: total variation against chi-square
  have h2 := yo_fin_l1_le_sqrt_chi (fun x : ι → α => ∏ j, p j (x j)) (fun x : ι → α => ∏ j, q j (x j))
    hQpos hPs hQs
  rw [yw_prod_chi] at h2
  -- step 3: product of the one-coordinate chi-square sums
  set c : ι → ℝ := fun j => ∑ a, p j a ^ 2 / q j a - 1 with hc
  have hnn : ∀ j, 0 ≤ 1 + c j := by
    intro j
    have : 0 ≤ ∑ a, p j a ^ 2 / q j a :=
      Finset.sum_nonneg (fun a _ => div_nonneg (sq_nonneg _) (hq j a).le)
    simp only [hc]
    linarith
  have hprod : ∏ j, (1 + c j) ≤ ∏ j, Real.exp (c j) :=
    Finset.prod_le_prod₀ (fun j _ => hnn j) (fun j _ => by linarith [Real.add_one_le_exp (c j)])
  rw [← Real.exp_sum] at hprod
  have hsq : Real.sqrt (∏ j, ∑ a, p j a ^ 2 / q j a - 1)
      ≤ Real.sqrt (Real.exp (∑ j, c j) - 1) := by
    apply Real.sqrt_le_sqrt
    have : ∏ j, ∑ a, p j a ^ 2 / q j a = ∏ j, (1 + c j) := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [hc]
      ring
    rw [this]
    linarith
  have hc' : ∑ j, c j = ∑ j, (∑ a, p j a ^ 2 / q j a - 1) := rfl
  rw [← hc']
  have hhalf : (0:ℝ) ≤ 1 / 2 := by norm_num
  calc |∑ x, (∏ j, p j (x j)) * f x - ∑ x, (∏ j, q j (x j)) * f x|
      ≤ 1 / 2 * ∑ x : ι → α, |(∏ j, p j (x j)) - ∏ j, q j (x j)| := h1
    _ ≤ 1 / 2 * Real.sqrt (∏ j, ∑ a, p j a ^ 2 / q j a - 1) :=
        mul_le_mul_of_nonneg_left h2 hhalf
    _ ≤ 1 / 2 * Real.sqrt (Real.exp (∑ j, c j) - 1) :=
        mul_le_mul_of_nonneg_left hsq hhalf

end GwPaper.Yw
