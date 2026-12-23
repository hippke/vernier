-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoFinChi
import GwExponent.Algebra.YoProdExp

/-!
# Tests under two product sign laws (package `YoFinTV`, part Yo)

Statements.
* finite chi-square bound: for `q > 0`, `∑ p = ∑ q = 1`: `∑ |p - q| ≤ √(∑ p²/q - 1)`;
* finite test bound: for `f : α → [0,1]` and `∑ p = ∑ q`: `|∑ p f - ∑ q f| ≤ ½ ∑ |p - q|`;
* product sign laws: for `|bⱼ| < 1` and `f : (ι → Bool) → [0,1]`:
  `|expect (prodLaw a) f - expect (prodLaw b) f| ≤ ½ √(chiProd a b - 1)`;
* `chiProd a b ≤ exp(4/3 ∑ⱼ (aⱼ - bⱼ)²)` when `|bⱼ| ≤ 1/2`.
Source: ONE_BIT.md "Converse" and BOOLEAN.md "Boolean test to continuous" ("the biases stay away from 1, so use the
Bernoulli KL bound and Pinsker"); the chi-square route used here gives the same order with explicit constants.

Proof plan.
* Chi-square: pointwise AM-GM as in `YoChiL1`: `|p - q| ≤ (p-q)²/(2tq) + tq/2` for `t > 0`, sum
  (`Finset.sum_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_div`, `Finset.mul_sum`), `∑ (p-q)²/q = ∑ p²/q - 1`
  (`field_simp`, `ring`, the two masses); choose `t = √(∑p²/q - 1)` or the limit `t → 0` when it is `0`.
  Alternatively Cauchy-Schwarz `Finset.sum_mul_sq_le_sq_mul_sq` with `|p-q|/√q` and `√q`.
* Test bound: `∑ p f - ∑ q f = ∑ (f - ½)(p - q)` (masses equal; `Finset.sum_sub_distrib`, `Finset.mul_sum`),
  `Finset.abs_sum_le_sum_abs`, `|f - ½| ≤ ½`.
* Product laws: `unfold expect`; test bound with `yo_prodLaw_sum a`, `yo_prodLaw_sum b`; chi-square bound with
  `yo_prodLaw_pos`, `yo_prodLaw_chi`.
* `chiProd ≤ exp`: per factor `(a-b)²/(1-b²) ≤ 4/3 (a-b)²` (`1 - b² ≥ 3/4`, `div_le_iff₀`), `yo_prod_le_prod`
  (factors `≥ 0`), `yo_prod_one_add_le_exp`, `Finset.mul_sum`.
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

theorem yo_fin_l1_le_sqrt_chi {α : Type*} [Fintype α] (p q : α → ℝ) (hq : ∀ a, 0 < q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) :
    ∑ a, |p a - q a| ≤ Real.sqrt (∑ a, p a ^ 2 / q a - 1) := by
  -- Titu / Cauchy-Schwarz with weights `q`: `(∑ |p - q|)² ≤ (∑ |p - q|²/q) (∑ q)`.
  have hT : (∑ a, |p a - q a|) ^ 2 / (∑ a, q a) ≤ ∑ a, |p a - q a| ^ 2 / q a :=
    Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun a => |p a - q a|) (fun a _ => hq a)
  rw [hq1, div_one] at hT
  -- `∑ (p - q)²/q = ∑ p²/q - 2 ∑ p + ∑ q = ∑ p²/q - 1`
  have hpt : ∀ a, |p a - q a| ^ 2 / q a = p a ^ 2 / q a - 2 * p a + q a := by
    intro a
    rw [sq_abs]
    have := (hq a).ne'
    field_simp
    ring
  have hE : ∑ a, |p a - q a| ^ 2 / q a = ∑ a, p a ^ 2 / q a - 1 := by
    rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hp1, hq1]
    ring
  rw [hE] at hT
  exact (le_abs_self _).trans (Real.abs_le_sqrt hT)

theorem yo_fin_test_diff {α : Type*} [Fintype α] (p q f : α → ℝ) (hpq : ∑ a, p a = ∑ a, q a)
    (hf01 : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    |∑ a, p a * f a - ∑ a, q a * f a| ≤ 1 / 2 * ∑ a, |p a - q a| := by
  -- the masses are equal, so `∑ (p - q) = 0` and `∑ (p - q) f = ∑ (p - q)(f - ½)`
  have h0 : ∑ a, (p a - q a) = 0 := by
    rw [Finset.sum_sub_distrib, hpq, sub_self]
  have hkey : ∑ a, p a * f a - ∑ a, q a * f a = ∑ a, (p a - q a) * (f a - 1 / 2) := by
    have e : ∑ a, (p a - q a) * (f a - 1 / 2)
        = ∑ a, p a * f a - ∑ a, q a * f a - 1 / 2 * ∑ a, (p a - q a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    rw [e, h0, mul_zero, sub_zero]
  rw [hkey]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [abs_mul]
  have hfa : |f a - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hf01 a).1, (hf01 a).2],
    by linarith [(hf01 a).1, (hf01 a).2]⟩
  calc |p a - q a| * |f a - 1 / 2| ≤ |p a - q a| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hfa (abs_nonneg _)
    _ = 1 / 2 * |p a - q a| := mul_comm _ _

theorem yo_prodLaw_test_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (hb : ∀ j, |b j| < 1)
    (f : (ι → Bool) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |expect (prodLaw a) f - expect (prodLaw b) f| ≤ 1 / 2 * Real.sqrt (chiProd a b - 1) := by
  have hpos : ∀ x, 0 < prodLaw b x := yo_prodLaw_pos b hb
  have hl1 := yo_fin_l1_le_sqrt_chi (prodLaw a) (prodLaw b) hpos (yo_prodLaw_sum a) (yo_prodLaw_sum b)
  rw [yo_prodLaw_chi a b hb] at hl1
  have htest := yo_fin_test_diff (prodLaw a) (prodLaw b) f
    ((yo_prodLaw_sum a).trans (yo_prodLaw_sum b).symm) hf01
  unfold expect
  exact htest.trans (mul_le_mul_of_nonneg_left hl1 (by norm_num))

theorem yo_chiProd_le_exp {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hb : ∀ j, |b j| ≤ 1 / 2) :
    chiProd a b ≤ Real.exp (4 / 3 * ∑ j, (a j - b j) ^ 2) := by
  -- `|bⱼ| ≤ ½` gives `bⱼ² ≤ ¼`, so `1 - bⱼ² ≥ ¾` and `(aⱼ - bⱼ)²/(1 - bⱼ²) ≤ 4/3 (aⱼ - bⱼ)²`
  have hb2 : ∀ j, b j ^ 2 ≤ 1 / 4 := fun j => by
    have h := abs_le.mp (hb j)
    nlinarith [h.1, h.2]
  have hq : ∀ j, 0 < 1 - b j ^ 2 := fun j => by linarith [hb2 j]
  have hnn : ∀ j, 0 ≤ 1 + (a j - b j) ^ 2 / (1 - b j ^ 2) := fun j =>
    add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (hq j).le)
  have hfac : ∀ j, 1 + (a j - b j) ^ 2 / (1 - b j ^ 2) ≤ 1 + 4 / 3 * (a j - b j) ^ 2 := fun j => by
    have h1 : (a j - b j) ^ 2 / (1 - b j ^ 2) ≤ 4 / 3 * (a j - b j) ^ 2 := by
      rw [div_le_iff₀ (hq j)]
      nlinarith [mul_nonneg (sq_nonneg (a j - b j)) (by linarith [hb2 j] : (0:ℝ) ≤ 1 / 3 - 4 / 3 * b j ^ 2)]
    linarith
  unfold chiProd
  calc ∏ j, (1 + (a j - b j) ^ 2 / (1 - b j ^ 2))
      ≤ ∏ j, (1 + 4 / 3 * (a j - b j) ^ 2) := yo_prod_le_prod _ _ hnn hfac
    _ ≤ Real.exp (∑ j, 4 / 3 * (a j - b j) ^ 2) :=
        yo_prod_one_add_le_exp _ (fun j => by positivity)
    _ = Real.exp (4 / 3 * ∑ j, (a j - b j) ^ 2) := by rw [Finset.mul_sum]

end GwExponent.Algebra
