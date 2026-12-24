-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxIndicLeaf — numeric leaf for the two-cell null level

**Statement.** `13/50 ≤ 3 (1 - (5/2) e^{-3/2}) (4 e^{-3})`, i.e. `maxMeanLB ≥ 4.26`
(`(b - a) P(X ≤ a) P(X' > b)` with `a = 3`, `b = 6`, `X, X'` iid `χ²₄`).
mpmath (50 digits): rhs = 0.264175, margin 4.2e-3.

**Proof plan.** Bounds `e^{-3/2} ≤ 0.2232` and `e^{-3} ≥ 0.0497`: `e^{-3} = (e^{-1})^3`, `e^{-3/2} = e^{-1} · e^{-1/2}`;
`Real.exp_one_gt_d9`/`Real.exp_one_lt_d9` give `e^{-1}` bounds (`Real.exp_neg`, `inv_lt_inv₀`), and
`e^{1/2} ≥ 1.6487` from `Real.exp_bound` / `Real.add_one_le_exp` plus a squared bound (`(e^{1/2})^2 = e`).
Then the product is monotone in each factor (all positive); finish with `norm_num` / `nlinarith`.


-/

namespace GwPaper.Mx

theorem mx_indic_leaf :
    (13 : ℝ) / 50 ≤ 3 * (1 - Real.exp (-(3 : ℝ) / 2) * (5 / 2)) * (Real.exp (-3) * 4) := by
  -- Lower bound on e^{3/2} from the Taylor sum (10 terms).
  have hS := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hS
  -- Upper bound e^{-3/2} ≤ 279/1250.
  have ha : Real.exp (-(3 : ℝ) / 2) * Real.exp (3 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have ha_le : Real.exp (-(3 : ℝ) / 2) ≤ 279 / 1250 := by
    have h := mul_le_mul_of_nonneg_left hS (Real.exp_pos (-(3 : ℝ) / 2)).le
    linarith
  -- Upper bound e^{3} ≤ 201/10, via e < 2.71829.
  have he1 : Real.exp 1 < 271829 / 100000 :=
    lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hcube : Real.exp 3 ≤ 201 / 10 := by
    rw [he3]
    have h2 : Real.exp 1 * Real.exp 1 ≤ (271829 / 100000) * (271829 / 100000) :=
      mul_le_mul he1.le he1.le he0.le (by norm_num)
    have h3 : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤
        (271829 / 100000) * (271829 / 100000) * (271829 / 100000) :=
      mul_le_mul h2 he1.le he0.le (by norm_num)
    norm_num at h3 ⊢
    linarith
  -- Lower bound e^{-3} ≥ 497/10000.
  have hb : Real.exp (-3) * Real.exp 3 = 1 := by
    rw [← Real.exp_add]; norm_num
  have hb_ge : 497 / 10000 ≤ Real.exp (-3) := by
    have h := mul_le_mul_of_nonneg_left hcube (Real.exp_pos (-3)).le
    linarith
  have h1 : (663 / 500 : ℝ) ≤ 3 * (1 - Real.exp (-(3 : ℝ) / 2) * (5 / 2)) := by
    linarith
  have h2 : (497 / 2500 : ℝ) ≤ Real.exp (-3) * 4 := by
    linarith
  have h3 := mul_le_mul h1 h2 (by norm_num) (by linarith)
  norm_num at h3 ⊢
  linarith

end GwPaper.Mx
