-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Products, exponentials and the error functional (package `YoProdExp`, part Yo)

Statements.
* `∏ⱼ (1 + xⱼ) ≤ exp(∑ⱼ xⱼ)` for `xⱼ ≥ 0`;
* `∏ⱼ uⱼ ≤ ∏ⱼ vⱼ` for `0 ≤ uⱼ ≤ vⱼ` (restated for convenience);
* the error functional `S ↦ ½ √(exp S - 1)` is monotone and nonnegative for `S ≥ 0`;
* `½ √(exp S - 1) ≤ √(S/2)` for `0 ≤ S ≤ 1` (small-error form).

Proof plan.
* `Real.add_one_le_exp` per factor, `Finset.prod_le_prod₀` (factors `≥ 0`), `Real.exp_sum` (`∏ exp = exp ∑`).
* `Finset.prod_le_prod₀`.
* `Real.exp_le_exp`, `Real.sqrt_le_sqrt`, `mul_le_mul_of_nonneg_left`; nonneg: `Real.sqrt_nonneg`.
* `exp S - 1 ≤ 2S` for `0 ≤ S ≤ 1`: `Real.abs_exp_sub_one_sub_id_le` (`|exp x - 1 - x| ≤ x²` for `|x| ≤ 1`) and
  `S² ≤ S`; then `½ √(exp S - 1) = √((exp S - 1)/4) ≤ √(S/2)` (`Real.sqrt_le_sqrt`, `Real.sqrt_div'`-free:
  `Real.le_sqrt`, `Real.sqrt_le_left`, or square both sides with `Real.sqrt_le_sqrt` after writing
  `1/2 = √(1/4)`).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem yo_prod_one_add_le_exp (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∏ j, (1 + x j) ≤ Real.exp (∑ j, x j) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => by linarith [hx j])
    (fun j _ => by linarith [Real.add_one_le_exp (x j)])

theorem yo_prod_le_prod (u v : ι → ℝ) (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) :
    ∏ j, u j ≤ ∏ j, v j := by
  exact Finset.prod_le_prod₀ (fun j _ => hu j) (fun j _ => huv j)

theorem yo_errfun_mono {S S' : ℝ} (h : S ≤ S') :
    1 / 2 * Real.sqrt (Real.exp S - 1) ≤ 1 / 2 * Real.sqrt (Real.exp S' - 1) := by
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith [Real.exp_le_exp.mpr h])) (by norm_num)

theorem yo_errfun_nonneg (S : ℝ) : 0 ≤ 1 / 2 * Real.sqrt (Real.exp S - 1) := by
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem yo_errfun_small {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    1 / 2 * Real.sqrt (Real.exp S - 1) ≤ Real.sqrt (S / 2) := by
  have habs : |S| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hexp : Real.exp S - 1 ≤ 2 * S := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    nlinarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h3 : Real.sqrt (S / 2) = 1 / 2 * Real.sqrt (2 * S) := by
    rw [show 2 * S = 4 * (S / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp) (by norm_num)

end GwExponent.Algebra
