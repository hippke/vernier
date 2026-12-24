-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: the exponential constants of the six detection thresholds (`τ = t/2`)

Package `IcExpDet`. Plain real inequalities (numeric leaves), relative slack `1e-8`
(50-digit check and exact check of the proof route):
* lower bounds of `exp(-τ)` for the `t_hi` thresholds (lower sums): `τ = 1215926/20000, 1262811/20000, 1168140/20000`;
* upper bounds of `exp(-τ)` for the `t_lo` thresholds (upper sums): `τ = 121592/2000, 1262809/20000, 1168137/20000`.

## Proof plan
Lower bounds of `exp(-τ)`: copy `GwQ5.exp_tau` (GwQ5/Node.lean) with `τ = n + r` (`n = 60, 63, 58`,
`r = 7963/10000, 2811/20000, 407/1000`): `Real.exp_bound` at `r` with `14` terms, `Real.exp_one_lt_d9 ^ n`,
`norm_num` (route slacks `6.9e-9, 6.7e-9, 7.0e-9`).
Upper bounds: copy `GwQ9.exp_Ehi` (GwQ9/Node.lean): `GwQ1.exp_lower n (r := r) _ 20` with `n = 60, 63, 58`,
`r = 199/250, 2809/20000, 8137/20000`, `inv_anti₀`, `norm_num` (route slacks `6.5e-9, 6.3e-9, 6.6e-9`).
First rewrite `τ = (n : ℝ) + r` by `norm_num`. The six proofs are identical up to the numbers.
-/

open Real

namespace GwPaper.Ik

/-- Upper bound of `exp(n + r)` for `|r| ≤ 1`: `e^n ≤ 2.7182818286^n` and the 14-term Taylor bound of `exp r`. -/
private lemma ic_exp_upper_aux (n : ℕ) (r : ℝ) (hr : |r| ≤ 1) :
    exp ((n : ℝ) + r) ≤ (2.7182818286 : ℝ) ^ n * (∑ m ∈ Finset.range 14, r ^ m / (m.factorial : ℝ) +
      |r| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) := by
  have h := Real.exp_bound hr (n := 14) (by norm_num)
  have h2 := (abs_le.1 h).2
  have hn : exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
    rw [show (n : ℝ) = n * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n
  rw [Real.exp_add]
  exact mul_le_mul hn (by linarith) (Real.exp_pos _).le (by positivity)

theorem ic_exp_lo1215926 : (1343822259210 : ℝ) / 2 ^ 128 ≤ Real.exp (-(1215926 / 20000 : ℝ)) := by
  have hτ : (1215926 / 20000 : ℝ) = ((60 : ℕ) : ℝ) + 7963 / 10000 := by norm_num
  have hr : |(7963 / 10000 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hU := ic_exp_upper_aux 60 (7963 / 10000) hr
  rw [hτ, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left hU (by positivity)) ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7963 / 10000)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

theorem ic_exp_lo1262811 : (128898241143 : ℝ) / 2 ^ 128 ≤ Real.exp (-(1262811 / 20000 : ℝ)) := by
  have hτ : (1262811 / 20000 : ℝ) = ((63 : ℕ) : ℝ) + 2811 / 20000 := by norm_num
  have hr : |(2811 / 20000 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hU := ic_exp_upper_aux 63 (2811 / 20000) hr
  rw [hτ, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left hU (by positivity)) ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2811 / 20000)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

theorem ic_exp_lo1168140 : (14655533621443 : ℝ) / 2 ^ 128 ≤ Real.exp (-(1168140 / 20000 : ℝ)) := by
  have hτ : (1168140 / 20000 : ℝ) = ((58 : ℕ) : ℝ) + 407 / 1000 := by norm_num
  have hr : |(407 / 1000 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hU := ic_exp_upper_aux 58 (407 / 1000) hr
  rw [hτ, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left hU (by positivity)) ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 407 / 1000)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

theorem ic_exp_hi121592 : Real.exp (-(121592 / 2000 : ℝ)) ≤ (1344225493252 : ℝ) / 2 ^ 128 := by
  have hτ : (121592 / 2000 : ℝ) = ((60 : ℕ) : ℝ) + 199 / 250 := by norm_num
  rw [hτ, Real.exp_neg]
  have hlo := GwQ1.exp_lower 60 (r := 199 / 250) (by norm_num) 20
  refine (inv_anti₀ (by positivity) hlo).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

theorem ic_exp_hi1262809 : Real.exp (-(1262809 / 20000 : ℝ)) ≤ (128911134191 : ℝ) / 2 ^ 128 := by
  have hτ : (1262809 / 20000 : ℝ) = ((63 : ℕ) : ℝ) + 2809 / 20000 := by norm_num
  rw [hτ, Real.exp_neg]
  have hlo := GwQ1.exp_lower 63 (r := 2809 / 20000) (by norm_num) 20
  refine (inv_anti₀ (by positivity) hlo).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

theorem ic_exp_hi1168137 : Real.exp (-(1168137 / 20000 : ℝ)) ≤ (14657732409525 : ℝ) / 2 ^ 128 := by
  have hτ : (1168137 / 20000 : ℝ) = ((58 : ℕ) : ℝ) + 8137 / 20000 := by norm_num
  rw [hτ, Real.exp_neg]
  have hlo := GwQ1.exp_lower 58 (r := 8137 / 20000) (by norm_num) 20
  refine (inv_anti₀ (by positivity) hlo).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

end GwPaper.Ik
