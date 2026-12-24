-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: the two exponential constants of the capped evaluator (cap point `t = 122.75`, `τ = 491/8`)

Package `IcExpCap`. Plain real inequalities (numeric leaves):
`753382648997/2^128 ≤ exp(-491/8) ≤ 753382664066/2^128` (relative slack `1e-8` each side;
50-digit check and the exact check of the proof route below).
`ic_exp_capLo'`, `ic_exp_capHi'` restate them with `icLc`, `icEc` and `GwQ9.sQ`.

## Proof plan
* `ic_exp_capLo` (lower bound of `exp(-τ)` = upper bound of `exp τ`): copy `GwQ5.exp_tau` (GwQ5/Node.lean) with
  `τ = 61 + 3/8`: `Real.exp_bound` at `r = 3/8` with `n = 14`, `Real.exp_one_lt_d9` to the power `61`
  (`Real.exp_natCast_mul`), then `Real.exp_neg`, `le_div_iff₀`, expand the finite sums
  (`Finset.sum_range_succ`, `Nat.factorial`) and `norm_num`. Route slack `6.8e-9` (relative).
* `ic_exp_capHi` (upper bound of `exp(-τ)` = lower bound of `exp τ`): copy `GwQ9.exp_Ehi` (GwQ9/Node.lean):
  `GwQ1.exp_lower 61 (r := 3/8) _ 20`, `inv_anti₀`, expand, `norm_num`. Route slack `6.4e-9`.
* primed versions: `unfold icLc icEc`, `GwQ9.sQ_eq`, `push_cast`.
-/

open Real

namespace GwPaper.Ik

lemma ic_sQ_eq : (GwQ9.sQ : ℝ) = 2 ^ 128 := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; push_cast; ring

theorem ic_exp_capLo : (753382648997 : ℝ) / 2 ^ 128 ≤ Real.exp (-(491 / 8 : ℝ)) := by
  have e1 : (491 / 8 : ℝ) = 61 + 3 / 8 := by norm_num
  have hr : |(3 / 8 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.exp_bound hr (n := 14) (by norm_num)
  have h2 := (abs_le.1 h).2
  have hU : Real.exp (61 + 3 / 8 : ℝ) ≤ (2.7182818286 : ℝ) ^ 61 *
      (∑ m ∈ Finset.range 14, (3 / 8 : ℝ) ^ m / (m.factorial : ℝ) +
        |(3 / 8 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) := by
    rw [Real.exp_add, show (61 : ℝ) = (61 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 61) (by linarith)
      (Real.exp_pos _).le (by positivity)
  have he := Real.exp_pos (61 + 3 / 8 : ℝ)
  rw [e1, Real.exp_neg, ← one_div, le_div_iff₀ he]
  calc (753382648997 : ℝ) / 2 ^ 128 * Real.exp (61 + 3 / 8 : ℝ) ≤
      (753382648997 : ℝ) / 2 ^ 128 * ((2.7182818286 : ℝ) ^ 61 *
      (∑ m ∈ Finset.range 14, (3 / 8 : ℝ) ^ m / (m.factorial : ℝ) +
        |(3 / 8 : ℝ)| ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
    _ ≤ 1 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
        norm_num

theorem ic_exp_capHi : Real.exp (-(491 / 8 : ℝ)) ≤ (753382664066 : ℝ) / 2 ^ 128 := by
  have e1 : (491 / 8 : ℝ) = 61 + 3 / 8 := by norm_num
  have hlo := GwQ1.exp_lower 61 (r := 3 / 8) (by norm_num) 20
  rw [e1, Real.exp_neg]
  refine (inv_anti₀ (by positivity) hlo).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  norm_num

theorem ic_exp_capLo' : (icLc : ℝ) / (GwQ9.sQ : ℝ) ≤ Real.exp (-(((491 : ℕ) : ℝ) / ((8 : ℕ) : ℝ))) := by
  have e : (((491 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = (491 / 8 : ℝ) := by norm_num
  rw [e, ic_sQ_eq]
  unfold icLc
  push_cast
  exact ic_exp_capLo

theorem ic_exp_capHi' : Real.exp (-(((491 : ℕ) : ℝ) / ((8 : ℕ) : ℝ))) ≤ (icEc : ℝ) / (GwQ9.sQ : ℝ) := by
  have e : (((491 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = (491 / 8 : ℝ) := by norm_num
  rw [e, ic_sQ_eq]
  unfold icEc
  push_cast
  exact ic_exp_capHi

end GwPaper.Ik
