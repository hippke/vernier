-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CfNumExpS0 (numeric leaf): `exp(-s(0))` lower bound at scale `2^512`

`s(0) = 1182600/20449 = 57.8317...`; the left side is `exp(-s(0))·(1 - 1e-7)` rounded down (mpmath 60 digits).
Margin: relative `1e-7`.

## Plan
`exp(-1182600/20449) = exp(-57) · exp(-16707/20449)`; `exp(-57) = (exp 1)⁻¹^57` with `Real.exp_one_lt_d9`
(relative error `57 · 1.1e-10 = 6.3e-9`); `exp(-16707/20449)` (≈ 0.4413) from below by `Real.exp_bound` / the Taylor
polynomial of odd order (or the Nv toolkit once available). Then `norm_num`.
-/

open Real

noncomputable section

namespace GwPaper.Cr

set_option exponentiation.threshold 600 in
theorem cf_exp_s0 :
    (1026546791280389524241831505592391887240312400751078882874223221667491225818498503285634917740782444232230756468802582983573766144 : ℝ) / 2 ^ 512 ≤ Real.exp (-(1182600 / 20449 : ℝ)) := by
  have hsplit : Real.exp (-(1182600 / 20449 : ℝ))
      = Real.exp (-1) ^ 57 * Real.exp (-(17007 / 20449 : ℝ)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    norm_num
  have hone : (1 / 2.7182818286 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_d9.le
  have hpow : (1 / 2.7182818286 : ℝ) ^ 57 ≤ Real.exp (-1) ^ 57 :=
    pow_le_pow_left₀ (by norm_num) hone 57
  have hy : |(-(17007 / 20449 : ℝ))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num)]; norm_num
  have hb := Real.exp_bound hy (n := 12) (by norm_num)
  have hL := (abs_le.mp hb).1
  have hnum : (1026546791280389524241831505592391887240312400751078882874223221667491225818498503285634917740782444232230756468802582983573766144 : ℝ) / 2 ^ 512
      ≤ (1 / 2.7182818286 : ℝ) ^ 57 * (∑ m ∈ Finset.range 12, (-(17007 / 20449 : ℝ)) ^ m / (m.factorial : ℝ)
          - |(-(17007 / 20449 : ℝ))| ^ 12 * ((Nat.succ 12 : ℕ) / ((Nat.factorial 12 : ℕ) * (12 : ℕ)))) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsplit]
  refine le_trans hnum (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le))
  linarith

end GwPaper.Cr
