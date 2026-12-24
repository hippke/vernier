-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Sub-part Ig, package IgExpLeaf: numeric leaf `exp(-x₀) ≤ 0.99001`

`x₀ = (N - 1) · s_lo`, `N = 41177·10^18`, `s_lo = (1343822268468 / 2^128) · (617963/10000)` (a lower bound of
`chiSf 1 tThr = e^{-τ}(1+τ)`, `τ = 60.7963`; `1343822268468 = GwQ5.Lfix`). `x₀ = 0.0100489240484…`,
`exp(-x₀) = 0.9900013977…` (mpmath, 50 digits; margin `8.6e-6`; the Taylor bound below gives `0.9900017919`, margin `8.2e-6`).

## Proof plan (this exact proof was checked in a scratch file)
`exp(-x) = 1/exp(x) ≤ 1/(1 + x + x²/2)` (`Real.quadratic_le_exp_of_nonneg`), and `1 ≤ 0.99001 (1 + x + x²/2)` by `norm_num`:
```
  have hx0 : (0 : ℝ) ≤ (41177 * 10 ^ 18 - 1 : ℝ) * (1343822268468 / 2 ^ 128 * (617963 / 10000)) := by norm_num
  have hq := Real.quadratic_le_exp_of_nonneg hx0
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num))
  norm_num
```
(Do NOT `set x := …` with these literals: `Real.exp_bound` + `set` hit the max recursion depth in a test.)
-/

namespace GwPaper.Ik

theorem ig_exp_leaf :
    Real.exp (-((41177 * 10 ^ 18 - 1 : ℝ) * (1343822268468 / 2 ^ 128 * (617963 / 10000)))) ≤ 99001 / 100000 := by
  have hx0 : (0 : ℝ) ≤ (41177 * 10 ^ 18 - 1 : ℝ) * (1343822268468 / 2 ^ 128 * (617963 / 10000)) := by norm_num
  have hq := Real.quadratic_le_exp_of_nonneg hx0
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by norm_num))
  norm_num

end GwPaper.Ik
