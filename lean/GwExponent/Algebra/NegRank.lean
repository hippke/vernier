-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Part `Neg`, package 4: the rank-one 3 × 2 matrix lemma

Source: `LSH3.md` sect. 1, Thm CE (c). The coefficient matrix of `P₁` along `π₁` (rows `g, e, w`, columns `u, v`)
is `M = [[1, s], [η, η s], [0, 0]]`; a competitor term is `a bᵀ` with `a_e b_v = 0`. Then `‖M - a bᵀ‖² ≥ min(η, s)²`:
if `a_e = 0` the row `e` contributes `η² + η² s² ≥ η²`; if `b_v = 0` the column `v` contributes `s² + η² s² ≥ s²`.

Plan. `rcases mul_eq_zero.mp h with h | h`, `subst`/`rw [h]`; then `min η s ^ 2 ≤ η ^ 2` (resp. `≤ s ^ 2`) from `min_le_left`
(resp. `min_le_right`), `le_min`-free: `pow_le_pow_left₀ (le_min hη hs) (min_le_left _ _) 2`; the remaining terms are squares
(`nlinarith [sq_nonneg …, mul_nonneg …]` or `positivity` on the difference).
-/

namespace GwExponent.Algebra

theorem neg_rank_one {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (ag ae aw bu bv : ℝ) (h : ae * bv = 0) :
    min η s ^ 2 ≤ (1 - ag * bu) ^ 2 + (s - ag * bv) ^ 2 + (η - ae * bu) ^ 2 + (η * s - ae * bv) ^ 2
      + (0 - aw * bu) ^ 2 + (0 - aw * bv) ^ 2 := by
  have hm : 0 ≤ min η s := le_min hη hs
  rcases mul_eq_zero.mp h with h0 | h0
  · -- `ae = 0`: the row `e` contributes `η² + η² s² ≥ η²`.
    subst h0
    have h1 : min η s ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hm (min_le_left η s) 2
    nlinarith [sq_nonneg (1 - ag * bu), sq_nonneg (s - ag * bv), sq_nonneg (0 - aw * bu),
      sq_nonneg (0 - aw * bv), sq_nonneg (η * s), mul_nonneg (sq_nonneg η) (sq_nonneg s)]
  · -- `bv = 0`: the column `v` contributes `s² + η² s² ≥ s²`.
    subst h0
    have h1 : min η s ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hm (min_le_right η s) 2
    nlinarith [sq_nonneg (1 - ag * bu), sq_nonneg (η - ae * bu), sq_nonneg (0 - aw * bu),
      sq_nonneg (η * s), mul_nonneg (sq_nonneg η) (sq_nonneg s)]

end GwExponent.Algebra
