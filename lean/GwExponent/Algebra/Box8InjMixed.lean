-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): equal signed power sums `x^k + y^k - z^k` of two triples

Difficulty: medium.

Statement: if `x < y`, `x' < y'`, `(z - x)(z - y) ≠ 0`, `(z' - x')(z' - y') ≠ 0` and
`x^k + y^k - z^k = x'^k + y'^k - z'^k` for `k = 1, 2, 3`, then `x = x'`, `y = y'`, `z = z'`.

Plan. With `s_k = x^k + y^k - z^k` the polynomial identities (checked with sympy)
  `s₂ - s₁² = -2 (z - x)(z - y)`  and  `2 s₃ - 3 s₁ s₂ + s₁³ = -6 z (z - x)(z - y)`
(`ring`) show `(z - x)(z - y) = (z' - x')(z' - y') =: K ≠ 0` and `z K = z' K`, so `z = z'`
(`mul_right_cancel₀`). Then `x + y = x' + y'` and `x² + y² = x'² + y'²`, so `x y = x' y'` and
`(x - x')(x - y') = 0` (`ring`/`nlinarith`); `x = y'` would force `y = x'` and contradict the orders.
-/

namespace GwExponent.Algebra

theorem eq_of_powsum_mixed {x y z x' y' z' : ℝ} (hxy : x < y) (hxy' : x' < y')
    (hz : (z - x) * (z - y) ≠ 0) (hz' : (z' - x') * (z' - y') ≠ 0)
    (h1 : x + y - z = x' + y' - z')
    (h2 : x ^ 2 + y ^ 2 - z ^ 2 = x' ^ 2 + y' ^ 2 - z' ^ 2)
    (h3 : x ^ 3 + y ^ 3 - z ^ 3 = x' ^ 3 + y' ^ 3 - z' ^ 3) :
    x = x' ∧ y = y' ∧ z = z' := by
  -- `(z - x)(z - y) = (z' - x')(z' - y')` from the first two power sums.
  have hK : (z - x) * (z - y) = (z' - x') * (z' - y') := by
    linear_combination (-1/2 : ℝ) * h2 + (1/2 : ℝ) * ((x + y - z) + (x' + y' - z')) * h1
  -- `z (z - x)(z - y) = z' (z - x)(z - y)` from the third power sum.
  have hcub : z * ((z - x) * (z - y)) = z' * ((z - x) * (z - y)) := by
    linear_combination (-1/6 : ℝ) *
        (2 * h3 - 3 * (x + y - z) * h2
          + ((x + y - z) ^ 2 + (x + y - z) * (x' + y' - z') + (x' + y' - z') ^ 2
              - 3 * (x' ^ 2 + y' ^ 2 - z' ^ 2)) * h1)
      - z' * hK
  have hzz : z = z' := mul_right_cancel₀ hz hcub
  subst hzz
  have hsum : x + y = x' + y' := by linarith
  have hsq : x ^ 2 + y ^ 2 = x' ^ 2 + y' ^ 2 := by linarith
  have hP : x * y = x' * y' := by
    linear_combination (1/2 : ℝ) * (x + y + x' + y') * hsum - (1/2 : ℝ) * hsq
  -- `x` is a root of `t² - (x + y) t + x y`, which is also `(t - x')(t - y')`.
  have hfac : (x - x') * (x - y') = 0 := by
    linear_combination x * hsum - hP
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨by linarith, by linarith, rfl⟩
  · exfalso
    linarith

end GwExponent.Algebra
