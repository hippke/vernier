-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjDefs

/-!
# CjMomEval: exact evaluation of the phase moments (package)

`cjm k y = Σ_{n ≤ 3k} [sⁿ](a s + b s² + c s³)^k · (1 + (-1)ⁿ)/(2(n+1))` (`Polynomial`): write
`cdPhi y s ^ k = (p^k).eval s` with `p = C a * X + C b * X^2 + C c * X^3` (`Polynomial.eval_pow`, `eval_add`, …),
`Polynomial.eval_eq_sum_range` with `natDegree (p^k) ≤ 3k` (`Polynomial.natDegree_pow_le`, `natDegree_add_le`) — use
`Polynomial.eval_eq_sum_range'` with the bound `3k+1`; integrate termwise (`intervalIntegral.integral_finsetSum`,
`integral_pow`: `∫_{-1}^{1} sⁿ = (1 - (-1)^{n+1})/(n+1) = (1 + (-1)ⁿ)/(n+1)`).
This is the bridge for the kernel checker (CjChkCode), which evaluates the same sum with integer-coefficient lists.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_m_eval (k : ℕ) (y : Θ) :
    cjm k y = ∑ n ∈ Finset.range (3 * k + 1),
      ((Polynomial.C (y 0) * Polynomial.X + Polynomial.C (y 1) * Polynomial.X ^ 2 +
          Polynomial.C (y 2) * Polynomial.X ^ 3) ^ k).coeff n * ((1 + (-1) ^ n) / (2 * ((n : ℝ) + 1))) := by
  set p : Polynomial ℝ := Polynomial.C (y 0) * Polynomial.X + Polynomial.C (y 1) * Polynomial.X ^ 2 +
          Polynomial.C (y 2) * Polynomial.X ^ 3 with hp
  have hdeg1 : p.natDegree ≤ 3 := by
    rw [hp]; compute_degree
  have hdeg : (p ^ k).natDegree < 3 * k + 1 := by
    have := Polynomial.natDegree_pow_le (p := p) (n := k)
    nlinarith
  have hev : ∀ s : ℝ, cdPhi y s ^ k = ∑ n ∈ Finset.range (3 * k + 1), (p ^ k).coeff n * s ^ n := by
    intro s
    rw [← Polynomial.eval_eq_sum_range' hdeg s, Polynomial.eval_pow, hp]
    simp [cdPhi]
  unfold cjm
  simp_rw [hev]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ (-1 : ℝ) n]
    field_simp
    ring
  · intro n _
    exact (continuous_const.mul (continuous_pow n)).intervalIntegrable _ _

end GwPaper.Cr
