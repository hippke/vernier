-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# IdNumTools (sub-part Id, group Ik): elementary exp/log tools for the threshold-size leaves

Used by the five `IdSizeLeaf*` packages (sizes of max tests over `N = 4.1177·10^22` cells).

* `id_exp_le`: `exp (A + r) ≤ 2.7182818286^A (Σ_{i<m} r^i/i! + r^m (m+1)/(m! m))` for `A ∈ ℕ`, `0 ≤ r ≤ 1`, `0 < m`
  (relative overestimate `≤ A · 5.2·10⁻¹¹ + r^m/m!`). The matching lower bound is `GwQ1.exp_lower`.
* `id_log_one_sub_le`, `id_log_one_sub_ge`: two-sided Taylor bounds of `log (1 - x)`, `0 ≤ x < 1`.
* `id_one_sub_pow_le_exp`: `(1 - S)^N ≤ exp(-N S)` for `S ≤ 1`.
* `id_pow_lt_of_log`: `c < N S` and `-c ≤ log(1 - α)` give `¬ (1 - α ≤ (1 - S)^N)` (strict reverse of
  `GwQ1.pow_ge_of_log`). Stated with `¬ ≤` on purpose: with a large numeral exponent (`nCells`), any statement of
  the form `x ^ nCells < y` on `ℝ` makes the elaborator hit `maximum recursion depth` (even `exact h`), while
  `y ≤ x ^ nCells` and `¬ (y ≤ x ^ nCells)` are fine (tested 2026-12-23).

## Proof plan
* `id_exp_le`: `rw [Real.exp_add]`; `exp A = exp 1 ^ A` (`Real.exp_one_pow` / `← Real.exp_nat_mul` with
  `(A:ℝ) = A * 1`, as in `GwQ1.exp_lower`), `exp 1 ^ A ≤ 2.7182818286 ^ A` by
  `pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le A`; `exp r ≤ …` is exactly `Real.exp_bound' hr0 hr1 hm`
  (its RHS is `Σ_{i<m} r^i/i! + r^m (m+1)/(m! m)`, the same expression; `ring_nf`/`le_of_eq` if the shape
  differs). Combine with `mul_le_mul _ _ (exp_pos r).le (by positivity)`.
* `id_log_one_sub_le/ge`: `Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) m`,
  rewrite `|x| = x`, then `abs_le.1` and `linarith` (pattern `GwQ1.log_one_sub_hundredth`).
* `id_one_sub_pow_le_exp`: `1 - S ≤ exp (-S)` (`Real.add_one_le_exp (-S)` and `linarith`), `0 ≤ 1 - S`;
  `pow_le_pow_left₀ h0 h N`; `exp (-S) ^ N = exp (N * (-S))` by `← Real.exp_nat_mul`; `ring_nf`.
* `id_pow_lt_of_log`: `not_le.2`; then (here `N` is a variable, so `<` is harmless)
  `(1-S)^N ≤ exp(-(N S)) < exp(-c) ≤ exp(log(1-α)) = 1 - α`
  (`id_one_sub_pow_le_exp`, `Real.exp_lt_exp.2 (by linarith)`, `Real.exp_le_exp.2 hlog`,
  `Real.exp_log (by linarith : 0 < 1 - α)`).
-/

open Real Finset

noncomputable section

namespace GwPaper.Ik

/-- Upper bound of `exp (A + r)` by `e < 2.7182818286` and the Taylor remainder bound. -/
theorem id_exp_le (A : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m : ℕ} (hm : 0 < m) :
    Real.exp ((A : ℝ) + r) ≤ (2.7182818286 : ℝ) ^ A *
      ((∑ i ∈ range m, r ^ i / (i.factorial : ℝ)) + r ^ m * ((m : ℝ) + 1) / ((m.factorial : ℝ) * m)) := by
  rw [Real.exp_add]
  have h1 : Real.exp (A : ℝ) ≤ (2.7182818286 : ℝ) ^ A := by
    rw [show (A : ℝ) = (A : ℝ) * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le A
  have h2 : Real.exp r ≤ (∑ i ∈ range m, r ^ i / (i.factorial : ℝ)) +
      r ^ m * ((m : ℝ) + 1) / ((m.factorial : ℝ) * m) :=
    Real.exp_bound' hr0 hr1 hm
  exact mul_le_mul h1 h2 (Real.exp_pos r).le (by positivity)

/-- Upper Taylor bound of `log (1 - x)`. -/
theorem id_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    Real.log (1 - x) ≤ -(∑ i ∈ range m, x ^ (i + 1) / ((i : ℝ) + 1)) + x ^ (m + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_nonneg hx0]; exact hx1) m
  rw [abs_of_nonneg hx0] at h
  linarith [(abs_le.1 h).2]

/-- Lower Taylor bound of `log (1 - x)`. -/
theorem id_log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    -(∑ i ∈ range m, x ^ (i + 1) / ((i : ℝ) + 1)) - x ^ (m + 1) / (1 - x) ≤ Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_nonneg hx0]; exact hx1) m
  rw [abs_of_nonneg hx0] at h
  linarith [(abs_le.1 h).1]

/-- `(1 - S)^N ≤ exp(-N S)`. -/
theorem id_one_sub_pow_le_exp {S : ℝ} (hS1 : S ≤ 1) (N : ℕ) :
    (1 - S) ^ N ≤ Real.exp (-((N : ℝ) * S)) := by
  have h0 : 0 ≤ 1 - S := by linarith
  have h1 : 1 - S ≤ Real.exp (-S) := by
    have := Real.add_one_le_exp (-S)
    linarith
  calc (1 - S) ^ N ≤ (Real.exp (-S)) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = Real.exp (-((N : ℝ) * S)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

/-- Strict size criterion: `c < N S` and `-c ≤ log (1 - α)` give `(1 - S)^N < 1 - α`, stated as `¬ ≤`. -/
theorem id_pow_lt_of_log (N : ℕ) {S c α : ℝ} (hS1 : S ≤ 1) (hα1 : α < 1)
    (hc : c < (N : ℝ) * S) (hlog : -c ≤ Real.log (1 - α)) : ¬ (1 - α ≤ (1 - S) ^ N) := by
  intro h
  have hpow := id_one_sub_pow_le_exp hS1 N
  have hlt : Real.exp (-((N : ℝ) * S)) < Real.exp (-c) := Real.exp_lt_exp.2 (by linarith)
  have hl : Real.exp (-c) ≤ Real.exp (Real.log (1 - α)) := Real.exp_le_exp.2 hlog
  rw [Real.exp_log (by linarith : (0 : ℝ) < 1 - α)] at hl
  linarith

end GwPaper.Ik
