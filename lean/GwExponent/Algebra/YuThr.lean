-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuDefs

/-!
# Part Yu, package `YuThr`: threshold arithmetic

Source: THEOREM.md sect. 8 ("a union bound over O(T^6) power tests costs a threshold O(log T)"), made explicit.
Notation: `t₀ = max 1 (log (2N/α))`, so `yuThr α N = 4 t₀ + 1`; `t₁ = max 1 (log (4/(1-π)))`.

Statements.
* `yu_null_arith`: `M · 2 e^{-t₀} ≤ α` for `0 ≤ M ≤ N`, `N > 0`, `α > 0` (union bound over at most `N` gates).
* `yu_miss_arith1`: `2 e^{-t₁} ≤ (1-π)/2` for `0 ≤ π < 1`.
* `yu_miss_arith2`: `e^{-ν/32} ≤ (1-π)/2` if `32 log(2/(1-π)) ≤ ν`.
* `yu_req_ge`: `2 (yuThr α N + 4 t₁) ≤ yuReq α π N`, `32 log(2/(1-π)) ≤ yuReq α π N`, `0 < yuReq α π N`.

Proof plan.
* `null`: `e^{-t₀} ≤ e^{-log(2N/α)} = α/(2N)` (`Real.exp_le_exp`, `le_max_right`, `Real.exp_neg`, `Real.exp_log`
  with `0 < 2N/α`); then `M · 2 · α/(2N) ≤ N · 2 · α/(2N) = α` (`mul_le_mul_of_nonneg_right`, `field_simp`).
* `miss1`: same with `e^{-t₁} ≤ e^{-log(4/(1-π))} = (1-π)/4` (`0 < 1-π`).
* `miss2`: `e^{-ν/32} ≤ e^{-log(2/(1-π))} = (1-π)/2` (`Real.exp_le_exp.2`, `linarith`, `Real.exp_neg`, `Real.exp_log`).
* `req_ge`: unfold `yuReq`; `log(2/(1-π)) ≥ 0` since `2/(1-π) ≥ 1` (`Real.log_nonneg`, `le_div_iff₀`), `t₁ ≥ 1`,
  `yuThr ≥ 5` (`le_max_left`); `linarith`/`nlinarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- `exp (-max 1 (log y)) ≤ 1 / y` for `y > 0`: the max only makes the exponent smaller, and
`exp (-log y) = 1 / y`. -/
private lemma yu_exp_neg_max_le {y : ℝ} (hy : 0 < y) :
    Real.exp (-max 1 (Real.log y)) ≤ 1 / y := by
  have h1 : -max 1 (Real.log y) ≤ -Real.log y := neg_le_neg (le_max_right _ _)
  calc Real.exp (-max 1 (Real.log y)) ≤ Real.exp (-Real.log y) := Real.exp_le_exp.2 h1
    _ = 1 / y := by rw [Real.exp_neg, Real.exp_log hy, one_div]

theorem yu_null_arith {α N M : ℝ} (hα : 0 < α) (hN : 0 < N) (hM0 : 0 ≤ M) (hM : M ≤ N) :
    M * (2 * Real.exp (-max 1 (Real.log (2 * N / α)))) ≤ α := by
  have hy : 0 < 2 * N / α := by positivity
  have he := yu_exp_neg_max_le hy
  have h2 : 2 * Real.exp (-max 1 (Real.log (2 * N / α))) ≤ 2 * (1 / (2 * N / α)) := by
    linarith
  have h3 : M * (2 * Real.exp (-max 1 (Real.log (2 * N / α)))) ≤
      N * (2 * Real.exp (-max 1 (Real.log (2 * N / α)))) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  have h4 : N * (2 * (1 / (2 * N / α))) = α := by
    field_simp
  have h5 : N * (2 * Real.exp (-max 1 (Real.log (2 * N / α)))) ≤ N * (2 * (1 / (2 * N / α))) :=
    mul_le_mul_of_nonneg_left h2 hN.le
  linarith

theorem yu_miss_arith1 {π : ℝ} (hπ0 : 0 ≤ π) (hπ : π < 1) :
    2 * Real.exp (-max 1 (Real.log (4 / (1 - π)))) ≤ (1 - π) / 2 := by
  have hp : 0 < 1 - π := by linarith
  have hy : 0 < 4 / (1 - π) := by positivity
  have he := yu_exp_neg_max_le hy
  have h4 : 1 / (4 / (1 - π)) = (1 - π) / 4 := by
    field_simp
  linarith

theorem yu_miss_arith2 {π ν : ℝ} (hπ0 : 0 ≤ π) (hπ : π < 1) (hν : 32 * Real.log (2 / (1 - π)) ≤ ν) :
    Real.exp (-ν / 32) ≤ (1 - π) / 2 := by
  have hp : 0 < 1 - π := by linarith
  have hy : 0 < 2 / (1 - π) := by positivity
  have h1 : -ν / 32 ≤ -Real.log (2 / (1 - π)) := by linarith
  calc Real.exp (-ν / 32) ≤ Real.exp (-Real.log (2 / (1 - π))) := Real.exp_le_exp.2 h1
    _ = (1 - π) / 2 := by rw [Real.exp_neg, Real.exp_log hy, inv_div]

theorem yu_req_ge {α π N : ℝ} (hπ0 : 0 ≤ π) (hπ : π < 1) :
    2 * (yuThr α N + 4 * max 1 (Real.log (4 / (1 - π)))) ≤ yuReq α π N ∧
      32 * Real.log (2 / (1 - π)) ≤ yuReq α π N ∧ 0 < yuReq α π N := by
  have hp : 0 < 1 - π := by linarith
  have hle : (1 : ℝ) ≤ 2 / (1 - π) := by
    rw [le_div_iff₀ hp]
    linarith
  have hL2 : 0 ≤ Real.log (2 / (1 - π)) := Real.log_nonneg hle
  have hL1 : 1 ≤ max 1 (Real.log (4 / (1 - π))) := le_max_left _ _
  have hT : 1 ≤ max 1 (Real.log (2 * N / α)) := le_max_left _ _
  have hT0 : 0 ≤ yuThr α N := yuThr_nonneg α N
  unfold yuReq
  refine ⟨?_, ?_, ?_⟩
  · unfold yuThr at *
    linarith
  · unfold yuThr at *
    linarith
  · unfold yuThr at *
    linarith

end GwExponent.Algebra
