-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Alias bound of the exponentially tilted DFT (compound-law step of the certificate).
`p` = pmf of the integer sum `∑ W` (finite support inside `[0, (R+1) n)`), DFT length `n`, tilt `θ ≤ 1`.
The inverse DFT of the tilted transform returns `Pt k = ∑_{r ≤ R} p (k + r n) θ^{r n}` (after
untilting by `θ^{-k}`): the circular wrap-around of the tilted pmf. This file proves that `Pt` brackets
the tail `P(∑ W ≥ j) = 1 - ∑_{k<j} p k` within `θ^n`, for every `j ≤ n`.
The DFT identity itself (convolution theorem) is standard algebra and is not formalised.
-/
import Mathlib

namespace GwQ2

open Finset

/-- Folding identity: the wrapped mass plus the first block is the total mass. -/
lemma fold_sum (p : ℕ → ℝ) (n : ℕ) : ∀ R : ℕ,
    ∑ r ∈ range R, ∑ k ∈ range n, p (k + (r + 1) * n) + ∑ s ∈ range n, p s =
      ∑ s ∈ range ((R + 1) * n), p s
  | 0 => by simp
  | R + 1 => by
    rw [sum_range_succ, add_right_comm, fold_sum p n R,
      show (R + 1 + 1) * n = (R + 1) * n + n by ring, sum_range_add]
    congr 1
    exact sum_congr rfl fun k _ => by rw [add_comm]

/-- **Alias bound.** The wrapped tilted mass is at most `θ^n`. -/
lemma alias_bound (p : ℕ → ℝ) (hp : ∀ s, 0 ≤ p s) (n R : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsum : ∑ s ∈ range ((R + 1) * n), p s ≤ 1) :
    ∑ k ∈ range n, ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n) ≤ θ ^ n := by
  have h1 : ∑ k ∈ range n, ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n) ≤
      ∑ k ∈ range n, ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ n := by
    refine sum_le_sum fun k _ => sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hp _)
    exact pow_le_pow_of_le_one hθ0 hθ1 (Nat.le_mul_of_pos_left n (Nat.succ_pos r))
  have h2 : ∑ k ∈ range n, ∑ r ∈ range R, p (k + (r + 1) * n) ≤ 1 := by
    rw [sum_comm]
    have := fold_sum p n R
    have h0 : 0 ≤ ∑ s ∈ range n, p s := sum_nonneg fun s _ => hp s
    linarith
  calc _ ≤ _ := h1
    _ = θ ^ n * ∑ k ∈ range n, ∑ r ∈ range R, p (k + (r + 1) * n) := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    _ ≤ θ ^ n * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ0 n)
    _ = θ ^ n := mul_one _

/-- **Tail bracket from the wrapped values.** With `Pt k = p k + ∑_{r<R} p (k + (r+1) n) θ^{(r+1) n}`
and total mass 1 inside `[0, (R+1) n)`, for `j ≤ n`:
`1 - ∑_{k<j} Pt k ≤ 1 - ∑_{k<j} p k ≤ 1 - ∑_{k<j} Pt k + θ^n`. -/
theorem alias_tail_bracket (p : ℕ → ℝ) (hp : ∀ s, 0 ≤ p s) (n R : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsum : ∑ s ∈ range ((R + 1) * n), p s ≤ 1) (Pt : ℕ → ℝ)
    (hPt : ∀ k < n, Pt k = p k + ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n))
    {j : ℕ} (hj : j ≤ n) :
    1 - ∑ k ∈ range j, Pt k ≤ 1 - ∑ k ∈ range j, p k ∧
      1 - ∑ k ∈ range j, p k ≤ 1 - ∑ k ∈ range j, Pt k + θ ^ n := by
  have hw : ∀ k, 0 ≤ ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n) := fun k =>
    sum_nonneg fun r _ => mul_nonneg (hp _) (pow_nonneg hθ0 _)
  have hdiff : ∑ k ∈ range j, Pt k - ∑ k ∈ range j, p k =
      ∑ k ∈ range j, ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [hPt k (lt_of_lt_of_le (mem_range.1 hk) hj)]; ring
  have hle : ∑ k ∈ range j, ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n) ≤ θ ^ n :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun k _ _ => hw k)
      (alias_bound p hp n R hθ0 hθ1 hsum)
  have hnn : 0 ≤ ∑ k ∈ range j, ∑ r ∈ range R, p (k + (r + 1) * n) * θ ^ ((r + 1) * n) :=
    sum_nonneg fun k _ => hw k
  constructor <;> linarith

end GwQ2
