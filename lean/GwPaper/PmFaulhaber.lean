-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmFaulhaber: power sums `Σ_{k<N} k^p`, `p ≤ 4`, over the reals

Used for the semicoherent metric (mean over segments of polynomial entries).

Proof plan: each by `induction N with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring`.

Helper lemmas: `private` or prefix `pmFaul_`.
-/

noncomputable section

namespace GwPaper.Pm

theorem sum_range_pow0 (N : ℕ) : ∑ k ∈ Finset.range N, (1 : ℝ) = N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_pow1 (N : ℕ) : ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_pow2 (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 = (N : ℝ) * (N - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_pow3 (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 3 = ((N : ℝ) * (N - 1) / 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_pow4 (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) ^ 4 = (N : ℝ) * (N - 1) * (2 * N - 1) * (3 * N ^ 2 - 3 * N - 1) / 30 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

end GwPaper.Pm
