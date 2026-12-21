-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Abel summation and layer-cake bounds: the Abel-summation and layer-cake steps of the Abel-summation and layer-cake bounds. Pure finite-sum algebra plus one interval-integral step.
Indices are 1-based as in the paper: stages k = 1, ..., K, template counts `N k`,
fractional volumes `f k`, tails `F k = ∑_{j ∈ (k, K]} f j`.
-/
import Mathlib

namespace GwTradeoff

open Finset

/-- Telescoping over `[1, K + 1)`. -/
theorem sum_Ico_one_sub_telescope (N : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Ico 1 (K + 1), (N (k + 1) - N k) = N (K + 1) - N 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Ico_succ_top (by omega), ih]
    ring

/-- The tail sums `∑_{j ∈ (k, K]}` of a sum over `(k, K + 1]` split off the last term. -/
theorem sum_Ioc_succ_top' (f : ℕ → ℝ) {k K : ℕ} (hk : k ≤ K) :
    ∑ j ∈ Ioc k (K + 1), f j = ∑ j ∈ Ioc k K, f j + f (K + 1) :=
  sum_Ioc_succ_top hk f

/-- **Abel summation (Abel summation step).** With tails `F k = ∑_{j ∈ (k, K]} f j`,
`∑_{k=1}^K N_k f_k = N_1 F(0) + ∑_{k=1}^{K-1} (N_{k+1} - N_k) F(k)`.
No hypothesis: this is an identity for arbitrary real sequences. -/
theorem abel_identity (N f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, N k * f k =
      N 1 * ∑ j ∈ Ioc 0 K, f j +
        ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * ∑ j ∈ Ioc k K, f j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Ioc_succ_top' f (Nat.zero_le K)]
    -- split every tail sum in the second sum
    have hsplit : ∑ k ∈ Ico 1 (K + 1), (N (k + 1) - N k) * ∑ j ∈ Ioc k (K + 1), f j =
        ∑ k ∈ Ico 1 (K + 1), (N (k + 1) - N k) * ∑ j ∈ Ioc k K, f j +
          (∑ k ∈ Ico 1 (K + 1), (N (k + 1) - N k)) * f (K + 1) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_Ioc_succ_top' f (by simp at hk; omega)]
      ring
    have hlast : ∑ k ∈ Ico 1 (K + 1), (N (k + 1) - N k) * ∑ j ∈ Ioc k K, f j =
        ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * ∑ j ∈ Ioc k K, f j := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK; simp
      · rw [sum_Ico_succ_top (by omega)]
        simp
    rw [hsplit, hlast, sum_Ico_one_sub_telescope]
    ring

/-- **Abel lower bound (Abel lower bound step).** If the template counts are nonnegative
and non-decreasing (`0 ≤ N_1 ≤ N_2 ≤ ... ≤ N_K`) and every tail `F(k) = ∑_{j ∈ (k, K]} f j`,
`k = 0, ..., K - 1`, is at least `a k`, then
`∑_{k=1}^K N_k f_k ≥ N_1 a_0 + ∑_{k=1}^{K-1} (N_{k+1} - N_k) a_k`.
The `f k` need not be nonnegative. `1 ≤ K` is needed, otherwise the left side `N_1 a_0` is not
controlled. -/
theorem abel_lower_bound (N f a : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K) (hN1 : 0 ≤ N 1)
    (hN : ∀ k ∈ Ico 1 K, N k ≤ N (k + 1))
    (ha : ∀ k < K, a k ≤ ∑ j ∈ Ioc k K, f j) :
    N 1 * a 0 + ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * a k ≤ ∑ k ∈ Icc 1 K, N k * f k := by
  rw [abel_identity]
  have h1 : ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * a k ≤
      ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * ∑ j ∈ Ioc k K, f j :=
    sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (ha k (by simp at hk; omega)) (sub_nonneg.2 (hN k hk))
  have h2 := mul_le_mul_of_nonneg_left (ha 0 (by omega)) hN1
  linarith

/-- Telescoping of the tails of the increments `a (j - 1) - a j` over `(k, K]`. -/
theorem sum_Ioc_pred_sub (a : ℕ → ℝ) {k K : ℕ} (hk : k ≤ K) :
    ∑ j ∈ Ioc k K, (a (j - 1) - a j) = a k - a K := by
  induction K, hk using Nat.le_induction with
  | base => simp
  | succ K hkK ih =>
    rw [sum_Ioc_succ_top hkK, ih]
    simp

/-- **Layer-cake rewriting (Layer-cake step).** If `a K = 0`, the Abel sum equals
`∑_{k=1}^K N_k (a_{k-1} - a_k)`. Identity for arbitrary real sequences. -/
theorem abel_eq_layer_sum (N a : ℕ → ℝ) (K : ℕ) (haK : a K = 0) :
    N 1 * a 0 + ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * a k =
      ∑ k ∈ Icc 1 K, N k * (a (k - 1) - a k) := by
  rw [abel_identity N (fun j => a (j - 1) - a j) K, sum_Ioc_pred_sub a (Nat.zero_le K), haK]
  congr 1
  · ring
  · refine sum_congr rfl fun k hk => ?_
    rw [sum_Ioc_pred_sub a (by simp at hk; omega), haK, sub_zero]

/-- Integrability on the union of the layers. -/
theorem intervalIntegrable_chain (a : ℕ → ℝ) (g : ℝ → ℝ) (K : ℕ)
    (hint : ∀ k ∈ Icc 1 K, IntervalIntegrable g MeasureTheory.volume (a k) (a (k - 1))) :
    IntervalIntegrable g MeasureTheory.volume (a K) (a 0) := by
  induction K with
  | zero => exact IntervalIntegrable.refl
  | succ K ih =>
    have h1 : IntervalIntegrable g MeasureTheory.volume (a (K + 1)) (a K) := by
      simpa using hint (K + 1) (by simp)
    exact h1.trans (ih fun k hk => hint k (by simp at hk ⊢; omega))

/-- **Layer-cake integral bound (Layer-cake step).** For a non-increasing sequence
`a_0 ≥ a_1 ≥ ... ≥ a_K` and a function `g` with `g ≤ N_k` on every open layer
`(a_k, a_{k-1})`, integrable on each layer, `∫_{a_K}^{a_0} g ≤ ∑_{k=1}^K N_k (a_{k-1} - a_k)`.
(Typical use: `g = N_min(·, rho)`, `a_K = 0`.) -/
theorem integral_le_layer_sum (N a : ℕ → ℝ) (g : ℝ → ℝ) (K : ℕ)
    (ha : ∀ k < K, a (k + 1) ≤ a k)
    (hg : ∀ k ∈ Icc 1 K, ∀ x ∈ Set.Ioo (a k) (a (k - 1)), g x ≤ N k)
    (hint : ∀ k ∈ Icc 1 K, IntervalIntegrable g MeasureTheory.volume (a k) (a (k - 1))) :
    ∫ x in a K..a 0, g x ≤ ∑ k ∈ Icc 1 K, N k * (a (k - 1) - a k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have ih' := ih (fun k hk => ha k (by omega))
      (fun k hk => hg k (by simp at hk ⊢; omega))
      (fun k hk => hint k (by simp at hk ⊢; omega))
    have hI : IntervalIntegrable g MeasureTheory.volume (a (K + 1)) (a K) := by
      simpa using hint (K + 1) (by simp)
    have hIK : IntervalIntegrable g MeasureTheory.volume (a K) (a 0) :=
      intervalIntegrable_chain a g K (fun k hk => hint k (by simp at hk ⊢; omega))
    rw [← intervalIntegral.integral_add_adjacent_intervals hI hIK, sum_Icc_succ_top (by omega)]
    have hstep : ∫ x in a (K + 1)..a K, g x ≤ N (K + 1) * (a K - a (K + 1)) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo (ha K (by omega)) hI
        (intervalIntegrable_const (c := N (K + 1)))
        (fun x hx => hg (K + 1) (by simp) x (by simpa using hx))
      simpa [intervalIntegral.integral_const, mul_comm] using this
    simp only [Nat.add_sub_cancel] at hstep ⊢
    linarith

/-- **Combined C3 statement (Combined Abel and layer-cake algebraic bound).** Expected null cost
`∑ N_k f_k`, tails `F(k) ≥ a_k` for `k < K`, non-decreasing nonnegative template counts,
non-increasing `a` with `a_K = 0`, and `g ≤ N_k` on every layer: then
`∫_0^{a_0} g ≤ N_1 a_0 + ∑_{k=1}^{K-1} (N_{k+1} - N_k) a_k ≤ ∑_{k=1}^K N_k f_k`. -/
theorem layer_cake_lower_bound (N f a : ℕ → ℝ) (g : ℝ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hN1 : 0 ≤ N 1) (hN : ∀ k ∈ Ico 1 K, N k ≤ N (k + 1))
    (hF : ∀ k < K, a k ≤ ∑ j ∈ Ioc k K, f j)
    (ha : ∀ k < K, a (k + 1) ≤ a k) (haK : a K = 0)
    (hg : ∀ k ∈ Icc 1 K, ∀ x ∈ Set.Ioo (a k) (a (k - 1)), g x ≤ N k)
    (hint : ∀ k ∈ Icc 1 K, IntervalIntegrable g MeasureTheory.volume (a k) (a (k - 1))) :
    ∫ x in (0 : ℝ)..a 0, g x ≤ N 1 * a 0 + ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * a k ∧
      N 1 * a 0 + ∑ k ∈ Ico 1 K, (N (k + 1) - N k) * a k ≤ ∑ k ∈ Icc 1 K, N k * f k := by
  refine ⟨?_, abel_lower_bound N f a K hK hN1 hN hF⟩
  rw [abel_eq_layer_sum N a K haK, ← haK]
  exact integral_le_layer_sum N a g K ha hg hint

end GwTradeoff

#print axioms GwTradeoff.abel_identity
#print axioms GwTradeoff.abel_lower_bound
#print axioms GwTradeoff.abel_eq_layer_sum
#print axioms GwTradeoff.integral_le_layer_sum
#print axioms GwTradeoff.layer_cake_lower_bound
