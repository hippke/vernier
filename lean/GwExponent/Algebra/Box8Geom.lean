-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): the dyadic double sum

Difficulty: easy.

Statement: for `n ≥ 1`, `∑_{i ≤ log₂ n} ∑_{j < i} 4^j/2^i ≤ 2n/3`.

Plan: `∑_{j<i} 4^j = (4^i - 1)/3 ≤ 4^i/3` (`geom_sum_eq` or induction with `Finset.sum_range_succ`),
so the inner sum is `≤ 2^i/3` (`4^i = 2^i · 2^i`). `∑_{i<L+1} 2^i = 2^{L+1} - 1 ≤ 2 · 2^L`
and `2^L ≤ n` for `L = Nat.log 2 n` (`Nat.pow_log_le_self`, cast with `Nat.cast_pow`,
`Nat.cast_le`).
-/

open Finset

namespace GwExponent.Algebra

/-- Geometric sum `∑_{j<i} 4^j ≤ 4^i/3`, by induction on `i`. -/
private lemma geom4_sum_le (i : ℕ) : ∑ j ∈ range i, (4 : ℝ) ^ j ≤ (4 : ℝ) ^ i / 3 := by
  induction i with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    linarith

/-- Inner sum `∑_{j<i} 4^j / 2^i ≤ 2^i/3`. -/
private lemma inner_le (i : ℕ) : ∑ j ∈ range i, (4 : ℝ) ^ j / (2 : ℝ) ^ i ≤ (2 : ℝ) ^ i / 3 := by
  rw [← Finset.sum_div]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [div_le_iff₀ h2]
  have h := geom4_sum_le i
  have hsq : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
    rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  calc ∑ j ∈ range i, (4 : ℝ) ^ j ≤ (4 : ℝ) ^ i / 3 := h
    _ = (2 : ℝ) ^ i / 3 * (2 : ℝ) ^ i := by rw [hsq]; ring

/-- Geometric sum of powers of two: `∑_{i<L+1} 2^i ≤ 2 · 2^L`. -/
private lemma pow2_sum_le (L : ℕ) : ∑ i ∈ range (L + 1), (2 : ℝ) ^ i ≤ 2 * (2 : ℝ) ^ L := by
  have key : ∀ m : ℕ, ∑ i ∈ range m, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      linarith
  have h := key (L + 1)
  rw [pow_succ] at h
  linarith

theorem geom_type_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range (Nat.log 2 n + 1), ∑ j ∈ range i, (4 : ℝ) ^ j / (2 : ℝ) ^ i ≤ 2 * (n : ℝ) / 3 := by
  set L := Nat.log 2 n with hL
  have hLn : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    have : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  calc ∑ i ∈ range (L + 1), ∑ j ∈ range i, (4 : ℝ) ^ j / (2 : ℝ) ^ i
      ≤ ∑ i ∈ range (L + 1), (2 : ℝ) ^ i / 3 :=
        Finset.sum_le_sum fun i _ => inner_le i
    _ = (∑ i ∈ range (L + 1), (2 : ℝ) ^ i) / 3 := by rw [Finset.sum_div]
    _ ≤ (2 * (2 : ℝ) ^ L) / 3 := by
        have := pow2_sum_le L
        linarith
    _ ≤ 2 * (n : ℝ) / 3 := by linarith

end GwExponent.Algebra
