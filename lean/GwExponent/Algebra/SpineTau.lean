-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineDefs

/-!
# The chain depth `d_j` and the level `τ_j` (package `SpineTau`)

`dSp j = ⌊log₃(j/8)⌋` satisfies `1 ≤ dSp j` and `8 · 3^{dSp j} ≤ j` for `j ≥ 24`; `τ_j = tauJ c W N h j d` is
positive and `N h^j τ_j^{d/2} ≤ c √(j!) / (8 W)` (MLS Thm 4.3 proof: "immediate from the definition of tau_j when
tau_j < 1; when tau_j = 1 it is the defining inequality").

Proof plan. `dSp_spec`: `Nat.pow_log_le_self 3 (j/8 ≠ 0)` gives `3^d ≤ j/8`, then `Nat.mul_div_le`;
`1 ≤ d` from `Nat.le_log_of_pow_le` (`3 ≤ j/8`). `tauJ_pos`: `lt_min one_pos (Real.rpow_pos_of_pos …)`.
`tauJ_bound`: `X := c √(j!)/(8 W N h^j) > 0`; `τ ≤ X^{2/d}` (`min_le_right`); `√τ^d ≤ √(X^{2/d})^d = X`
(`Real.sqrt_le_sqrt`, `pow_le_pow_left`, `Real.sqrt_eq_rpow`, `Real.rpow_natCast`, `Real.rpow_mul`:
`(X^{2/d})^{1/2 · d} = X`); then `N h^j X = c √(j!)/(8W)` (`field_simp`).
-/

open Finset

namespace GwExponent.Algebra

theorem dSp_spec {j : ℕ} (hj : 24 ≤ j) : 1 ≤ dSp j ∧ 8 * 3 ^ dSp j ≤ j := by
  have hq : 3 ≤ j / 8 := by omega
  have hne : j / 8 ≠ 0 := by omega
  have hpow : 3 ^ dSp j ≤ j / 8 := Nat.pow_log_le_self 3 hne
  refine ⟨?_, ?_⟩
  · unfold dSp
    apply Nat.le_log_of_pow_le (by norm_num)
    simpa using hq
  · calc 8 * 3 ^ dSp j ≤ 8 * (j / 8) := Nat.mul_le_mul_left 8 hpow
      _ ≤ j := Nat.mul_div_le j 8

theorem tauJ_pos {c W N h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h) (j d : ℕ) :
    0 < tauJ c W N h j d := by
  unfold tauJ
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hs : 0 < Real.sqrt (j.factorial : ℝ) := Real.sqrt_pos.mpr hf
  have hX : 0 < c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j) := by
    apply div_pos (mul_pos hc hs)
    positivity
  exact lt_min one_pos (Real.rpow_pos_of_pos hX _)

theorem tauJ_bound {c W N h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h) {j d : ℕ} (hd : 1 ≤ d) :
    N * h ^ j * Real.sqrt (tauJ c W N h j d) ^ d ≤ c * Real.sqrt (j.factorial : ℝ) / (8 * W) := by
  set X : ℝ := c * Real.sqrt (j.factorial : ℝ) / (8 * W * N * h ^ j) with hXdef
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hs : 0 < Real.sqrt (j.factorial : ℝ) := Real.sqrt_pos.mpr hf
  have hXpos : 0 < X := by
    apply div_pos (mul_pos hc hs)
    positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hτpos : 0 < tauJ c W N h j d := tauJ_pos hc hW hN hh j d
  have hτle : tauJ c W N h j d ≤ X ^ ((2 : ℝ) / d) := min_le_right _ _
  have hsq : Real.sqrt (tauJ c W N h j d) ≤ Real.sqrt (X ^ ((2 : ℝ) / d)) := Real.sqrt_le_sqrt hτle
  have hpow : Real.sqrt (tauJ c W N h j d) ^ d ≤ (Real.sqrt (X ^ ((2 : ℝ) / d))) ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq d
  have key : (Real.sqrt (X ^ ((2 : ℝ) / d))) ^ d = X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (Real.rpow_pos_of_pos hXpos _)),
      ← Real.rpow_mul (le_of_lt hXpos)]
    have hexp : (2 : ℝ) / d * (1 / 2 * (d : ℝ)) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  have hNX : N * h ^ j * X = c * Real.sqrt (j.factorial : ℝ) / (8 * W) := by
    rw [hXdef]
    field_simp
  calc N * h ^ j * Real.sqrt (tauJ c W N h j d) ^ d ≤ N * h ^ j * X := by
        apply mul_le_mul_of_nonneg_left (hpow.trans (le_of_eq key))
        positivity
    _ = c * Real.sqrt (j.factorial : ℝ) / (8 * W) := hNX

end GwExponent.Algebra
