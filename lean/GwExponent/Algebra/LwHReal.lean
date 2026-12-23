-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Thm H: the real-analysis core (package `LwHReal`)

Statement (`lw_thmH_real`). Let `E, V, T, A, d, n, C₁, c₁, τ` be reals with `0 ≤ V`, `0 ≤ T`, `0 ≤ A`, `0 ≤ d`, `0 < n`,
`0 < C₁`, `0 < c₁`, `0 < τ`, and
* `T ≤ A d / n` (window energy; `A = a h²` for a window of at most `a d` sample times),
* `E ≤ V (e^T - 1)` (Prop LW at `r = 1`), `E ≤ C₁ e^{-c₁ d} V (e^{2T} - 1)` (Prop LW at `r = 1/2` plus NS),
* `4 A ≤ c₁ n` and `2 A ln(C₁/τ²) ≤ c₁ n ln(1 + τ²)` (the two conditions on `n` of Thm H, written without division).
Then `E ≤ τ² V`.

Source: SIGNDET.md sect. 2, Thm H and its proof (case split at `d₁ = n ln(1 + τ²)/h²`).

Proof plan. Case split on `A * d ≤ n * Real.log (1 + τ²)`.
1. Small `d`: `T ≤ A d / n ≤ ln(1 + τ²)` (`div_le_iff₀ hn`), so `e^T - 1 ≤ τ²`
   (`Real.exp_le_exp.2`, `Real.exp_log (by positivity)`); `E ≤ V (e^T - 1) ≤ V τ²` (`mul_le_mul_of_nonneg_left`).
2. Large `d` (`n ln(1 + τ²) < A d`): then `0 < A d` (`Real.log_pos`, `n > 0`), so `0 < A`, `0 < d`.
   * `e^{2T} - 1 ≤ e^{2T} ≤ e^{c₁ d/2}`: `2T ≤ 2 A d / n ≤ c₁ d / 2` (from `4A ≤ c₁ n`: `div_le_iff₀`, `nlinarith`).
   * So `E ≤ C₁ e^{-c₁ d} V e^{c₁ d/2} = C₁ e^{-c₁ d/2} V` (`Real.exp_add`, `← Real.exp_add`, `ring_nf`).
   * `C₁ e^{-c₁ d/2} ≤ τ²`: `2 A ln(C₁/τ²) ≤ c₁ n ln(1 + τ²) < c₁ A d` (multiply the case hypothesis by `c₁ > 0`),
     divide by `A > 0`: `ln(C₁/τ²) < c₁ d / 2`; then `C₁/τ² < e^{c₁ d/2}` (`Real.lt_exp_of_log_lt` style:
     `(Real.log_lt_iff_lt_exp (by positivity)).1`), i.e. `C₁ e^{-c₁ d/2} < τ²` (`Real.exp_neg`, `div_lt_iff₀`).
   * Multiply by `V ≥ 0`.
-/

namespace GwExponent.Algebra

theorem lw_thmH_real {E V T A d n C₁ c₁ τ : ℝ} (hV : 0 ≤ V) (hT : 0 ≤ T) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hn : 0 < n) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (hTA : T ≤ A * d / n)
    (hE1 : E ≤ V * (Real.exp T - 1))
    (hE2 : E ≤ C₁ * Real.exp (-(c₁ * d)) * V * (Real.exp (2 * T) - 1))
    (hn1 : 4 * A ≤ c₁ * n)
    (hn2 : 2 * A * Real.log (C₁ / τ ^ 2) ≤ c₁ * n * Real.log (1 + τ ^ 2)) :
    E ≤ τ ^ 2 * V := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hL : 0 < Real.log (1 + τ ^ 2) := Real.log_pos (by linarith)
  rcases le_or_gt (A * d) (n * Real.log (1 + τ ^ 2)) with h | h
  · -- small `d`: `T ≤ ln (1 + τ²)`, so `e^T - 1 ≤ τ²`.
    have hT' : T ≤ Real.log (1 + τ ^ 2) := by
      have h' : A * d / n ≤ Real.log (1 + τ ^ 2) :=
        (div_le_iff₀ hn).2 (by linarith [mul_comm n (Real.log (1 + τ ^ 2))])
      linarith
    have hexp : Real.exp T - 1 ≤ τ ^ 2 := by
      have h' := Real.exp_le_exp.2 hT'
      rw [Real.exp_log (by linarith)] at h'
      linarith
    calc E ≤ V * (Real.exp T - 1) := hE1
      _ ≤ V * τ ^ 2 := mul_le_mul_of_nonneg_left hexp hV
      _ = τ ^ 2 * V := mul_comm _ _
  · -- large `d`: `A d > 0`, so `A > 0` and `d > 0`.
    have hAd : 0 < A * d := lt_trans (mul_pos hn hL) h
    have hA0 : 0 < A := by
      by_contra hc
      have hA00 : A = 0 := le_antisymm (not_lt.1 hc) hA
      simp [hA00] at hAd
    -- `2 T ≤ c₁ d / 2`, from `4 A ≤ c₁ n`.
    have h1 : T * n ≤ A * d := (le_div_iff₀ hn).1 hTA
    have h3 : 4 * T * n ≤ c₁ * d * n := by
      nlinarith [mul_le_mul_of_nonneg_right hn1 hd]
    have h5 : 4 * T ≤ c₁ * d := le_of_mul_le_mul_right h3 hn
    have h2T : 2 * T ≤ c₁ * d / 2 := by linarith
    -- `e^{2T} - 1 ≤ e^{c₁ d / 2}`.
    have hexp2 : Real.exp (2 * T) - 1 ≤ Real.exp (c₁ * d / 2) := by
      have h' := Real.exp_le_exp.2 h2T
      linarith [Real.exp_pos (2 * T)]
    have hE3 : E ≤ C₁ * Real.exp (-(c₁ * d)) * V * Real.exp (c₁ * d / 2) := by
      calc E ≤ C₁ * Real.exp (-(c₁ * d)) * V * (Real.exp (2 * T) - 1) := hE2
        _ ≤ C₁ * Real.exp (-(c₁ * d)) * V * Real.exp (c₁ * d / 2) :=
          mul_le_mul_of_nonneg_left hexp2
            (mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) hV)
    have hkey : C₁ * Real.exp (-(c₁ * d)) * V * Real.exp (c₁ * d / 2)
        = (C₁ * Real.exp (-(c₁ * d / 2))) * V := by
      have hexp : Real.exp (-(c₁ * d)) * Real.exp (c₁ * d / 2)
          = Real.exp (-(c₁ * d / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc C₁ * Real.exp (-(c₁ * d)) * V * Real.exp (c₁ * d / 2)
          = C₁ * (Real.exp (-(c₁ * d)) * Real.exp (c₁ * d / 2)) * V := by ring
        _ = (C₁ * Real.exp (-(c₁ * d / 2))) * V := by rw [hexp]
    -- `C₁ e^{-c₁ d / 2} ≤ τ²`, via `ln (C₁ / τ²) < c₁ d / 2`.
    have hC : C₁ * Real.exp (-(c₁ * d / 2)) ≤ τ ^ 2 := by
      have h6 : c₁ * (n * Real.log (1 + τ ^ 2)) < c₁ * (A * d) :=
        mul_lt_mul_of_pos_left h hc₁
      have h7 : 2 * A * Real.log (C₁ / τ ^ 2) < 2 * A * (c₁ * d / 2) := by
        nlinarith [hn2, h6]
      have hlog : Real.log (C₁ / τ ^ 2) < c₁ * d / 2 :=
        lt_of_mul_lt_mul_left h7 (by linarith)
      have h8 : C₁ / τ ^ 2 < Real.exp (c₁ * d / 2) :=
        (Real.log_lt_iff_lt_exp (div_pos hC₁ hτ2)).1 hlog
      have h9 : C₁ < Real.exp (c₁ * d / 2) * τ ^ 2 := (div_lt_iff₀ hτ2).1 h8
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    calc E ≤ C₁ * Real.exp (-(c₁ * d)) * V * Real.exp (c₁ * d / 2) := hE3
      _ = (C₁ * Real.exp (-(c₁ * d / 2))) * V := hkey
      _ ≤ τ ^ 2 * V := mul_le_mul_of_nonneg_right hC hV

end GwExponent.Algebra
