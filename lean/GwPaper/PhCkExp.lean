-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhNumCk
import GwPaper.PhRate

/-!
# Ph: local exponents of the Theorem S2 sample floor between the paper's checkpoints

Statements:
* `ck_log_bounds`: `211 log(294/99) ≤ 100 log 10 ≤ 212 log(294/99)` and `212 log(867/294) ≤ 100 log 10 ≤ 213 log(867/294)`.
* `ck_exponents`: for any function `m` through the checkpoints `(9.9, 10⁸)`, `(29.4, 10⁹)`, `(86.7, 10¹⁰)`:
  `2.11 ≤ localExp m 9.9 29.4 ≤ 2.12` and `2.12 ≤ localExp m 29.4 86.7 ≤ 2.13`.

This is the precise content of "the Theorem S2 data-access bound grows only as D^2.1" (paper): a local
(secant) exponent of the certified checkpoint curve, not an asymptotic theorem.

Proof plan (~120 lines):
* `ck_log_bounds`: cast `ck1_lo` etc. to `ℝ` (`Nat.cast_le`, `Nat.cast_pow`, `Nat.cast_mul`, `Nat.cast_ofNat`), divide by
  `99^211` (`div_le_iff₀`, `div_pow`) to get `(294/99)^211 ≤ 10^100`, take `Real.log` (`Real.log_le_log`,
  `Real.log_pow`), giving `211 * log(294/99) ≤ 100 * log 10`. Same for the other three.
* `ck_exponents`: `localExp m 9.9 29.4 = (log 10⁹ - log 10⁸)/(log 29.4 - log 9.9) = log 10 / log(294/99)`
  (`Real.log_div` with `(10⁹:ℝ)/10⁸ = 10` and `(29.4:ℝ)/9.9 = 294/99` by `norm_num`); `log(294/99) > 0`
  (`Real.log_pos`, `norm_num`); then `le_div_iff₀`/`div_le_iff₀` and `ck_log_bounds`, `linarith`.
-/

noncomputable section

namespace GwPaper.Ph

private theorem ck_aux_lo (a b c : ℝ) (n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ n ≤ c * b ^ n) : (n : ℝ) * Real.log (a / b) ≤ Real.log c := by
  have hpos : 0 < b ^ n := pow_pos hb n
  have h' : (a / b) ^ n ≤ c := by
    rw [div_pow, div_le_iff₀ hpos]
    exact h
  have := Real.log_le_log (pow_pos (div_pos ha hb) n) h'
  rwa [Real.log_pow] at this

private theorem ck_aux_hi (a b c : ℝ) (n : ℕ) (hb : 0 < b) (hc : 0 < c)
    (h : c * b ^ n ≤ a ^ n) : Real.log c ≤ (n : ℝ) * Real.log (a / b) := by
  have hpos : 0 < b ^ n := pow_pos hb n
  have h' : c ≤ (a / b) ^ n := by
    rw [div_pow, le_div_iff₀ hpos]
    exact h
  have := Real.log_le_log hc h'
  rwa [Real.log_pow] at this

theorem ck_log_bounds :
    (211 * Real.log (294 / 99) ≤ 100 * Real.log 10 ∧ 100 * Real.log 10 ≤ 212 * Real.log (294 / 99)) ∧
      (212 * Real.log (867 / 294) ≤ 100 * Real.log 10 ∧ 100 * Real.log 10 ≤ 213 * Real.log (867 / 294)) := by
  have A1 : (294 : ℝ) ^ 211 ≤ 10 ^ 100 * 99 ^ 211 := by exact_mod_cast ck1_lo
  have A2 : (10 : ℝ) ^ 100 * 99 ^ 212 ≤ 294 ^ 212 := by exact_mod_cast ck1_hi
  have A3 : (867 : ℝ) ^ 212 ≤ 10 ^ 100 * 294 ^ 212 := by exact_mod_cast ck2_lo
  have A4 : (10 : ℝ) ^ 100 * 294 ^ 213 ≤ 867 ^ 213 := by exact_mod_cast ck2_hi
  have L1 := ck_aux_lo (294 : ℝ) 99 (10 ^ 100) 211 (by norm_num) (by norm_num) A1
  have L2 := ck_aux_hi (294 : ℝ) 99 (10 ^ 100) 212 (by norm_num) (by norm_num) A2
  have L3 := ck_aux_lo (867 : ℝ) 294 (10 ^ 100) 212 (by norm_num) (by norm_num) A3
  have L4 := ck_aux_hi (867 : ℝ) 294 (10 ^ 100) 213 (by norm_num) (by norm_num) A4
  rw [Real.log_pow] at L1 L2 L3 L4
  push_cast at L1 L2 L3 L4
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem ck_exponents (m : ℝ → ℝ) (h1 : m 9.9 = 1e8) (h2 : m 29.4 = 1e9) (h3 : m 86.7 = 1e10) :
    (2.11 ≤ localExp m 9.9 29.4 ∧ localExp m 9.9 29.4 ≤ 2.12) ∧
      (2.12 ≤ localExp m 29.4 86.7 ∧ localExp m 29.4 86.7 ≤ 2.13) := by
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := ck_log_bounds
  have e8 : (1e8 : ℝ) = 10 ^ 8 := by norm_num
  have e9 : (1e9 : ℝ) = 10 ^ 9 := by norm_num
  have e10 : (1e10 : ℝ) = 10 ^ 10 := by norm_num
  have hD1 : Real.log (29.4 : ℝ) - Real.log (9.9 : ℝ) = Real.log (294 / 99) := by
    rw [← Real.log_div (by norm_num : (29.4 : ℝ) ≠ 0) (by norm_num : (9.9 : ℝ) ≠ 0)]
    congr 1
    norm_num
  have hD2 : Real.log (86.7 : ℝ) - Real.log (29.4 : ℝ) = Real.log (867 / 294) := by
    rw [← Real.log_div (by norm_num : (86.7 : ℝ) ≠ 0) (by norm_num : (29.4 : ℝ) ≠ 0)]
    congr 1
    norm_num
  have hLog1 : 0 < Real.log (294 / 99 : ℝ) := Real.log_pos (by norm_num)
  have hLog2 : 0 < Real.log (867 / 294 : ℝ) := Real.log_pos (by norm_num)
  have X1 : localExp m 9.9 29.4 = Real.log 10 / Real.log (294 / 99) := by
    unfold localExp
    rw [h1, h2, e8, e9, Real.log_pow, Real.log_pow, hD1]
    congr 1
    push_cast
    ring
  have X2 : localExp m 29.4 86.7 = Real.log 10 / Real.log (867 / 294) := by
    unfold localExp
    rw [h2, h3, e9, e10, Real.log_pow, Real.log_pow, hD2]
    congr 1
    push_cast
    ring
  have q1 : (2.11 : ℝ) = 211 / 100 := by norm_num
  have q2 : (2.12 : ℝ) = 212 / 100 := by norm_num
  have q3 : (2.13 : ℝ) = 213 / 100 := by norm_num
  rw [X1, X2, q1, q2, q3]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hLog1]
    linarith
  · rw [div_le_iff₀ hLog1]
    linarith
  · rw [le_div_iff₀ hLog2]
    linarith
  · rw [div_le_iff₀ hLog2]
    linarith

end GwPaper.Ph
