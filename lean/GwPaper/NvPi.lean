-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvRound

/-!
# Nv: enclosure of `π`

`ivPi p` encloses `π` (precision limited to the 20 digits of `Real.pi_gt_d20`, `Real.pi_lt_d20`).

Proof plan. Unfold `ivPi Mem`. Lower: `fdiv_le` gives
`fdiv(314159265358979323846·2^p, 10^20) ≤ 314159265358979323846·2^p/10^20`; divide by `2^p`
(`sc_int_eq`, `field_simp`) and compare with `Real.pi_gt_d20` (`norm_num` turns the decimal literal
`3.14159265358979323846` into `314159265358979323846/10^20`). Upper: `le_cdiv` and `Real.pi_lt_d20`.
-/

open Real

namespace GwPaper.Nv

theorem mem_ivPi (p : ℕ) : Mem p (ivPi p) Real.pi := by
  unfold ivPi Mem
  dsimp only
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have hsc : (((sc p : ℕ) : ℤ) : ℝ) = 2 ^ p := sc_int_eq p
  have hA : (314159265358979323846 : ℝ) / 10 ^ 20 ≤ Real.pi := by
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have hB : Real.pi ≤ (314159265358979323847 : ℝ) / 10 ^ 20 := by
    have := Real.pi_lt_d20
    norm_num at this ⊢
    linarith
  have keyA : (((314159265358979323846 : ℤ) : ℝ) * 2 ^ p) / ((10 ^ 20 : ℕ) : ℝ)
      = (314159265358979323846 / 10 ^ 20 : ℝ) * 2 ^ p := by
    push_cast
    ring
  have keyB : (((314159265358979323847 : ℤ) : ℝ) * 2 ^ p) / ((10 ^ 20 : ℕ) : ℝ)
      = (314159265358979323847 / 10 ^ 20 : ℝ) * 2 ^ p := by
    push_cast
    ring
  constructor
  · have h := fdiv_le (314159265358979323846 * (sc p : ℤ)) (b := 10 ^ 20) (by norm_num)
    rw [Int.cast_mul, hsc, keyA] at h
    rw [div_le_iff₀ hp]
    exact le_trans h (mul_le_mul_of_nonneg_right hA hp.le)
  · have h := le_cdiv (314159265358979323847 * (sc p : ℤ)) (b := 10 ^ 20) (by norm_num)
    rw [Int.cast_mul, hsc, keyB] at h
    rw [le_div_iff₀ hp]
    exact le_trans (mul_le_mul_of_nonneg_right hB hp.le) h

end GwPaper.Nv
