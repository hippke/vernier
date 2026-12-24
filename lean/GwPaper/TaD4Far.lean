-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaDefs
import GwPaper.TaD4PolyB

/-!
# Ta package `TaD4Far`: `sin²(πx) · taS4 x ≥ 80/9` on `(0, 3/10]`

## Proof plan
1. `sin(πx) ≥ πx - (πx)³/6 = πx (1 - π² x²/6)` (`Real.sin_ge_sub_cube`, `0 ≤ πx`) `≥ πx (1 - 9.8697 x²/6) ≥ 0`
   (`π² < 9.8697` from `Real.pi_lt_d6`; `9.8697 · 0.09/6 < 1`). Square: `sin(πx)² ≥ π² x² (1 - 9.8697x²/6)²`
   (`pow_le_pow_left₀`, `mul_pow`).
2. `taS4 x = 1/x² + R`, `R = 1/(x+1)² + 1/(x-1)² + 1/(x-2)² ≥ 0` (`unfold taS4; ring`).
3. `sin² · taS4 ≥ π² x² (..)² (1/x² + R) = π² (..)² (1 + x² R)` (`field_simp`, `x ≠ 0`)
   `≥ 9.8696 (..)² (1 + x² R)` (`π² > 9.8696` from `Real.pi_gt_d6 : 3.141592 < π`) `≥ 80/9` (`ta_d4_polyB`).
-/

open Real

namespace GwPaper.Ct

theorem ta_d4_far (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 3 / 10) :
    80 / 9 ≤ Real.sin (π * x) ^ 2 * taS4 x := by
  have hpl : π < 3.141593 := Real.pi_lt_d6
  have hpg : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hp0 : 0 < π := Real.pi_pos
  have hpi2 : π ^ 2 < 98697 / 10000 := by nlinarith
  have hpi2' : 98696 / 10000 < π ^ 2 := by nlinarith
  have hx2 : x ^ 2 ≤ 9 / 100 := by nlinarith
  set c : ℝ := 1 - 98697 / 10000 * x ^ 2 / 6 with hc
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith
  have hcle : c ≤ 1 - π ^ 2 * x ^ 2 / 6 := by rw [hc]; nlinarith [sq_nonneg x]
  have hsin : π * x * c ≤ Real.sin (π * x) := by
    have := Real.sin_ge_sub_cube (x := π * x) (by positivity)
    have h2 : π * x * c ≤ π * x - (π * x) ^ 3 / 6 := by
      have : π * x - (π * x) ^ 3 / 6 = π * x * (1 - π ^ 2 * x ^ 2 / 6) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcle (by positivity)
    linarith
  have hsq : (π * x * c) ^ 2 ≤ Real.sin (π * x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hS : taS4 x = 1 / x ^ 2 + (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2) := by
    unfold taS4; ring
  have hR : 0 ≤ 1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2 := by positivity
  have hS0 : 0 ≤ taS4 x := by rw [hS]; positivity
  have h3 := ta_d4_polyB x h0 h1
  have hx0 : x ≠ 0 := h0.ne'
  have key : (π * x * c) ^ 2 * taS4 x =
      π ^ 2 * c ^ 2 * (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) := by
    rw [hS]; field_simp
  calc (80 / 9 : ℝ) ≤ 98696 / 10000 * c ^ 2 *
        (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) := h3
    _ ≤ π ^ 2 * c ^ 2 *
        (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) := by
        have hq : 0 ≤ c ^ 2 *
          (1 + x ^ 2 * (1 / (x + 1) ^ 2 + 1 / (x - 1) ^ 2 + 1 / (x - 2) ^ 2)) := by positivity
        nlinarith
    _ = (π * x * c) ^ 2 * taS4 x := key.symm
    _ ≤ Real.sin (π * x) ^ 2 * taS4 x := mul_le_mul_of_nonneg_right hsq hS0

end GwPaper.Ct
