-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaDefs
import GwPaper.TaD4PolyA

/-!
# Ta package `TaD4Near`: `sin²(πx) · taS4 x ≥ 80/9` on `[3/10, 1/2]`

## Proof plan
`u := 1/2 - x ∈ [0, 1/5]`.
1. `sin(π x) = cos(π u)` (`π x = π/2 - π u`, `Real.sin_pi_div_two_sub`).
2. `cos(π u) ≥ 1 - (π u)²/2` (`Real.one_sub_sq_div_two_le_cos`) `≥ 1 - 9.8697 u²/2` because `π² < 9.8697`
   (`Real.pi_lt_d6 : π < 3.141593`, `Real.pi_pos`, `nlinarith`: `3.141593² = 9.86960...`), and
   `1 - 9.8697 u²/2 ≥ 1 - 9.8697/50 > 0`. Hence `cos(πu)² ≥ (1 - 9.8697 u²/2)²` (`pow_le_pow_left₀`).
3. `taS4 x = 1/(1/2-u)² + 1/(1/2+u)² + 1/(3/2-u)² + 1/(3/2+u)²` (`unfold taS4`, substitute `x = 1/2 - u`:
   `x + 1 = 3/2 - u`, `x = 1/2 - u`, `(x - 1)² = (1/2 + u)²`, `(x - 2)² = (3/2 + u)²`; `ring_nf` or `congr 1` with
   `neg_sq`); it is `> 0` (`positivity`).
4. `80/9 ≤ (1 - c u²/2)² · taS4 x ≤ cos(πu)² · taS4 x` (`ta_d4_polyA`, `mul_le_mul_of_nonneg_right`).
-/

open Real

namespace GwPaper.Ct

theorem ta_d4_near (x : ℝ) (h0 : 3 / 10 ≤ x) (h1 : x ≤ 1 / 2) :
    80 / 9 ≤ Real.sin (π * x) ^ 2 * taS4 x := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / 2 - x := ⟨_, rfl⟩
  have hx : x = 1 / 2 - u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 / 5 := by linarith
  have hsin : Real.sin (π * x) = Real.cos (π * u) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; rw [hx]; ring
  have hpi1 := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have hpi2 : π ^ 2 ≤ 98697 / 10000 := by nlinarith
  have hu2 : u ^ 2 ≤ 1 / 25 := by nlinarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := π * u)
  have hL : 1 - 98697 / 10000 * u ^ 2 / 2 ≤ Real.cos (π * u) := by
    refine le_trans ?_ hcos
    have : π ^ 2 * u ^ 2 ≤ 98697 / 10000 * u ^ 2 :=
      mul_le_mul_of_nonneg_right hpi2 (sq_nonneg u)
    rw [mul_pow]; linarith
  have hL0 : 0 ≤ 1 - 98697 / 10000 * u ^ 2 / 2 := by nlinarith
  have hsq : (1 - 98697 / 10000 * u ^ 2 / 2) ^ 2 ≤ Real.sin (π * x) ^ 2 := by
    rw [hsin]; exact pow_le_pow_left₀ hL0 hL 2
  have hS : taS4 x = 1 / (1 / 2 - u) ^ 2 + 1 / (1 / 2 + u) ^ 2 + 1 / (3 / 2 - u) ^ 2
      + 1 / (3 / 2 + u) ^ 2 := by
    unfold taS4
    rw [hx]
    have e1 : (1 / 2 - u + 1) = 3 / 2 - u := by ring
    have e2 : (1 / 2 - u - 1) ^ 2 = (1 / 2 + u) ^ 2 := by ring
    have e3 : (1 / 2 - u - 2) ^ 2 = (3 / 2 + u) ^ 2 := by ring
    rw [e1, e2, e3]; ring
  have hpos : 0 ≤ taS4 x := by
    rw [hS]
    have : 0 < 1 / 2 - u := by linarith
    have : 0 < 3 / 2 - u := by linarith
    positivity
  calc (80 / 9 : ℝ) ≤ (1 - 98697 / 10000 * u ^ 2 / 2) ^ 2 * taS4 x := by
        rw [hS]; exact ta_d4_polyA u hu0 hu1
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq hpos

end GwPaper.Ct
