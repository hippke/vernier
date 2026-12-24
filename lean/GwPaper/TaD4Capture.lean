-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaD4Ratio
import GwPaper.TaD4Ident
import GwPaper.TaD4Near
import GwPaper.TaD4Far

/-!
# Ta package `TaD4Capture`: the 4-tap capture bound `80/(9π²)`

* `ta_d4_sinc_sum`: `80/(9π²) ≤ Σ_{m<4} sincN (del - (m-1))²` for `0 ≤ del < 1` (minimum at `del = 1/2`, equality).
* `ta_d4_capture_core` (= `TaMain.ta_d4_capture`).
Numerics: grid minimum `0.900632743487...` = `80/(9π²)` at `del = 1/2`; region split and polynomial checks
in exact arithmetic.

## Proof plan
* `ta_d4_sinc_sum`: case `del = 0`: `ta_d4_sum_zero` and `80/(9π²) ≤ 1` (`π² ≥ 9 > 80/9`, `Real.pi_gt_three`,
  `div_le_one`). Case `0 < del < 1`: `ta_d4_sum_eq` rewrites the sum as `sin(π del)²/π² · taS4 del`; it suffices
  that `80/9 ≤ sin(π del)² · taS4 del` (`div_le_iff`, `mul_comm`, `π² > 0`). Let `x = del` if `del ≤ 1/2`, else
  `x = 1 - del` (then `sin(π(1 - del)) = sin(π del)` by `Real.sin_pi_sub`, and `taS4 (1 - del) = taS4 del` by
  `ta_taS4_symm`). For `x ∈ (0, 1/2]`: `x ≤ 3/10` ⟹ `ta_d4_far`, else `ta_d4_near`.
* `ta_d4_capture_core`: `le_trans (ta_d4_sinc_sum del h0 h1) (ta_d4_ratio n hn del h0 h1)`.
-/

open Real Finset

namespace GwPaper.Ct

/-- Near/far split on `(0, 1/2]`. -/
private lemma ta_d4cap_half (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    80 / 9 ≤ Real.sin (π * x) ^ 2 * taS4 x := by
  rcases le_total x (3 / 10) with h | h
  · exact ta_d4_far x h0 h
  · exact ta_d4_near x h h1

theorem ta_d4_sinc_sum (del : ℝ) (h0 : 0 ≤ del) (h1 : del < 1) :
    80 / (9 * π ^ 2) ≤ ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hp2 : 0 < π ^ 2 := by positivity
  rcases h0.eq_or_lt with h | h
  · subst h
    rw [ta_d4_sum_zero, div_le_one (by positivity)]
    nlinarith
  · rw [ta_d4_sum_eq del h h1]
    have hk : 80 / 9 ≤ Real.sin (π * del) ^ 2 * taS4 del := by
      rcases le_total del (1 / 2) with hd | hd
      · exact ta_d4cap_half del h hd
      · have hsym := ta_d4cap_half (1 - del) (by linarith) (by linarith)
        have e1 : Real.sin (π * (1 - del)) = Real.sin (π * del) := by
          rw [show π * (1 - del) = π - π * del by ring, Real.sin_pi_sub]
        rw [e1, ta_taS4_symm] at hsym
        exact hsym
    have e : Real.sin (π * del) ^ 2 / π ^ 2 * taS4 del
        = Real.sin (π * del) ^ 2 * taS4 del / π ^ 2 := by ring
    rw [e]
    calc 80 / (9 * π ^ 2) = (80 / 9) / π ^ 2 := (div_div 80 9 (π ^ 2)).symm
      _ ≤ Real.sin (π * del) ^ 2 * taS4 del / π ^ 2 := by gcongr

theorem ta_d4_capture_core (n : ℕ) (hn : 4 ≤ n) (del : ℝ) (h0 : 0 ≤ del) (h1 : del < 1) :
    80 / (9 * π ^ 2) ≤
      (∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) * dirN n (del - ((m : ℝ) - 1))) ^ 2 /
        ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 := by
  exact le_trans (ta_d4_sinc_sum del h0 h1) (ta_d4_ratio n hn del h0 h1)

end GwPaper.Ct
