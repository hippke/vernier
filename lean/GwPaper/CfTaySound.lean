-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfTaylor

/-!
# CfTaySound: soundness of `cfTay`

`cfTay dn B = ⌊2^512 · (pos - neg) / (120 B⁵)⌋` (Nat subtraction) with
`pos - neg = 120 B⁵ T₅(dn/B)`; so `cfTay dn B / 2^512 ≤ max(T₅(δ), 0) ≤ exp(-δ)`, `δ = dn/B`.

## Plan
`unfold cfTay`; `Nat.div_le` cast: `((a / b : ℕ) : ℝ) ≤ a / b` (`Nat.cast_div_le`). Case `neg ≤ pos`:
`Nat.cast_sub`, then the real identity `(pos - neg) / (120 B⁵) = T₅(dn/B)` (`field_simp; ring`) and
`cf_exp_neg_ge_taylor5 (by positivity)`. Case `pos < neg`: `Nat.sub_eq_zero_of_le`, value `0 ≤ exp`.
`cfsW = 2^512` as a real: `unfold cfsW; push_cast` (`Nat.pow` is `HPow` after `Nat.pow_eq`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfTay_sound (dn B : ℕ) (hB : 0 < B) : (cfTay dn B : ℝ) / cfsW ≤ Real.exp (-((dn : ℝ) / B)) := by
  have hW : (0:ℝ) < (cfsW : ℝ) := by
    have : 0 < cfsW := by unfold cfsW; exact pow_pos (by norm_num) _
    exact_mod_cast this
  have hBr : (0:ℝ) < (B:ℝ) := by exact_mod_cast hB
  by_cases hMN : 120 * dn * B ^ 4 + 20 * dn ^ 3 * B ^ 2 + dn ^ 5 ≤
      120 * B ^ 5 + 60 * dn ^ 2 * B ^ 3 + 5 * dn ^ 4 * B
  · have h1 : (cfTay dn B : ℝ) ≤
        ((cfsW * ((120 * B ^ 5 + 60 * dn ^ 2 * B ^ 3 + 5 * dn ^ 4 * B) -
          (120 * dn * B ^ 4 + 20 * dn ^ 3 * B ^ 2 + dn ^ 5)) : ℕ) : ℝ) /
          ((120 * B ^ 5 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_mul, Nat.cast_sub hMN] at h1
    push_cast at h1
    have key : ((120 * (B:ℝ) ^ 5 + 60 * (dn:ℝ) ^ 2 * (B:ℝ) ^ 3 + 5 * (dn:ℝ) ^ 4 * (B:ℝ)) -
        (120 * (dn:ℝ) * (B:ℝ) ^ 4 + 20 * (dn:ℝ) ^ 3 * (B:ℝ) ^ 2 + (dn:ℝ) ^ 5)) /
        (120 * (B:ℝ) ^ 5) =
        1 - (dn:ℝ) / B + ((dn:ℝ) / B) ^ 2 / 2 - ((dn:ℝ) / B) ^ 3 / 6 +
          ((dn:ℝ) / B) ^ 4 / 24 - ((dn:ℝ) / B) ^ 5 / 120 := by
      field_simp
      ring
    have hfinal : (cfTay dn B : ℝ) ≤
        (1 - (dn:ℝ) / B + ((dn:ℝ) / B) ^ 2 / 2 - ((dn:ℝ) / B) ^ 3 / 6 +
          ((dn:ℝ) / B) ^ 4 / 24 - ((dn:ℝ) / B) ^ 5 / 120) * (cfsW : ℝ) := by
      refine le_trans h1 (le_of_eq ?_)
      rw [← key]
      ring
    have hT := cf_exp_neg_ge_taylor5 (δ := (dn:ℝ) / B) (by positivity)
    rw [div_le_iff₀ hW]
    exact le_trans hfinal (mul_le_mul_of_nonneg_right hT hW.le)
  · have hlt := not_le.mp hMN
    have h0 : cfTay dn B = 0 := by
      show (cfsW * ((120 * B ^ 5 + 60 * dn ^ 2 * B ^ 3 + 5 * dn ^ 4 * B) -
          (120 * dn * B ^ 4 + 20 * dn ^ 3 * B ^ 2 + dn ^ 5))) / (120 * B ^ 5) = 0
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.mul_zero, Nat.zero_div]
    rw [h0, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

end GwPaper.Cr
