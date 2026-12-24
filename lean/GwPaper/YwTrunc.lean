-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwPit

/-!
# Yw: truncation of records and the bit layout (package)

A `b`-bit record is the truncation of the `B`-bit record (`yw_truncRec_digit`); the sign bits of the digital
layout are the bits of the sign vector (`yw_dBits_signVec`).

Proof plan. `yw_truncRec_digit`: `Prod.ext`; the sign is `rfl`; the index: `Fin.ext`,
`(pitIdx B y) / 2^(B-b) = pitIdx b y` is `yw_topBits_pit` (`topBits` unfolds to the division), and the `min` in
`truncRec` is inactive because the quotient is `< 2^b`. `yw_dBits_signVec`: unfold `dBits`, `dIdx`, `bBits`;
`((b+1) e) / (b+1) = e`, `((b+1) e) % (b+1) = 0` (`Nat.mul_div_cancel_left`, `Nat.mul_mod_right`), the bound
`(b+1) e < (b+1)(2n)`; `digitVec`, `digit`, `signVec` agree definitionally on the sign.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_truncRec_digit (B b : ℕ) (hb : b ≤ B) (y : ℝ) : truncRec B b (digit B y) = digit b y := by
  have h := yw_topBits_pit B b hb y
  unfold topBits at h
  refine Prod.ext rfl ?_
  apply Fin.ext
  show min ((pitIdx B y).val / 2 ^ (B - b)) (2 ^ b - 1) = (pitIdx b y).val
  rw [h]
  exact min_eq_left (Nat.le_sub_one_of_lt (pitIdx b y).isLt)

theorem yw_dBits_signVec {m : ℕ} (b : ℕ) (y : CIdx m → ℝ) (e : ℕ) (he : e < 2 * m ^ 3) :
    dBits (digitVec b y) (dIdx b e 0) = bBits (signVec y) e := by
  have hb : 0 < b + 1 := Nat.succ_pos b
  have hdiv : dIdx b e 0 / (b + 1) = e := by
    unfold dIdx
    rw [add_zero, Nat.mul_div_cancel_left e hb]
  have hmod : dIdx b e 0 % (b + 1) = 0 := by
    unfold dIdx
    rw [add_zero, Nat.mul_mod_right]
  have hlt : dIdx b e 0 < (b + 1) * (2 * m ^ 3) := by
    unfold dIdx
    rw [add_zero]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hb
  unfold dBits
  rw [dif_pos hlt]
  have he' : e < 2 * m ^ 3 := he
  simp only [hmod, if_true]
  unfold bBits
  rw [dif_pos he']
  simp only [digitVec, digit, signVec, hdiv]

end GwPaper.Yw
