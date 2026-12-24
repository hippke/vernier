-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib.Tactic.NormNum

/-!
# Ph: numeric leaves -- exact integer inequalities behind the S2 checkpoint exponents

The paper (Sect. 4.2) gives the Theorem S2 checkpoints `D ≤ 9.9, 29.4, 86.7` at `10⁸, 10⁹, 10¹⁰` expected samples.
The local exponent of the sample floor between the first two is `ln 10 / ln(29.4/9.9) = 2.11545...` and between the
last two `ln 10 / ln(86.7/29.4) = 2.12915...` (mpmath, 50 digits).
With `29.4/9.9 = 294/99` and `86.7/29.4 = 867/294`, the bounds `2.11 ≤ e₁ ≤ 2.12` and `2.12 ≤ e₂ ≤ 2.13` are equivalent
to the four integer inequalities below (margins in log10: -0.258, +0.215, -0.430, +0.040; exact in any case).

Proof plan (~20 lines): each by `norm_num` (or `decide`; the numbers have about 520 digits; kernel `Nat.ble`
is GMP-accelerated). No `native_decide`.
-/

namespace GwPaper.Ph

theorem ck1_lo : (294 : ℕ) ^ 211 ≤ 10 ^ 100 * 99 ^ 211 := by
  norm_num

theorem ck1_hi : (10 : ℕ) ^ 100 * 99 ^ 212 ≤ 294 ^ 212 := by
  norm_num

theorem ck2_lo : (867 : ℕ) ^ 212 ≤ 10 ^ 100 * 294 ^ 212 := by
  norm_num

theorem ck2_hi : (10 : ℕ) ^ 100 * 294 ^ 213 ≤ 867 ^ 213 := by
  norm_num

end GwPaper.Ph
