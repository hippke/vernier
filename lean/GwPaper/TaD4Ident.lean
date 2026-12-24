-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaDefs

/-!
# Ta package `TaD4Ident`: the four-term sinc² sum as `sin²(π del)/π² · taS4 del`

* `ta_d4_sum_zero`: at `del = 0` the sum is `1` (`sincN 0 = 1`, `sincN (±1) = sincN 2 = 0`... precisely the arguments
  are `1, 0, -1, -2`).
* `ta_d4_sum_eq`: for `0 < del < 1`, `Σ_{m<4} sincN (del - (m-1))² = sin(π del)² / π² · taS4 del`.
* `ta_taS4_symm`: `taS4 (1 - x) = taS4 x` (the four poles `-1, 0, 1, 2` are symmetric about `1/2`).

## Proof plan
* zero: `simp [Finset.sum_range_succ, sincN]`; `sin(π·1) = 0` (`Real.sin_pi`), `sin(π·(-1))`, `sin(π·(-2))`
  (`Real.sin_neg`, `Real.sin_two_pi`, or `Real.sin_int_mul_pi`); `norm_num`.
* eq: expand the four terms (`Finset.sum_range_succ`, `push_cast`, `norm_num`); every argument `del - k`
  (`k ∈ {-1,0,1,2}`) is nonzero (`linarith`), so `sincN (del - k) = sin(π (del - k))/(π (del - k))` (`if_neg`);
  `sin(π(del - k))² = sin(π del)²` (`Real.sin_sub_int_mul_pi`/`Real.sin_add_pi`, `Real.sin_sub_pi`,
  `Real.sin_sub (π del) (2π)` with `Real.sin_two_pi`, `Real.cos_two_pi`; or `Real.sin_sub_int_mul_pi` /
  `Real.sin_add_int_mul_pi` then `neg_sq`); then `unfold taS4; field_simp; ring`.
* symm: `unfold taS4`; `1 - x + 1 = -(x - 2)`, `1 - x = -(x - 1)`, `1 - x - 1 = -x`, `1 - x - 2 = -(x + 1)`;
  `neg_sq`; `ring`. (Holds for all real `x`, with the convention `1/0 = 0`.)
-/

open Real Finset

namespace GwPaper.Ct

private lemma ta_d4_key (del y : ℝ) (hy : y ≠ 0)
    (hs : Real.sin (π * y) ^ 2 = Real.sin (π * del) ^ 2) :
    sincN y ^ 2 = Real.sin (π * del) ^ 2 / π ^ 2 * (1 / y ^ 2) := by
  unfold sincN
  rw [if_neg hy, div_pow, mul_pow, hs]
  ring

theorem ta_d4_sum_zero : ∑ m ∈ range 4, sincN ((0 : ℝ) - ((m : ℝ) - 1)) ^ 2 = 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sincN]
  norm_num
  rw [mul_comm, Real.sin_two_pi]

theorem ta_d4_sum_eq (del : ℝ) (h0 : 0 < del) (h1 : del < 1) :
    ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 = Real.sin (π * del) ^ 2 / π ^ 2 * taS4 del := by
  have e0 : del - (((0 : ℕ) : ℝ) - 1) = del + 1 := by push_cast; ring
  have e1 : del - (((1 : ℕ) : ℝ) - 1) = del := by push_cast; ring
  have e2 : del - (((2 : ℕ) : ℝ) - 1) = del - 1 := by push_cast; ring
  have e3 : del - (((3 : ℕ) : ℝ) - 1) = del - 2 := by push_cast; ring
  have s0 : Real.sin (π * (del + 1)) ^ 2 = Real.sin (π * del) ^ 2 := by
    rw [show π * (del + 1) = π * del + π by ring, Real.sin_add_pi, neg_sq]
  have s2 : Real.sin (π * (del - 1)) ^ 2 = Real.sin (π * del) ^ 2 := by
    rw [show π * (del - 1) = π * del - π by ring, Real.sin_sub_pi, neg_sq]
  have s3 : Real.sin (π * (del - 2)) ^ 2 = Real.sin (π * del) ^ 2 := by
    rw [show π * (del - 2) = π * del - 2 * π by ring, Real.sin_sub_two_pi]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3]
  rw [ta_d4_key del (del + 1) (by linarith) s0, ta_d4_key del del h0.ne' rfl,
    ta_d4_key del (del - 1) (by linarith) s2, ta_d4_key del (del - 2) (by linarith) s3]
  unfold taS4
  ring

theorem ta_taS4_symm (x : ℝ) : taS4 (1 - x) = taS4 x := by
  have f1 : (1 - x + 1) ^ 2 = (x - 2) ^ 2 := by ring
  have f2 : (1 - x) ^ 2 = (x - 1) ^ 2 := by ring
  have f3 : (1 - x - 1) ^ 2 = x ^ 2 := by ring
  have f4 : (1 - x - 2) ^ 2 = (x + 1) ^ 2 := by ring
  unfold taS4
  rw [f1, f2, f3, f4]
  ring

end GwPaper.Ct
