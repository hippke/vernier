-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): elementary facts about the grid times `tq n l = (l + 1/2)/n - 1/2`

Difficulty: easy.

* `tq_sub`: `tq n a - tq n b = (a - b)/n` (`field_simp; ring` after unfolding).
* `abs_tq_le`: `l < n → |tq n l| ≤ 1/2` (`abs_le`, `div_le_iff₀`, cast `l + 1 ≤ n`).
* `tq_sep`: `a ≠ b → 1/n ≤ |tq n a - tq n b|` (by `tq_sub`, `|a - b| ≥ 1` for distinct naturals:
  `Nat.cast` + `Int` reasoning or `lt_or_gt_of_ne` and `Nat.cast_le`).
* `tq_injective`: from `tq_sep` (or `tq_sub` and `div_eq_zero_iff`).
-/

namespace GwExponent.Algebra

/-- The difference of two grid times is the index difference divided by `n`. -/
theorem tq_sub (n a b : ℕ) (hn : 0 < n) : tq n a - tq n b = ((a : ℝ) - b) / n := by
  unfold tq
  ring

/-- Grid times with index below `n` lie in `[-1/2, 1/2]`. -/
theorem abs_tq_le (n l : ℕ) (hn : 0 < n) (hl : l < n) : |tq n l| ≤ 1 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : ((l : ℝ) + 1) ≤ n := by
    have h : l + 1 ≤ n := hl
    exact_mod_cast h
  have h0 : 0 ≤ ((l : ℝ) + 1 / 2) / n := div_nonneg (by positivity) hn'.le
  have h1 : ((l : ℝ) + 1 / 2) / n ≤ 1 := by
    rw [div_le_iff₀ hn']
    linarith
  unfold tq
  rw [abs_le]
  constructor <;> linarith

/-- Distinct grid times are at least `1/n` apart. -/
theorem tq_sep (n a b : ℕ) (hn : 0 < n) (hab : a ≠ b) : 1 / (n : ℝ) ≤ |tq n a - tq n b| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne hab with h | h
    · have h' : a + 1 ≤ b := h
      have h'' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h'
      rw [abs_of_neg (by linarith)]
      linarith
    · have h' : b + 1 ≤ a := h
      have h'' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h'
      rw [abs_of_pos (by linarith)]
      linarith
  rw [tq_sub n a b hn, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right key hn'.le

/-- The grid map `l ↦ tq n l` is injective on `ℕ`. -/
theorem tq_injective (n : ℕ) (hn : 0 < n) : Function.Injective (tq n) := by
  intro a b hab
  by_contra h
  have hsep := tq_sep n a b hn h
  rw [hab, sub_self, abs_zero] at hsep
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos (by exact_mod_cast hn)
  linarith

end GwExponent.Algebra
