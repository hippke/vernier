-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvRound

/-!
# Nv: soundness of the exact and linear interval operations

`ivRat`, `ivAdd`, `ivNeg`, `ivSub` enclose `n/d`, `x + y`, `-x`, `x - y`.

Proof plan.
* `mem_ivRat`: unfold `ivRat Mem`; lower: `fdiv_le (n * sc p) hd` gives
  `fdiv(..)/1 ≤ (n·2^p)/d`; divide by `2^p` (`div_le_div_iff_of_pos_right`, `sc_int_eq`) and rewrite
  `(n·2^p)/d/2^p = n/d` by `field_simp`. Upper: same with `le_cdiv`.
* `mem_ivAdd`: unfold; `push_cast [Int.cast_add]`, `add_div`, then `constructor <;> linarith`.
* `mem_ivNeg`: unfold; `Int.cast_neg`, `neg_div`, `constructor <;> linarith`.
* `mem_ivSub`: `ivSub = ivAdd a (ivNeg b)` (`rfl`), `sub_eq_add_neg`, previous two lemmas.
-/

namespace GwPaper.Nv

theorem mem_ivRat (p : ℕ) (n : ℤ) {d : ℕ} (hd : 0 < d) : Mem p (ivRat p n d) ((n : ℝ) / (d : ℝ)) := by
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hs : (((n * (sc p : ℤ)) : ℤ) : ℝ) = (n : ℝ) * 2 ^ p := by
    rw [Int.cast_mul, sc_int_eq]
  have h1 := fdiv_le (n * (sc p : ℤ)) hd
  have h2 := le_cdiv (n * (sc p : ℤ)) hd
  rw [hs] at h1 h2
  dsimp only [Mem, ivRat]
  constructor
  · calc ((fdiv (n * (sc p : ℤ)) d : ℤ) : ℝ) / 2 ^ p
        ≤ ((n : ℝ) * 2 ^ p / (d : ℝ)) / 2 ^ p := (div_le_div_iff_of_pos_right hP).mpr h1
      _ = (n : ℝ) / (d : ℝ) := by field_simp
  · calc (n : ℝ) / (d : ℝ)
        = ((n : ℝ) * 2 ^ p / (d : ℝ)) / 2 ^ p := by field_simp
      _ ≤ ((cdiv (n * (sc p : ℤ)) d : ℤ) : ℝ) / 2 ^ p := (div_le_div_iff_of_pos_right hP).mpr h2

theorem mem_ivAdd {p : ℕ} {a b : Iv} {x y : ℝ} (ha : Mem p a x) (hb : Mem p b y) :
    Mem p (ivAdd a b) (x + y) := by
  unfold Mem at ha hb ⊢
  dsimp only [ivAdd]
  push_cast
  rw [add_div, add_div]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem mem_ivNeg {p : ℕ} {a : Iv} {x : ℝ} (ha : Mem p a x) : Mem p (ivNeg a) (-x) := by
  unfold Mem at ha ⊢
  dsimp only [ivNeg]
  push_cast
  rw [neg_div, neg_div]
  constructor <;> linarith [ha.1, ha.2]

theorem mem_ivSub {p : ℕ} {a b : Iv} {x y : ℝ} (ha : Mem p a x) (hb : Mem p b y) :
    Mem p (ivSub a b) (x - y) := by
  have h := mem_ivAdd ha (mem_ivNeg hb)
  rw [← sub_eq_add_neg] at h
  exact h

end GwPaper.Nv
