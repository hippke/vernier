-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvDefs

/-!
# Nv: rounding lemmas for the fixed-point arithmetic

Statements: the scale `sc p = 2^p` as a real number, floor/ceiling division (`fdiv`, `cdiv`) against
real division, natural-number floor division, and elementary facts about `Mem`.

Proof plan.
* `sc_eq`, `sc_pos`: `unfold sc; rw [Nat.pow_eq]; push_cast` (GwQ5/Node.lean `sP_eq` is the same proof).
* `fdiv_le`, `lt_fdiv_add_one`: `fdiv a b = a / (b:ℤ)`; use `Rat.floor_intCast_div_natCast`
  (`⌊(n/d : ℚ)⌋ = n / d`) together with `Int.floor_le`, `Int.lt_floor_add_one`, cast ℚ → ℝ
  (`Rat.cast_div`, `Rat.cast_intCast`, `Rat.cast_natCast`); or directly from `Int.ediv_add_emod`,
  `Int.emod_nonneg`, `Int.emod_lt_of_pos`: `a = b*(a/b) + a%b`, `0 ≤ a%b < b`, divide by `b > 0`.
* `le_cdiv`: `cdiv a b = -((-a)/b)`; apply `fdiv_le (-a)` and negate (`neg_div`, `Int.cast_neg`).
* `cdiv_lt_add_one`: from `lt_fdiv_add_one (-a)`.
* `natDiv_le`, `le_natDiv_succ`: copy of GwQ5/Sound.lean `div_le_div'`, `le_div_succ`
  (`Nat.cast_div_le`, `Nat.lt_mul_div_succ`).
* `mem_iff`, `Mem.lo_le_hi`: unfold `Mem`; `Mem.lo_le_hi` by `le_trans` and `div_le_div_iff_of_pos_right`
  with `2^p > 0`, then `Int.cast_le`.
-/

open Real

namespace GwPaper.Nv

lemma sc_pos (p : ℕ) : 0 < sc p := by
  unfold sc
  rw [Nat.pow_eq]
  positivity

lemma sc_eq (p : ℕ) : ((sc p : ℕ) : ℝ) = 2 ^ p := by
  unfold sc
  rw [Nat.pow_eq]
  push_cast
  rfl

lemma sc_int_eq (p : ℕ) : (((sc p : ℕ) : ℤ) : ℝ) = 2 ^ p := by
  unfold sc
  rw [Nat.pow_eq]
  push_cast
  rfl

lemma fdiv_le (a : ℤ) {b : ℕ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbz : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 := Int.mul_ediv_add_emod a (b : ℤ)
  have h2 := Int.emod_nonneg a hbz.ne'
  have hq : (b : ℤ) * (a / (b : ℤ)) ≤ a := by linarith
  have hR : ((b : ℝ)) * ((a / (b : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hq
  unfold fdiv
  rw [le_div_iff₀ hb']
  linarith [mul_comm ((a / (b : ℤ) : ℤ) : ℝ) (b : ℝ)]

lemma lt_fdiv_add_one (a : ℤ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) < ((fdiv a b : ℤ) : ℝ) + 1 := by
  have hbz : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 := Int.mul_ediv_add_emod a (b : ℤ)
  have h3 := Int.emod_lt_of_pos a hbz
  have hq : a < (b : ℤ) * (a / (b : ℤ) + 1) := by linarith
  have hR : (a : ℝ) < ((b : ℝ)) * (((a / (b : ℤ) : ℤ) : ℝ) + 1) := by
    have := (show ((a : ℤ) : ℝ) < (((b : ℤ) * (a / (b : ℤ) + 1) : ℤ) : ℝ) from by exact_mod_cast hq)
    push_cast at this
    linarith
  unfold fdiv
  rw [div_lt_iff₀ hb']
  linarith [mul_comm (b : ℝ) (((a / (b : ℤ) : ℤ) : ℝ) + 1)]

lemma le_cdiv (a : ℤ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have h := fdiv_le (-a) hb
  unfold fdiv at h
  unfold cdiv
  rw [Int.cast_neg]
  push_cast at h
  have hn : -(a : ℝ) / (b : ℝ) = -((a : ℝ) / (b : ℝ)) := neg_div _ _
  linarith
lemma cdiv_lt_add_one (a : ℤ) {b : ℕ} (hb : 0 < b) : ((cdiv a b : ℤ) : ℝ) < (a : ℝ) / (b : ℝ) + 1 := by
  have h := lt_fdiv_add_one (-a) hb
  unfold fdiv at h
  unfold cdiv
  rw [Int.cast_neg]
  push_cast at h
  have hn : -(a : ℝ) / (b : ℝ) = -((a : ℝ) / (b : ℝ)) := neg_div _ _
  linarith
lemma natDiv_le (n d : ℕ) : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  exact Nat.cast_div_le

lemma le_natDiv_succ (n : ℕ) {d : ℕ} (hd : 0 < d) : (n : ℝ) / (d : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have h : (n : ℝ) < d * ((n / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact h.le

lemma mem_iff (p : ℕ) (I : Iv) (x : ℝ) :
    Mem p I x ↔ (I.1 : ℝ) / 2 ^ p ≤ x ∧ x ≤ (I.2 : ℝ) / 2 ^ p := by
  exact Iff.rfl

lemma Mem.lo_le_hi {p : ℕ} {I : Iv} {x : ℝ} (h : Mem p I x) : I.1 ≤ I.2 := by
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have h2 : (I.1 : ℝ) / 2 ^ p ≤ (I.2 : ℝ) / 2 ^ p := h.1.trans h.2
  rw [div_le_div_iff_of_pos_right hp] at h2
  exact_mod_cast h2

end GwPaper.Nv
