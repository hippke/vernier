-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvArith

/-!
# Nv: soundness of the interval reciprocal

`ivInv p a = some b` implies `b` encloses `x⁻¹` for every `x ∈ a` (`a` does not contain 0).

Proof plan.
* `mem_ivInvPos`: `0 < a.1` gives `0 < A₁ := a.1/2^p ≤ x ≤ A₂ := a.2/2^p`. Then `1/A₂ ≤ x⁻¹ ≤ 1/A₁`
  (`inv_anti₀`, `inv_le_inv₀`). Rewrite `1/A₂ = (2^p·2^p / a.2)/2^p` (`field_simp`), and
  `a.2.toNat = a.2` as an integer (`Int.toNat_of_nonneg`, `a.2 ≥ a.1 > 0` from `Mem.lo_le_hi`), so
  `((a.2.toNat : ℕ) : ℝ) = (a.2 : ℝ)` (`Int.cast_natCast`, `Int.toNat_of_nonneg`). Then `fdiv_le`
  (divisor `a.2.toNat > 0`) and `le_cdiv` (divisor `a.1.toNat > 0`), divided by `2^p`.
* `mem_ivInv`: unfold `ivInv`; `split_ifs` with the hypothesis `some _ = some b` (`Option.some.inj`).
  Case `0 < a.1`: `mem_ivInvPos`. Case `a.2 < 0`: `ivNeg a` encloses `-x` with positive lower end
  (`mem_ivNeg`, `(ivNeg a).1 = -a.2 > 0`), so `mem_ivInvPos` encloses `(-x)⁻¹ = -(x⁻¹)` (`inv_neg`), and
  `mem_ivNeg` again gives `x⁻¹` (`neg_neg`). Case none: contradiction.
-/

namespace GwPaper.Nv

theorem mem_ivInvPos {p : ℕ} {a : Iv} {x : ℝ} (ha : Mem p a x) (h0 : 0 < a.1) :
    Mem p (ivInvPos p a) x⁻¹ := by
  have hle : a.1 ≤ a.2 := Mem.lo_le_hi ha
  have hD : (0 : ℝ) < 2 ^ p := by positivity
  have ha1 : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast h0
  have ha2 : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast (show (0 : ℤ) < a.2 by omega)
  have hA1 : (a.1 : ℝ) / 2 ^ p ≤ x := ha.1
  have hA2 : x ≤ (a.2 : ℝ) / 2 ^ p := ha.2
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos ha1 hD) hA1
  have hb1 : 0 < a.1.toNat := by omega
  have hb2 : 0 < a.2.toNat := by omega
  have c1 : ((a.1.toNat : ℕ) : ℝ) = (a.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have c2 : ((a.2.toNat : ℕ) : ℝ) = (a.2 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hN : (((sc p * sc p : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ p * 2 ^ p := by
    push_cast
    rw [sc_eq]
  have hl := fdiv_le ((sc p * sc p : ℕ) : ℤ) hb2
  have hu := le_cdiv ((sc p * sc p : ℕ) : ℤ) hb1
  rw [hN, c2] at hl
  rw [hN, c1] at hu
  dsimp only [Mem, ivInvPos]
  constructor
  · calc ((fdiv ((sc p * sc p : ℕ) : ℤ) a.2.toNat : ℤ) : ℝ) / 2 ^ p
        ≤ ((2 : ℝ) ^ p * 2 ^ p / (a.2 : ℝ)) / 2 ^ p := (div_le_div_iff_of_pos_right hD).mpr hl
      _ = 2 ^ p / (a.2 : ℝ) := by field_simp
      _ = 1 / ((a.2 : ℝ) / 2 ^ p) := (one_div_div _ _).symm
      _ ≤ 1 / x := one_div_le_one_div_of_le hxpos hA2
      _ = x⁻¹ := one_div x
  · calc x⁻¹ = 1 / x := (one_div x).symm
      _ ≤ 1 / ((a.1 : ℝ) / 2 ^ p) := one_div_le_one_div_of_le (div_pos ha1 hD) hA1
      _ = 2 ^ p / (a.1 : ℝ) := one_div_div _ _
      _ = ((2 : ℝ) ^ p * 2 ^ p / (a.1 : ℝ)) / 2 ^ p := by field_simp
      _ ≤ ((cdiv ((sc p * sc p : ℕ) : ℤ) a.1.toNat : ℤ) : ℝ) / 2 ^ p :=
          (div_le_div_iff_of_pos_right hD).mpr hu

theorem mem_ivInv {p : ℕ} {a b : Iv} {x : ℝ} (ha : Mem p a x) (h : ivInv p a = some b) :
    Mem p b x⁻¹ := by
  unfold ivInv at h
  split_ifs at h with h1 h2
  · rw [← Option.some.inj h]
    exact mem_ivInvPos ha h1
  · rw [← Option.some.inj h]
    have hn : Mem p (ivNeg a) (-x) := mem_ivNeg ha
    have h0' : 0 < (ivNeg a).1 := by
      unfold ivNeg
      dsimp only
      omega
    have hm := mem_ivNeg (mem_ivInvPos hn h0')
    rw [inv_neg, neg_neg] at hm
    exact hm

end GwPaper.Nv
