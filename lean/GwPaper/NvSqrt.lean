-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvRound

/-!
# Nv: `Real.sqrt` of an interval

`isqrtLo N ^ 2 ≤ N ≤ isqrtHi N ^ 2` (the Newton guess is irrelevant: both are checked, with fallbacks
`0` and `N + 1`), hence `ivSqrt p a` encloses `√x` for `x ∈ a`.

Proof plan.
* `isqrtLo_sq_le`: unfold `isqrtLo`; `split_ifs` (three cases, the last `0 * 0 ≤ N`).
* `le_isqrtHi_sq`: unfold; `split_ifs`; last case `N ≤ (N+1)*(N+1)` by `nlinarith`.
* `mem_ivSqrt`: lower end: if `0 ≤ a.1`: `√x ≥ √(a.1/2^p) = √(a.1·2^p)/2^p` (`Real.sqrt_le_sqrt`,
  `Real.sqrt_div'`, `Real.sqrt_mul_self` for `√(2^p·2^p) = 2^p`; write `a.1/2^p = a.1·2^p/(2^p)^2`), and
  `s ≤ √N` from `s*s ≤ N` (`Real.le_sqrt`, `Nat.cast_le`), with `N = a.1.toNat * sc p`,
  `(a.1.toNat : ℝ) = a.1` (`Int.toNat_of_nonneg`). Else the lower end is `0 ≤ √x` (`Real.sqrt_nonneg`).
  Upper end: `x ≤ a.2/2^p ≤ a.2.toNat/2^p` (`Int.self_le_toNat`), so `√x ≤ √(a.2.toNat·2^p)/2^p ≤ s/2^p`
  with `N ≤ s*s` (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`/`Real.sqrt_le'`).
-/

open Real

namespace GwPaper.Nv

/-- Lower end of the square-root enclosure: `L/S ≤ √x` once `L² ≤ a·S` and `a/S ≤ x`. -/
lemma nv_sqrt_lo {S a x L : ℝ} (hS : 0 < S) (hL0 : 0 ≤ L) (hLL : L * L ≤ a * S) (hx : a / S ≤ x) :
    L / S ≤ √x := by
  have h1 : (L / S) ^ 2 ≤ x := by
    calc (L / S) ^ 2 = (L * L) / (S * S) := by ring
      _ ≤ (a * S) / (S * S) := by gcongr
      _ = a / S := by rw [div_eq_div_iff (mul_pos hS hS).ne' hS.ne']; ring
      _ ≤ x := hx
  calc L / S = √((L / S) ^ 2) := (Real.sqrt_sq (div_nonneg hL0 hS.le)).symm
    _ ≤ √x := Real.sqrt_le_sqrt h1

/-- Upper end of the square-root enclosure: `√x ≤ U/S` once `b·S ≤ U²` and `x ≤ b/S`. -/
lemma nv_sqrt_hi {S b x U : ℝ} (hS : 0 < S) (hU0 : 0 ≤ U) (hUU : b * S ≤ U * U) (hx : x ≤ b / S) :
    √x ≤ U / S := by
  have h1 : x ≤ (U / S) ^ 2 := by
    calc x ≤ b / S := hx
      _ = (b * S) / (S * S) := by rw [div_eq_div_iff hS.ne' (mul_pos hS hS).ne']; ring
      _ ≤ (U * U) / (S * S) := by gcongr
      _ = (U / S) ^ 2 := by ring
  calc √x ≤ √((U / S) ^ 2) := Real.sqrt_le_sqrt h1
    _ = U / S := Real.sqrt_sq (div_nonneg hU0 hS.le)

theorem isqrtLo_sq_le (N : ℕ) : isqrtLo N * isqrtLo N ≤ N := by
  unfold isqrtLo
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · simp

theorem le_isqrtHi_sq (N : ℕ) : N ≤ isqrtHi N * isqrtHi N := by
  unfold isqrtHi
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · nlinarith

theorem mem_ivSqrt {p : ℕ} {a : Iv} {x : ℝ} (ha : Mem p a x) : Mem p (ivSqrt p a) (Real.sqrt x) := by
  obtain ⟨h1, h2⟩ := ha
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have hsc : ((sc p : ℕ) : ℝ) = 2 ^ p := sc_eq p
  -- upper end, shared by both cases of the lower end
  have hbnd : (a.2 : ℝ) ≤ ((a.2.toNat : ℕ) : ℝ) := by
    have := Int.self_le_toNat a.2
    exact_mod_cast this
  have hxU : x ≤ ((a.2.toNat : ℕ) : ℝ) / 2 ^ p :=
    le_trans h2 (by gcongr)
  have hUU := le_isqrtHi_sq (a.2.toNat * sc p)
  have hUUR : ((a.2.toNat : ℕ) : ℝ) * 2 ^ p ≤
      ((isqrtHi (a.2.toNat * sc p) : ℕ) : ℝ) * ((isqrtHi (a.2.toNat * sc p) : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hUU
    simp only [Nat.cast_mul, hsc] at this
    exact this
  have hUp : √x ≤ ((isqrtHi (a.2.toNat * sc p) : ℕ) : ℝ) / 2 ^ p :=
    nv_sqrt_hi hS (Nat.cast_nonneg _) hUUR hxU
  rcases le_or_gt 0 a.1 with h0 | h0
  · have e : ivSqrt p a = (((isqrtLo (a.1.toNat * sc p) : ℕ) : ℤ), ((isqrtHi (a.2.toNat * sc p) : ℕ) : ℤ)) := by
      unfold ivSqrt
      rw [if_pos h0]
    have hna : ((a.1.toNat : ℕ) : ℝ) = (a.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have hLL := isqrtLo_sq_le (a.1.toNat * sc p)
    have hLLR : ((isqrtLo (a.1.toNat * sc p) : ℕ) : ℝ) * ((isqrtLo (a.1.toNat * sc p) : ℕ) : ℝ) ≤
        (a.1 : ℝ) * 2 ^ p := by
      have := (Nat.cast_le (α := ℝ)).mpr hLL
      simp only [Nat.cast_mul, hsc, hna] at this
      exact this
    have hLo : ((isqrtLo (a.1.toNat * sc p) : ℕ) : ℝ) / 2 ^ p ≤ √x :=
      nv_sqrt_lo hS (Nat.cast_nonneg _) hLLR h1
    rw [e]
    unfold Mem
    dsimp only
    push_cast
    exact ⟨hLo, hUp⟩
  · have e : ivSqrt p a = ((0 : ℤ), ((isqrtHi (a.2.toNat * sc p) : ℕ) : ℤ)) := by
      unfold ivSqrt
      rw [if_neg (not_le.mpr h0)]
    rw [e]
    unfold Mem
    dsimp only
    push_cast
    exact ⟨by simp, hUp⟩

end GwPaper.Nv
