-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Decomp
import GwExponent.Algebra.Box8Type
import GwExponent.Algebra.Box8Geom

/-!
# Box8 (part C): the sorted count is `O(n⁶)`

Difficulty: easy.

Statement: `scnt8 n e c (wch m) ≤ Ksort n⁶` for `n = m³`, `m ≥ 1`, every `e`, `c`
(`Ksort = 67436800 = 256 + (16/3) Kty`).

Plan: cast `scnt8_le_decomp` to `ℝ` (`Nat.cast_le`, `Nat.cast_sum`, `push_cast`); bound each
`|tset8 …|` by `tset8_card`, pull out `Kty n⁵` (`Finset.mul_sum`, `Finset.sum_le_sum`), use
`geom_type_sum` for the double sum and `Finset.sum_const`/`Finset.card_univ`/`Fintype.card_fin` for
the 8 values of `p`: total `≤ 256 n² + 8 Kty n⁵ · 2n/3`; finally `n² ≤ n⁶` (`pow_le_pow_right₀`,
`1 ≤ n`) and `256 + 16 Kty/3 = Ksort` (`norm_num [Kty, Ksort]`).
-/

open Finset

namespace GwExponent.Algebra

theorem scnt8_bound (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool) (c : Fin 3 → ℝ) :
    (scnt8 (m ^ 3) e c (wch m) : ℝ) ≤ (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6 := by
  have hn : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have hX : (1 : ℝ) ≤ ((m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn
  have hKpos : (0 : ℝ) ≤ (Kty : ℝ) := by positivity
  -- step 1: the degenerate-plus-types decomposition, cast to `ℝ`
  have h1 : (scnt8 (m ^ 3) e c (wch m) : ℝ) ≤ 256 * ((m ^ 3 : ℕ) : ℝ) ^ 2 +
      ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 (m ^ 3) + 1), ∑ j ∈ range i,
        ((tset8 (m ^ 3) e c (wch m) p i j).card : ℝ) := by
    exact_mod_cast scnt8_le_decomp (m ^ 3) e c (wch m)
  -- step 2: bound each type count by `Kty n⁵ · (4^j / 2^i)`
  have h2 : ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 (m ^ 3) + 1), ∑ j ∈ range i,
        ((tset8 (m ^ 3) e c (wch m) p i j).card : ℝ) ≤
      ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 (m ^ 3) + 1), ∑ j ∈ range i,
        ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 * ((4 : ℝ) ^ j / (2 : ℝ) ^ i)) := by
    refine sum_le_sum fun p _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact (tset8_card m hm e c p i j).trans (le_of_eq (mul_div_assoc _ _ _))
  -- step 3: the 8 values of `p` and the geometric double sum (`geom_type_sum`)
  have h3 : ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 (m ^ 3) + 1), ∑ j ∈ range i,
        ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 * ((4 : ℝ) ^ j / (2 : ℝ) ^ i)) ≤
      8 * ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 * (2 * ((m ^ 3 : ℕ) : ℝ) / 3)) := by
    have hg := geom_type_sum (m ^ 3) hn
    have hpos : (0 : ℝ) ≤ (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 := by positivity
    have hT := mul_le_mul_of_nonneg_left hg hpos
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  -- step 4: `n² ≤ n⁶` and the constant identity `Ksort = 256 + (16/3) Kty`
  have hX2 : ((m ^ 3 : ℕ) : ℝ) ^ 2 ≤ ((m ^ 3 : ℕ) : ℝ) ^ 6 :=
    pow_le_pow_right₀ hX (by norm_num)
  have hKsort : (Ksort : ℝ) = 256 + 16 / 3 * (Kty : ℝ) := by
    norm_num [Ksort, Kty]
  have hexp : 8 * ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 * (2 * ((m ^ 3 : ℕ) : ℝ) / 3)) =
      16 / 3 * (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6 := by
    ring
  have hsplit : (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6 =
      256 * ((m ^ 3 : ℕ) : ℝ) ^ 6 + 16 / 3 * (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6 := by
    rw [hKsort]
    ring
  have h256 : 256 * ((m ^ 3 : ℕ) : ℝ) ^ 2 ≤ 256 * ((m ^ 3 : ℕ) : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_left hX2 (by norm_num)
  rw [hsplit]
  linarith

end GwExponent.Algebra
