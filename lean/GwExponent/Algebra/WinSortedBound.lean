-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinDecomp
import GwExponent.Algebra.WinType
import GwExponent.Algebra.Box8Geom

/-!
# Window tuples: the sorted count is `O(n⁴ nA²)` (package `WinSortedBound`)

Difficulty: easy (a near-verbatim copy of part-C `scnt8_bound`).

Statement (`n = m³`, `1 ≤ nA`, `a + nA ≤ n`): `wscnt8 n a nA e c (wch m) ≤ Ksort n⁴ nA²`.
Source: part-C `Box8SortedBound` (FACTORS Lemma 1.1 (c), see `WinDefs`). The second factor `ρ` comes from the
dyadic double sum over `2^i < nA` (`geom_type_sum nA`: `≤ 2 nA / 3`).

Proof plan. Copy the proof of `scnt8_bound` (Box8SortedBound.lean) with these changes:
1. `wscnt8_le_decomp (m³) a nA e c (wch m)` cast to `ℝ`;
2. each type count by `wtset8_card m hm hwin e c p i j`, pulling out `Kty n⁴ nA`;
3. `geom_type_sum nA hnA`: total `≤ 256 nA² + 8 Kty n⁴ nA · 2 nA/3 = 256 nA² + (16/3) Kty n⁴ nA²`;
4. `256 nA² ≤ 256 n⁴ nA²` (`1 ≤ n⁴`: `one_le_pow₀`, `1 ≤ n` from `Nat.one_le_pow`), and
   `Ksort = 256 + (16/3) Kty` (`norm_num [Ksort, Kty]`); `linarith`.
-/

open Finset

namespace GwExponent.Algebra

theorem wscnt8_bound (m : ℕ) (hm : 1 ≤ m) {a nA : ℕ} (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3)
    (e : Fin 8 → Bool) (c : Fin 3 → ℝ) :
    (wscnt8 (m ^ 3) a nA e c (wch m) : ℝ) ≤ (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 := by
  have hn : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  have hX : (1 : ℝ) ≤ ((m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hn
  have hnA' : (1 : ℝ) ≤ (nA : ℝ) := by exact_mod_cast hnA
  have hKpos : (0 : ℝ) ≤ (Kty : ℝ) := by positivity
  -- step 1: the degenerate-plus-types decomposition, cast to `ℝ`
  have h1 : (wscnt8 (m ^ 3) a nA e c (wch m) : ℝ) ≤ 256 * (nA : ℝ) ^ 2 +
      ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i,
        ((wtset8 (m ^ 3) a nA e c (wch m) p i j).card : ℝ) := by
    exact_mod_cast wscnt8_le_decomp (m ^ 3) a nA e c (wch m)
  -- step 2: bound each type count by `Kty n⁴ nA · (4^j / 2^i)`
  have h2 : ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i,
        ((wtset8 (m ^ 3) a nA e c (wch m) p i j).card : ℝ) ≤
      ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i,
        ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) * ((4 : ℝ) ^ j / (2 : ℝ) ^ i)) := by
    refine sum_le_sum fun p _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact (wtset8_card m hm hwin e c p i j).trans (le_of_eq (by ring))
  -- step 3: the 8 values of `p` and the geometric double sum (`geom_type_sum nA`)
  have h3 : ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i,
        ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) * ((4 : ℝ) ^ j / (2 : ℝ) ^ i)) ≤
      8 * ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) * (2 * (nA : ℝ) / 3)) := by
    have hg := geom_type_sum nA hnA
    have hpos : (0 : ℝ) ≤ (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) := by positivity
    have hT := mul_le_mul_of_nonneg_left hg hpos
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  -- step 4: `nA² ≤ n⁴ nA²`, and the constant identity `Ksort = 256 + (16/3) Kty`
  have hX4 : ((m ^ 3 : ℕ) : ℝ) ^ 4 ≥ 1 := one_le_pow₀ hX
  have hnA2 : (0 : ℝ) ≤ (nA : ℝ) ^ 2 := by positivity
  have hKsort : (Ksort : ℝ) = 256 + 16 / 3 * (Kty : ℝ) := by
    norm_num [Ksort, Kty]
  have hexp : 8 * ((Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) * (2 * (nA : ℝ) / 3)) =
      16 / 3 * (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 := by
    ring
  have hsplit : (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 =
      256 * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 +
        16 / 3 * (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 := by
    rw [hKsort]
    ring
  have h256 : 256 * (nA : ℝ) ^ 2 ≤ 256 * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 := by
    have : (nA : ℝ) ^ 2 ≤ ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 :=
      le_mul_of_one_le_left hnA2 hX4
    nlinarith
  rw [hsplit]
  linarith

end GwExponent.Algebra
