-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Proj
import GwExponent.Algebra.Box8Others
import GwExponent.Algebra.Box8Fiber

/-!
# Box8 (part C): the count of one type `(p, i, j)`

Difficulty: medium.

Statement: `|tset8 n e c (wch m) p i j| ≤ Kty n⁵ 4^j / 2^i` (`n = m³`, `Kty = 64 Ktri`).

Plan: `Finset.card_le_mul_card_image` with `f = (· ∘ oth p)`: every fibre has at most
`Ktri n⁴/(4^i 2^j)` elements (`fiber_card`; note `card_le_mul_card_image` wants a natural-number
bound, so use the real-valued version: `Finset.card_eq_sum_card_fiberwise` + `Finset.sum_le_card_nsmul`
in `ℝ`, or `Nat.floor` of the real bound). The image is contained in `oset5 n i j`
(`proj_mem_oset5`), so its size is `≤ 4 n 2^{i+1} 8^{j+1} = 64 n 2^i 8^j` (`oset5_card`,
`Finset.card_le_card`). Product: `64 n 2^i 8^j · Ktri n⁴/(4^i 2^j) = Kty n⁵ 4^j/2^i`
(`8^j = 4^j 2^j`, `4^i = 2^i 2^i`: `mul_pow`, `field_simp`, `ring`).
-/

open Finset

namespace GwExponent.Algebra

theorem tset8_card (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool) (c : Fin 3 → ℝ) (p : Fin 8) (i j : ℕ) :
    ((tset8 (m ^ 3) e c (wch m) p i j).card : ℝ)
      ≤ (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 * (4 : ℝ) ^ j / (2 : ℝ) ^ i := by
  -- split the tuples by their admissible "others" 5-tuple
  have hmaps : ∀ l ∈ tset8 (m ^ 3) e c (wch m) p i j,
      (fun l : Fin 8 → ℕ => l ∘ oth p) l ∈ oset5 (m ^ 3) i j :=
    fun l hl => proj_mem_oset5 hl
  have hcardN : (tset8 (m ^ 3) e c (wch m) p i j).card
      = ∑ b ∈ oset5 (m ^ 3) i j,
          ((tset8 (m ^ 3) e c (wch m) p i j).filter fun l => l ∘ oth p = b).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hcard : ((tset8 (m ^ 3) e c (wch m) p i j).card : ℝ)
      = ∑ b ∈ oset5 (m ^ 3) i j,
          (((tset8 (m ^ 3) e c (wch m) p i j).filter fun l => l ∘ oth p = b).card : ℝ) := by
    exact_mod_cast hcardN
  -- every fibre is bounded by the triple count
  have hfib : ∀ b ∈ oset5 (m ^ 3) i j,
      (((tset8 (m ^ 3) e c (wch m) p i j).filter fun l => l ∘ oth p = b).card : ℝ)
        ≤ (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j) :=
    fun b _ => fiber_card m hm e c p i j b
  have hsum := Finset.sum_le_card_nsmul _ _ _ hfib
  rw [nsmul_eq_mul] at hsum
  have hO : ((oset5 (m ^ 3) i j).card : ℝ)
      ≤ 4 * ((m ^ 3 : ℕ) : ℝ) * 2 ^ (i + 1) * 8 ^ (j + 1) := by
    exact_mod_cast oset5_card (m ^ 3) i j
  have hB0 : (0 : ℝ) ≤ (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hO hB0
  -- the constants: Kty = 64 Ktri, 4^i = 2^i 2^i, 8^j = 4^j 2^j
  have hK : (Kty : ℝ) = 64 * (Ktri : ℝ) := by norm_num [Kty, Ktri]
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by
    rw [← mul_pow]; norm_num
  have h8 : (8 : ℝ) ^ (j + 1) = 8 * (4 ^ j * 2 ^ j) := by
    rw [pow_succ, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]; ring
  have key : 4 * ((m ^ 3 : ℕ) : ℝ) * 2 ^ (i + 1) * 8 ^ (j + 1)
        * ((Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j))
      = 64 * (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 5 * (4 : ℝ) ^ j / (2 : ℝ) ^ i := by
    rw [h4, h8, pow_succ (2 : ℝ) i]
    field_simp
    ring
  rw [hcard, hK]
  calc _ ≤ _ := hsum
    _ ≤ _ := hmul
    _ = _ := key

end GwExponent.Algebra
