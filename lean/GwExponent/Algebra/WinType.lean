-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinOthers
import GwExponent.Algebra.WinProj
import GwExponent.Algebra.Box8Type

/-!
# Window tuples: the count of one type `(p, i, j)` (package `WinType`)

Difficulty: medium (a near-verbatim copy of part-C `tset8_card`).

Statement (`n = m³`, `a + nA ≤ n`): `|wtset8 n a nA e c (wch m) p i j| ≤ Kty n⁴ nA 4^j / 2^i`
(part C: `Kty n⁵ 4^j / 2^i`; one factor `n` becomes `nA`).
Source: part-C `Box8Type` (FACTORS Lemma 1.1 (c), see `WinDefs`). The fibre bound `fiber_card`
(`Ktri n⁴/(4^i 2^j)`, the continuous triple count) is used unchanged: it does not see the window.

Proof plan. Copy the proof of `tset8_card` (Box8Type.lean) with these changes:
1. fibres over `woset5 (m³) a nA i j` (maps-to: `wproj_mem hwin`), `Finset.card_eq_sum_card_fiberwise`;
2. each fibre `(wtset8 …).filter (· ∘ oth p = b)` is a subset of `(tset8 …).filter (· ∘ oth p = b)`
   (`Finset.filter_subset_filter`, `wtset8_subset hwin`), so `fiber_card m hm e c p i j b` bounds it
   (`Finset.card_le_card`, cast);
3. `woset5_card (m³) a nA i j` in place of `oset5_card`;
4. constants: `4 nA 2^{i+1} 8^{j+1} · Ktri n⁴/(4^i 2^j) = 64 Ktri n⁴ nA 4^j / 2^i` (same `h4`, `h8`,
   `field_simp`, `ring` as in `tset8_card`), `Kty = 64 Ktri`.
-/

open Finset

namespace GwExponent.Algebra

theorem wtset8_card (m : ℕ) (hm : 1 ≤ m) {a nA : ℕ} (hwin : a + nA ≤ m ^ 3) (e : Fin 8 → Bool)
    (c : Fin 3 → ℝ) (p : Fin 8) (i j : ℕ) :
    ((wtset8 (m ^ 3) a nA e c (wch m) p i j).card : ℝ)
      ≤ (Kty : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) * (4 : ℝ) ^ j / (2 : ℝ) ^ i := by
  -- split the window tuples by their admissible "others" 5-tuple (in the window)
  have hmaps : ∀ l ∈ wtset8 (m ^ 3) a nA e c (wch m) p i j,
      (fun l : Fin 8 → ℕ => l ∘ oth p) l ∈ woset5 (m ^ 3) a nA i j :=
    fun l hl => wproj_mem hwin hl
  have hcardN : (wtset8 (m ^ 3) a nA e c (wch m) p i j).card
      = ∑ b ∈ woset5 (m ^ 3) a nA i j,
          ((wtset8 (m ^ 3) a nA e c (wch m) p i j).filter fun l => l ∘ oth p = b).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hcard : ((wtset8 (m ^ 3) a nA e c (wch m) p i j).card : ℝ)
      = ∑ b ∈ woset5 (m ^ 3) a nA i j,
          (((wtset8 (m ^ 3) a nA e c (wch m) p i j).filter fun l => l ∘ oth p = b).card : ℝ) := by
    exact_mod_cast hcardN
  -- every fibre is bounded by the triple count (the window fibre sits inside the grid fibre)
  have hfib : ∀ b ∈ woset5 (m ^ 3) a nA i j,
      (((wtset8 (m ^ 3) a nA e c (wch m) p i j).filter fun l => l ∘ oth p = b).card : ℝ)
        ≤ (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j) := by
    intro b _
    have hsub : (wtset8 (m ^ 3) a nA e c (wch m) p i j).filter (fun l => l ∘ oth p = b)
        ⊆ (tset8 (m ^ 3) e c (wch m) p i j).filter (fun l => l ∘ oth p = b) :=
      Finset.filter_subset_filter _ (wtset8_subset hwin e c (wch m) p i j)
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (fiber_card m hm e c p i j b)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hfib
  rw [nsmul_eq_mul] at hsum
  have hO : ((woset5 (m ^ 3) a nA i j).card : ℝ)
      ≤ 4 * (nA : ℝ) * 2 ^ (i + 1) * 8 ^ (j + 1) := by
    exact_mod_cast woset5_card (m ^ 3) a nA i j
  have hB0 : (0 : ℝ) ≤ (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hO hB0
  -- the constants: Kty = 64 Ktri, 4^i = 2^i 2^i, 8^j = 4^j 2^j
  have hK : (Kty : ℝ) = 64 * (Ktri : ℝ) := by norm_num [Kty, Ktri]
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by
    rw [← mul_pow]; norm_num
  have h8 : (8 : ℝ) ^ (j + 1) = 8 * (4 ^ j * 2 ^ j) := by
    rw [pow_succ, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]; ring
  have key : 4 * (nA : ℝ) * 2 ^ (i + 1) * 8 ^ (j + 1)
        * ((Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j))
      = 64 * (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) * (4 : ℝ) ^ j / (2 : ℝ) ^ i := by
    rw [h4, h8, pow_succ (2 : ℝ) i]
    field_simp
    ring
  rw [hcard, hK]
  calc _ ≤ _ := hsum
    _ ≤ _ := hmul
    _ = _ := key

end GwExponent.Algebra
