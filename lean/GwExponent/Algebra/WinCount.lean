-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinSort
import GwExponent.Algebra.WinSortedBound

/-!
# Window tuples: the real-box count is `O(n⁴ nA²)` (package `WinCount`)

Difficulty: easy (a near-verbatim copy of part-C `cnt8_bound`).

Statement (`n = m³`, `1 ≤ nA`, `a + nA ≤ n`): `wcnt8 n a nA e c (wch m) ≤ 40320 Ksort n⁴ nA²`.
Source: part-C `Box8Count`.

Proof plan. Copy the proof of `cnt8_bound` (Box8Count.lean): `wcnt8_le_sum_sorted` cast to `ℝ`
(`Nat.cast_le`, `Nat.cast_sum`); each summand `≤ Ksort n⁴ nA²` by `wscnt8_bound m hm hnA hwin (e ∘ σ) c`;
`Finset.sum_const`, `Finset.card_univ`, `card_perm_fin8`, `nsmul_eq_mul`; `ring`.
-/

open Finset

namespace GwExponent.Algebra

theorem wcnt8_bound (m : ℕ) (hm : 1 ≤ m) {a nA : ℕ} (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3)
    (e : Fin 8 → Bool) (c : Fin 3 → ℝ) :
    (wcnt8 (m ^ 3) a nA e c (wch m) : ℝ) ≤ 40320 * (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 := by
  -- Sum over the 8! orderings of the sorted window counts, each bounded by `Ksort n⁴ nA²`.
  have hc : (wcnt8 (m ^ 3) a nA e c (wch m) : ℝ) ≤
      ((∑ σ : Equiv.Perm (Fin 8), wscnt8 (m ^ 3) a nA (e ∘ σ) c (wch m) : ℕ) : ℝ) :=
    Nat.cast_le.2 (wcnt8_le_sum_sorted (m ^ 3) a nA e c (wch m))
  rw [Nat.cast_sum] at hc
  have h2 : ∑ σ : Equiv.Perm (Fin 8), (wscnt8 (m ^ 3) a nA (e ∘ σ) c (wch m) : ℝ) ≤
      ∑ _σ : Equiv.Perm (Fin 8), (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2 :=
    Finset.sum_le_sum fun σ _ => wscnt8_bound m hm hnA hwin (e ∘ σ) c
  rw [Finset.sum_const, Finset.card_univ, card_perm_fin8, nsmul_eq_mul] at h2
  have h3 : ((40320 : ℕ) : ℝ) = 40320 := by norm_num
  rw [h3] at h2
  exact (hc.trans h2).trans_eq (by ring)

end GwExponent.Algebra
