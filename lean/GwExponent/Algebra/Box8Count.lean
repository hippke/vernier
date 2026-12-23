-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Sort
import GwExponent.Algebra.Box8SortedBound

/-!
# Box8 (part C): the real-box count is `O(n⁶)`

Difficulty: easy.

Statement: `cnt8 n e c (wch m) ≤ 40320 Ksort n⁶` for `n = m³`, `m ≥ 1`, every `e`, `c`.

Plan: `cnt8_le_sum_sorted` cast to `ℝ`; each summand `≤ Ksort n⁶` (`scnt8_bound` with `e ∘ σ`);
`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`, `card_perm_fin8`, `nsmul_eq_mul`.
-/

open Finset

namespace GwExponent.Algebra

theorem cnt8_bound (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool) (c : Fin 3 → ℝ) :
    (cnt8 (m ^ 3) e c (wch m) : ℝ) ≤ 40320 * (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6 := by
  -- Sum over the 8! orderings of the sorted counts, each bounded by `Ksort n⁶`.
  have hc : (cnt8 (m ^ 3) e c (wch m) : ℝ) ≤
      ((∑ σ : Equiv.Perm (Fin 8), scnt8 (m ^ 3) (e ∘ σ) c (wch m) : ℕ) : ℝ) :=
    Nat.cast_le.2 (cnt8_le_sum_sorted (m ^ 3) e c (wch m))
  rw [Nat.cast_sum] at hc
  have h2 : ∑ σ : Equiv.Perm (Fin 8), (scnt8 (m ^ 3) (e ∘ σ) c (wch m) : ℝ) ≤
      ∑ _σ : Equiv.Perm (Fin 8), (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6 :=
    Finset.sum_le_sum fun σ _ => scnt8_bound m hm (e ∘ σ) c
  rw [Finset.sum_const, Finset.card_univ, card_perm_fin8, nsmul_eq_mul] at h2
  have h3 : ((40320 : ℕ) : ℝ) = 40320 := by norm_num
  rw [h3] at h2
  exact (hc.trans h2).trans_eq (by ring)

end GwExponent.Algebra
