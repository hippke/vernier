-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): degenerate tuples

Difficulty: easy.

Statement: at most `256 n²` tuples `l ∈ grid8 n` have every entry equal to `l 0` or `l 7`.

Plan: the set is contained in the image of `range n ×ˢ range n ×ˢ (univ : Finset (Fin 8 → Bool))`
under `(u, v, b) ↦ fun k => if b k then u else v` (preimage of `l`: `(l 0, l 7, fun k => decide
(l k = l 0))`); `Finset.card_le_card`, `Finset.card_image_le`, `Finset.card_product`,
`Fintype.card_fun`/`Fintype.card_bool` (`2^8 = 256`).
-/

open Finset

namespace GwExponent.Algebra

/-- A degenerate tuple is determined by its two values `l 0`, `l 7` and the pattern `k ↦ (l k = l 0)`. -/
private def degenParam (p : ℕ × (ℕ × (Fin 8 → Bool))) : Fin 8 → ℕ :=
  fun k => if p.2.2 k then p.1 else p.2.1

theorem degen_card (n : ℕ) : ((grid8 n).filter fun l => Degen8 l).card ≤ 256 * n ^ 2 := by
  classical
  have hsub : (grid8 n).filter (fun l => Degen8 l) ⊆
      (range n ×ˢ (range n ×ˢ (univ : Finset (Fin 8 → Bool)))).image degenParam := by
    intro l hl
    simp only [grid8, mem_filter, Fintype.mem_piFinset, mem_range] at hl
    obtain ⟨hlt, hdeg⟩ := hl
    rw [mem_image]
    refine ⟨(l 0, l 7, fun k => decide (l k = l 0)), ?_, ?_⟩
    · simp only [mem_product, mem_range, mem_univ, and_true]
      exact ⟨hlt 0, hlt 7⟩
    · funext k
      simp only [degenParam]
      rcases hdeg k with h | h <;> by_cases hk : l k = l 0
      · simp [hk]
      · simp [h]
      · simp [hk]
      · simp [h]
        exact fun e => e.symm
  calc ((grid8 n).filter fun l => Degen8 l).card
      ≤ ((range n ×ˢ (range n ×ˢ (univ : Finset (Fin 8 → Bool)))).image degenParam).card :=
        card_le_card hsub
    _ ≤ (range n ×ˢ (range n ×ˢ (univ : Finset (Fin 8 → Bool)))).card := card_image_le
    _ = n * (n * 2 ^ 8) := by
        rw [card_product, card_product, card_range, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
    _ = 256 * n ^ 2 := by ring

end GwExponent.Algebra
