-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Degen
import GwExponent.Algebra.Box8Cover

/-!
# Box8 (part C): decomposition of the sorted count into degenerate tuples and types

Difficulty: easy.

Statement: `scnt8 n e c w ≤ 256 n² + ∑_p ∑_{i ≤ log₂ n} ∑_{j < i} |tset8 n e c w p i j|`.

Plan: the sorted box set is contained in `(grid8 n).filter Degen8 ∪ ⋃_{p,i,j} tset8 n e c w p i j`
(`cover_typ` for the non-degenerate ones); `Finset.card_union_le`, `Finset.card_biUnion_le`
(three times), `degen_card`.
-/

open Finset

namespace GwExponent.Algebra

theorem scnt8_le_decomp (n : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) :
    scnt8 n e c w ≤ 256 * n ^ 2 +
      ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 n + 1), ∑ j ∈ range i, (tset8 n e c w p i j).card := by
  -- the union of all type sets `tset8 n e c w p i j` over the indices of the decomposition
  let U : Finset (Fin 8 → ℕ) :=
    univ.biUnion fun p => (range (Nat.log 2 n + 1)).biUnion fun i =>
      (range i).biUnion fun j => tset8 n e c w p i j
  -- every sorted box tuple is degenerate or has a type
  have hsub : (grid8 n).filter (fun l => Sorted8 l ∧ inBox c w (mom8 n e l)) ⊆
      (grid8 n).filter (fun l => Degen8 l) ∪ U := by
    intro l hl
    rw [mem_filter] at hl
    obtain ⟨hgrid, hsort, hbox⟩ := hl
    by_cases hd : Degen8 l
    · exact mem_union_left _ (mem_filter.mpr ⟨hgrid, hd⟩)
    · obtain ⟨p, i, hi, j, hj, htyp⟩ := cover_typ n l hgrid hsort hd
      refine mem_union_right _ (mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩)
      refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, hj, ?_⟩⟩
      exact mem_filter.mpr ⟨hgrid, hsort, hbox, htyp⟩
  -- counting the union of type sets
  have hU : U.card ≤ ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 n + 1), ∑ j ∈ range i,
      (tset8 n e c w p i j).card := by
    refine card_biUnion_le.trans (sum_le_sum fun p _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact card_biUnion_le
  calc scnt8 n e c w
      = ((grid8 n).filter (fun l => Sorted8 l ∧ inBox c w (mom8 n e l))).card := rfl
    _ ≤ ((grid8 n).filter (fun l => Degen8 l) ∪ U).card := card_le_card hsub
    _ ≤ ((grid8 n).filter (fun l => Degen8 l)).card + U.card := card_union_le _ _
    _ ≤ 256 * n ^ 2 + ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 n + 1), ∑ j ∈ range i,
          (tset8 n e c w p i j).card := add_le_add (degen_card n) hU

end GwExponent.Algebra
