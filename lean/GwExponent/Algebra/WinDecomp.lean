-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinDegen
import GwExponent.Algebra.WinCover

/-!
# Window tuples: decomposition of the sorted count into degenerate tuples and types (package `WinDecomp`)

Difficulty: easy (a near-verbatim copy of part-C `scnt8_le_decomp`).

Statement: `wscnt8 n a nA e c w ≤ 256 nA² + ∑_p ∑_{i ≤ log₂ nA} ∑_{j < i} |wtset8 n a nA e c w p i j|`.
Source: part-C `Box8Decomp` (FACTORS Lemma 1.1 (c), see `WinDefs`).

Proof plan. Copy the proof of `scnt8_le_decomp` (Box8Decomp.lean) with `grid8 n` → `wgrid8 a nA`,
`tset8` → `wtset8`, `Nat.log 2 n` → `Nat.log 2 nA`, `cover_typ n` → `wcover_typ a nA`,
`degen_card n` → `wdegen_card a nA`.
-/

open Finset

namespace GwExponent.Algebra

theorem wscnt8_le_decomp (n a nA : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) :
    wscnt8 n a nA e c w ≤ 256 * nA ^ 2 +
      ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i, (wtset8 n a nA e c w p i j).card := by
  -- the union of all type sets `wtset8 n a nA e c w p i j` over the indices of the decomposition
  let U : Finset (Fin 8 → ℕ) :=
    univ.biUnion fun p => (range (Nat.log 2 nA + 1)).biUnion fun i =>
      (range i).biUnion fun j => wtset8 n a nA e c w p i j
  -- every sorted window box tuple is degenerate or has a type
  have hsub : (wgrid8 a nA).filter (fun l => Sorted8 l ∧ inBox c w (mom8 n e l)) ⊆
      (wgrid8 a nA).filter (fun l => Degen8 l) ∪ U := by
    intro l hl
    rw [mem_filter] at hl
    obtain ⟨hgrid, hsort, hbox⟩ := hl
    by_cases hd : Degen8 l
    · exact mem_union_left _ (mem_filter.mpr ⟨hgrid, hd⟩)
    · obtain ⟨p, i, hi, j, hj, htyp⟩ := wcover_typ a nA l hgrid hsort hd
      refine mem_union_right _ (mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩)
      refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, hj, ?_⟩⟩
      exact mem_filter.mpr ⟨hgrid, hsort, hbox, htyp⟩
  -- counting the union of type sets
  have hU : U.card ≤ ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i,
      (wtset8 n a nA e c w p i j).card := by
    refine card_biUnion_le.trans (sum_le_sum fun p _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact card_biUnion_le
  calc wscnt8 n a nA e c w
      = ((wgrid8 a nA).filter (fun l => Sorted8 l ∧ inBox c w (mom8 n e l))).card := rfl
    _ ≤ ((wgrid8 a nA).filter (fun l => Degen8 l) ∪ U).card := card_le_card hsub
    _ ≤ ((wgrid8 a nA).filter (fun l => Degen8 l)).card + U.card := card_union_le _ _
    _ ≤ 256 * nA ^ 2 + ∑ p : Fin 8, ∑ i ∈ range (Nat.log 2 nA + 1), ∑ j ∈ range i,
          (wtset8 n a nA e c w p i j).card := add_le_add (wdegen_card a nA) hU

end GwExponent.Algebra
