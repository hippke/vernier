-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShInsts
import GwPaper.ShBlock

/-!
# ShBlockOrd: the block read order is a `LazyOrd`


Statements: `bord_nodup`, `bord_length`, `bord_cover`, `blen_le`; definition
`blockOrd B r C hC : LazyOrd (B × Fin r) C` (`ord = bord r`, `len = blen r`; no sorry in the def).
The transcript length `C` is a parameter with `hC : r * Fintype.card B = C`, so that for
`B = Fin nInst` one can use `C = 4 * nInst` without unfolding `Fintype.card (Fin nInst)`.

## Proof plan
* `bord_nodup`: `nodup_flatMap_block (Prog.lpad_nodup (nodup_instsOf L))`.
* `bord_length`: `length_flatMap_block`, `Prog.length_lpad (nodup_instsOf L)`, `hC`.
* `bord_cover`: `unfold bord blen`; `(lpad I).take |I| = I` (`take_length_of_prefix (prefix_lpad I)`)
  so by `take_flatMap_block` the prefix is `I.flatMap (blockOf r)`; `t ∈` it by `mem_flatMap_block`
  and `(mem_instsOf L t.1).2 ⟨t.2, ht⟩`.
* `blen_le`: `(nodup_instsOf L).length_le_card` (`List.Nodup.length_le_card`), times `r`, `hC`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] [Fintype B] {r : ℕ}

theorem bord_nodup (L : List (B × Fin r)) : (bord r L).Nodup := by
  unfold bord
  exact nodup_flatMap_block (Prog.lpad_nodup (nodup_instsOf L))

theorem bord_length {C : ℕ} (hC : r * Fintype.card B = C) (L : List (B × Fin r)) :
    (bord r L).length = C := by
  unfold bord
  rw [length_flatMap_block, Prog.length_lpad (nodup_instsOf L), hC]

theorem bord_cover (L : List (B × Fin r)) : ∀ t ∈ L, t ∈ (bord r L).take (blen r L) := by
  intro t ht
  unfold bord blen
  rw [take_flatMap_block (lpad (instsOf L)) (instsOf L).length,
    take_length_of_prefix (prefix_lpad (instsOf L)), mem_flatMap_block, mem_instsOf]
  exact ⟨t.2, ht⟩

theorem blen_le {C : ℕ} (hC : r * Fintype.card B = C) (L : List (B × Fin r)) : blen r L ≤ C := by
  unfold blen
  rw [← hC]
  exact Nat.mul_le_mul le_rfl (nodup_instsOf L).length_le_card

variable (B) in
/-- The block (instant) read order as a `LazyOrd`. -/
def blockOrd (r C : ℕ) (hC : r * Fintype.card B = C) : LazyOrd (B × Fin r) C where
  ord := bord r
  len := blen r
  nodup := bord_nodup
  length := bord_length hC
  cover := bord_cover
  len_le := blen_le hC

end GwPaper.Sg
