-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpEdgeSound

/-!
# Sp data chunk 31 of certificate `KneeC` (D = 142.37, Cmax = 24700000000): bins 496..511 of 512, 0 edges

Generated certificate data, checked independently in 160-bit interval arithmetic and by an exact integer
mirror of `spCheckEdge`. Do not edit.

Proofs: one `decide +kernel` per block of <= 25 edges (1 blocks; kernel memory
grows ~10 MB per edge within one declaration, measured: 100 edges in one declaration 5.4 GB peak, in 4 declarations
4.6 GB), then `spCheckEdge_sound`; the chunk theorem `sp_ok_KneeC_31` is assembled from the blocks.
Expected compile time ~1.2 s per edge. Never `native_decide`.
-/

namespace GwPaper.Sp

open GwPaper.Op

set_option maxRecDepth 100000 in
def spDKneeC_31_00 : List (List SpEdge) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

set_option maxRecDepth 100000 in
theorem sp_okb_KneeC_31_00 : ∀ r ∈ spDKneeC_31_00.flatten, EdgePhysValid r.toEdgePhysQ := by
  have h : (spDKneeC_31_00.flatten.all spCheckEdge) = true := by decide +kernel
  intro r hr
  exact spCheckEdge_sound _ (List.all_eq_true.mp h r hr)

/-- Chunk 31: bins 496..511. -/
def spDKneeC_31 : List (List SpEdge) := spDKneeC_31_00

set_option linter.unusedSimpArgs false in
theorem sp_ok_KneeC_31 : ∀ r ∈ spDKneeC_31.flatten, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  exact sp_okb_KneeC_31_00 r hr

end GwPaper.Sp
