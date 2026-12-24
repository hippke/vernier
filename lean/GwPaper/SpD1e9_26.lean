-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpEdgeSound

/-!
# Sp data chunk 26 of certificate `1e9` (D = 31.3, Cmax = 1000000000): bins 416..431 of 512, 1 edges

Generated certificate data, checked independently in 160-bit interval arithmetic and by an exact integer
mirror of `spCheckEdge`. Do not edit.

Proofs: one `decide +kernel` per block of <= 25 edges (1 blocks; kernel memory
grows ~10 MB per edge within one declaration, measured: 100 edges in one declaration 5.4 GB peak, in 4 declarations
4.6 GB), then `spCheckEdge_sound`; the chunk theorem `sp_ok_1e9_26` is assembled from the blocks.
Expected compile time ~1.2 s per edge. Never `native_decide`.
-/

namespace GwPaper.Sp

open GwPaper.Op

set_option maxRecDepth 100000 in
def spD1e9_26_00 : List (List SpEdge) := [
  [⟨0, 22, 416, 336535072, 1073741824, 403443878612, 405185673723, 44308357, 46203637, 128, 5, 334, 5, 2520757, 1099511517824, 2038775, 1100028861442, 119190457, 63650294, 50, 124013, 288550⟩],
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
theorem sp_okb_1e9_26_00 : ∀ r ∈ spD1e9_26_00.flatten, EdgePhysValid r.toEdgePhysQ := by
  have h : (spD1e9_26_00.flatten.all spCheckEdge) = true := by decide +kernel
  intro r hr
  exact spCheckEdge_sound _ (List.all_eq_true.mp h r hr)

/-- Chunk 26: bins 416..431. -/
def spD1e9_26 : List (List SpEdge) := spD1e9_26_00

set_option linter.unusedSimpArgs false in
theorem sp_ok_1e9_26 : ∀ r ∈ spD1e9_26.flatten, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  exact sp_okb_1e9_26_00 r hr

end GwPaper.Sp
