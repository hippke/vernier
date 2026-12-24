-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpEdgeSound

/-!
# Sp data chunk 23 of certificate `KneeC` (D = 142.37, Cmax = 24700000000): bins 368..383 of 512, 8 edges

Generated certificate data, checked independently in 160-bit interval arithmetic and by an exact integer
mirror of `spCheckEdge`. Do not edit.

Proofs: one `decide +kernel` per block of <= 25 edges (1 blocks; kernel memory
grows ~10 MB per edge within one declaration, measured: 100 edges in one declaration 5.4 GB peak, in 4 declarations
4.6 GB), then `spCheckEdge_sound`; the chunk theorem `sp_ok_KneeC_23` is assembled from the blocks.
Expected compile time ~1.2 s per edge. Never `native_decide`.
-/

namespace GwPaper.Sp

open GwPaper.Op

set_option maxRecDepth 100000 in
def spDKneeC_23_00 : List (List SpEdge) := [
  [⟨0, 27, 368, 8820238084, 1073741824, 413260214111, 415141873970, 288162230, 296307659, 317, 10, 371, 10, 19542373, 1099511517381, 1152352350, 1102910114000, 32170882454, 2623117662, 50, 398507, 12369279⟩],
  [⟨0, 27, 369, 8820238084, 1073741824, 415141873969, 417029952217, 280185905, 288162231, 317, 10, 371, 10, 17720979, 1099511517396, 963063444, 1102795576918, 27636861032, 2480704462, 50, 369338, 11072912⟩],
  [⟨0, 27, 370, 8820238084, 1073741824, 417029952216, 418924463433, 272376326, 280185906, 317, 10, 371, 10, 16059850, 1099511517411, 810916887, 1102685051479, 24379189247, 2345110360, 50, 346870, 9816219⟩],
  [⟨0, 27, 371, 8820238084, 1073741824, 418924463432, 420825422213, 264731152, 272376327, 317, 10, 371, 10, 14545808, 1099511517426, 692700504, 1102578392640, 22476017557, 2216052848, 50, 333038, 8551151⟩],
  [⟨0, 27, 372, 8820238084, 1073741824, 420825422212, 422732843168, 257248060, 264731153, 317, 10, 371, 10, 13166670, 1099511517439, 607230213, 1102475459747, 22146934818, 2093259290, 50, 330574, 7216368⟩],
  [⟨0, 27, 373, 8820238084, 1073741824, 422732843167, 424646740928, 249924742, 257248061, 317, 10, 371, 10, 11911188, 1099511517453, 555853127, 1102376117704, 23814753218, 1976466681, 50, 342778, 5741212⟩],
  [⟨0, 27, 374, 8820238084, 1073741824, 424646740927, 426567130138, 242758908, 249924743, 317, 10, 371, 10, 10768976, 1099511517466, 543307782, 1102280235267, 28203017434, 1865421313, 50, 373007, 4054884⟩],
  [⟨0, 27, 375, 8820238084, 1073741824, 426567130137, 428494025459, 235748284, 242758909, 317, 10, 371, 10, 9730456, 1099511517478, 579118682, 1102187686216, 36488162573, 1759878554, 50, 424253, 2093934⟩],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

set_option maxRecDepth 100000 in
theorem sp_okb_KneeC_23_00 : ∀ r ∈ spDKneeC_23_00.flatten, EdgePhysValid r.toEdgePhysQ := by
  have h : (spDKneeC_23_00.flatten.all spCheckEdge) = true := by decide +kernel
  intro r hr
  exact spCheckEdge_sound _ (List.all_eq_true.mp h r hr)

/-- Chunk 23: bins 368..383. -/
def spDKneeC_23 : List (List SpEdge) := spDKneeC_23_00

set_option linter.unusedSimpArgs false in
theorem sp_ok_KneeC_23 : ∀ r ∈ spDKneeC_23.flatten, EdgePhysValid r.toEdgePhysQ := by
  intro r hr
  exact sp_okb_KneeC_23_00 r hr

end GwPaper.Sp
