-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs
import GwPaper.ScDefs
import GwPaper.ScSound

/-!
# Sd data chunk 14 of certificate `1e8` (D = 9.9, Cmax = 100000000): bins 448..479 of 512, 8 edges

Generated rational data of the dual certificate `1e8`
(checked independently in 160-bit interval arithmetic: every edge valid with slack >= 1e-9 abs + 1e-5 rel in `u`, `sAct`).
Do not edit the data.

Proof of `sd_ok_1e8_14`:
```
  have h : (sdD1e8_14.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)
```
Kernel cost: 8 calls of `checkEdge`; no `native_decide`.
-/

namespace GwPaper.Sg

set_option maxRecDepth 100000 in
def sdD1e8_14 : List (List SdEdge) := [
  [⟨0, 20, 448, 30074836, 1073741824, 412739428981, 414461333826, 128, 5, 352992475136, 50, 23566, 882983⟩],
  [⟨0, 20, 449, 30074836, 1073741824, 414461333825, 416188647124, 128, 5, 352992475136, 50, 22562, 830079⟩],
  [⟨0, 20, 450, 30074836, 1073741824, 416188647123, 417921379359, 128, 5, 351939108444, 50, 21660, 780275⟩],
  [⟨0, 20, 451, 30074836, 1073741824, 417921379358, 419659541040, 128, 5, 318532082971, 50, 19704, 704085⟩],
  [⟨0, 20, 452, 30074836, 1073741824, 419659541039, 421403142698, 128, 5, 288145278034, 50, 17925, 634997⟩],
  [⟨0, 20, 453, 30074836, 1073741824, 421403142697, 423152194889, 128, 5, 260520528082, 50, 16308, 572383⟩],
  [⟨0, 20, 454, 30074836, 1073741824, 423152194888, 424906708188, 128, 5, 235420324347, 50, 14840, 515666⟩],
  [⟨0, 20, 455, 30074836, 1073741824, 424906708187, 426666693199, 128, 5, 212626289840, 50, 13506, 464317⟩],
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
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

theorem sd_ok_1e8_14 : ∀ r ∈ sdD1e8_14.flatten, EdgeValid r.toEdgeQ := by
  have h : (sdD1e8_14.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)

end GwPaper.Sg
