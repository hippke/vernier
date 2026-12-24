-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs
import GwPaper.ScDefs
import GwPaper.ScSound

/-!
# Sd data chunk 14 of certificate `1e9` (D = 29.4, Cmax = 1000000000): bins 112..119 of 128, 0 edges

Generated rational data of the dual certificate `1e9`
(checked independently in 160-bit interval arithmetic: every edge valid with slack >= 1e-9 abs + 1e-5 rel in `u`, `sAct`).
Do not edit the data.

Proof of `sd_ok_1e9_14`:
```
  have h : (sdD1e9_14.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)
```
Kernel cost: 0 calls of `checkEdge`; no `native_decide`.
-/

namespace GwPaper.Sg

set_option maxRecDepth 100000 in
def sdD1e9_14 : List (List SdEdge) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

theorem sd_ok_1e9_14 : ∀ r ∈ sdD1e9_14.flatten, EdgeValid r.toEdgeQ := by
  have h : (sdD1e9_14.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)

end GwPaper.Sg
