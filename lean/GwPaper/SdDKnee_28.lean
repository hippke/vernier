-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs
import GwPaper.ScDefs
import GwPaper.ScSound

/-!
# Sd data chunk 28 of certificate `Knee` (D = 142.37, Cmax = 28800000000): bins 896..927 of 1024, 0 edges

Generated rational data of the dual certificate `Knee`
(checked independently in 160-bit interval arithmetic: every edge valid with slack >= 1e-9 abs + 1e-5 rel in `u`, `sAct`).
Do not edit the data.

Proof of `sd_ok_Knee_28`:
```
  have h : (sdDKnee_28.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)
```
Kernel cost: 0 calls of `checkEdge`; no `native_decide`.
-/

namespace GwPaper.Sg

set_option maxRecDepth 100000 in
def sdDKnee_28 : List (List SdEdge) := [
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
theorem sd_ok_Knee_28 : ∀ r ∈ sdDKnee_28.flatten, EdgeValid r.toEdgeQ := by
  have h : (sdDKnee_28.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)

end GwPaper.Sg
