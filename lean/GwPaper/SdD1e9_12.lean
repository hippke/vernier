-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs
import GwPaper.ScDefs
import GwPaper.ScSound

/-!
# Sd data chunk 12 of certificate `1e9` (D = 29.4, Cmax = 1000000000): bins 96..103 of 128, 7 edges

Generated rational data of the dual certificate `1e9`
(checked independently in 160-bit interval arithmetic: every edge valid with slack >= 1e-9 abs + 1e-5 rel in `u`, `sAct`).
Do not edit the data.

Proof of `sd_ok_1e9_12`:
```
  have h : (sdD1e9_12.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)
```
Kernel cost: 7 calls of `checkEdge`; no `native_decide`.
-/

namespace GwPaper.Sg

set_option maxRecDepth 100000 in
def sdD1e9_12 : List (List SdEdge) := [
  [⟨0, 24, 96, 328602723, 1073741824, 388185177699, 395141433957, 57, 2, 12845183631336, 50, 206503, 8274754⟩],
  [⟨0, 24, 97, 328602723, 1073741824, 395141433956, 402193097587, 57, 2, 8852204477683, 50, 143504, 5596103⟩],
  [⟨0, 24, 98, 328602723, 1073741824, 402193097586, 409340889883, 57, 2, 6045698949773, 50, 98952, 3750650⟩],
  [⟨0, 24, 99, 328602723, 1073741824, 409340889882, 416585539537, 57, 2, 4091514643206, 50, 67736, 2490942⟩],
  [⟨0, 24, 100, 328602723, 1073741824, 416585539536, 423927782637, 57, 2, 2743611646092, 50, 46067, 1639071⟩],
  [⟨0, 24, 101, 328602723, 1073741824, 423927782636, 431368362671, 57, 2, 1822721792720, 50, 31167, 1068419⟩],
  [⟨0, 24, 102, 328602723, 1073741824, 431368362670, 438908030522, 57, 2, 1199597340236, 50, 21019, 689787⟩],
  []]

theorem sd_ok_1e9_12 : ∀ r ∈ sdD1e9_12.flatten, EdgeValid r.toEdgeQ := by
  have h : (sdD1e9_12.flatten.all (fun r => checkEdge r.toEdgeQ)) = true := by decide +kernel
  intro r hr
  exact checkEdge_sound _ (List.all_eq_true.mp h r hr)

end GwPaper.Sg
