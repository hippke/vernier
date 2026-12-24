-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpEdgeSound

/-!
# SpKernelDemo (no sorry of its own; not a package)

Measured with `decide +kernel`: `spCheckEdge` on 10 real edges of the knee certificate (bins 256.., λR ≈ 58,
λL ≈ 0.7) is accepted; a copy with `mR` raised by 1 % is rejected (`decide` fails).
`demo_edge_valid` is the vacuity guard of `EdgePhysValid`: a real edge in the non-trivial branch.
-/

namespace GwPaper.Sp

open GwPaper.Op

/-- Edge 0 of bin 256 of the knee certificate (D = 142.37). -/
def demoEdge : SpEdge :=
  ⟨23, 28, 256, 9191742678, 242810637, 249836183820, 251139957617, 3036485273, 3084397332, 317, 10, 103, 10,
    28775778159, 1095332912230, 1144868225628546, 1230342661879, 23905301958758860, 268752231139, 50, 357252237,
    22235873426⟩

set_option maxRecDepth 100000 in
theorem demo_edge_true : spCheckEdge demoEdge = true := by
  decide +kernel

theorem demo_edge_valid : EdgePhysValid demoEdge.toEdgePhysQ :=
  spCheckEdge_sound _ demo_edge_true

end GwPaper.Sp
