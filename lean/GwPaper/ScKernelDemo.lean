-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScSound

/-!
# Sc: kernel demonstration of `checkEdge` (no `sorry` of its own; not a package)

* `demo_edge_true`: one edge in the NON-trivial branch (`u + sAct > 0`): `λ = 10`, `t = 25.7`,
  `s = 100`, `p0 = 1/20`, `cF = 3·10⁻⁷`, `u = -1.33·10⁻³`, `sAct = 0.94`; the checker certifies
  `capH0 ≥ 0.96477` and `capE ≤ 444.476` (mpmath values from direct quadrature of the definitions:
  `0.964766707375`, `444.475537981`). Kernel time: well below 1 s.
* `demo_edge_valid`: its real meaning via `checkEdge_sound` (vacuity guard for `EdgeValid`: the cap branch
  is reachable with nontrivial numbers).
* `demo_big`: an edge at `λ ∈ [549, 550]` (largest noncentrality of the notes' certificates; precision
  `scPrec = 985` bits, 539 Poisson and 419 series terms) is evaluated by the kernel in about 0.35 s.
A wrong claim (`u = -1.30·10⁻³ > -p0 σ/(2 v₀) = -1.3236·10⁻³`) is rejected (`decide` fails).
Kernel cost for Sd: about 0.05-0.35 s per edge (largest for `λ ≈ 550`), memory well below 1 GB.
-/

namespace GwPaper.Sg

set_option maxRecDepth 100000

theorem demo_edge_true :
    checkEdge ⟨10, 10, 257 / 10, 100, 1 / 20, 3 / 10000000, -133 / 100000, 94 / 100⟩ = true := by
  decide +kernel

theorem demo_edge_valid : EdgeValid ⟨10, 10, 257 / 10, 100, 1 / 20, 3 / 10000000, -133 / 100000, 94 / 100⟩ :=
  checkEdge_sound _ demo_edge_true

theorem demo_big :
    (scEdgeNums ⟨549, 550, 407 / 10, 0, 9 / 10, 3 / 10000000, 0, 0⟩).map
      (fun r => decide (r.1 ≤ 2 ∧ r.2.1 ≤ 10 ^ 100)) = some true := by
  decide +kernel

end GwPaper.Sg
