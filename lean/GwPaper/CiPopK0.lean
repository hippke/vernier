-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiPopData

/-!
# CiPopK0: kernel-checked block 0 of the population-power certificate (package of part Ci; kernel leaf)

`ci_part0`: the claimed block value `ciLpart 0` is at most the exact sum of the checker's node values
`ciNode 1000 120 k` for `k = 250·0, …, 250·0 + 249` (equality holds).

## Proof plan
`decide +kernel` (kernel evaluation with GMP-accelerated `Nat` arithmetic; no `native_decide`), exactly as
`GwQ5.part0` (GwQ5/Parts.lean). Timing test: 50 nodes in ≈ 65 s of kernel time (J = 150) under the 6 GB cap,
so this block (250 nodes, J = 120) is expected to take ≈ 4-5 min. Compile with a 6 GB memory cap. If the compile is
killed by the RAM cap, `ciLpart` must be split into smaller blocks; the statement stays unchanged.

-/

namespace GwPaper.Cr

theorem ci_part0 : Nat.ble (ciLpart 0) (GwQ5.sumR (ciNode 1000 120) (250 * 0) 250) = true := by
  decide +kernel

end GwPaper.Cr
