-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgData

/-!
# Sub-part Ig, package IgPart2: kernel-checked blocks 8..11 at `D = 145.40`

Each theorem says that the claimed block bound `igLp i` (Python mirror, `IgData.lean`) is at most the exact block sum
`Σ_{k=1000 i}^{1000 i + 999} igNode 20000 110 k` of GwQ5's Nat checker (`GwQ5.nodeValG`, `GwQ5.sumR`).

## Proof plan
Each `sorry` is replaced by `decide +kernel` (kernel evaluation with GMP `Nat` arithmetic; no `native_decide`),
exactly as `GwQ5.part0` in `GwQ5/Parts.lean`. Test (2026-12-23): six such blocks in one file took 28 s
wall and 5.1 GB peak RSS; four blocks per file stay below the 6 GB cap. Do NOT merge files.
If a block fails, the data in `IgData.lean` is wrong: report it, do not change the statement.
-/

set_option exponentiation.threshold 2048

namespace GwPaper.Ik

theorem igp8 : Nat.ble (igLp 8) (GwQ5.sumR (igNode 20000 110) (1000 * 8) 1000) = true := by
  decide +kernel

theorem igp9 : Nat.ble (igLp 9) (GwQ5.sumR (igNode 20000 110) (1000 * 9) 1000) = true := by
  decide +kernel

theorem igp10 : Nat.ble (igLp 10) (GwQ5.sumR (igNode 20000 110) (1000 * 10) 1000) = true := by
  decide +kernel

theorem igp11 : Nat.ble (igLp 11) (GwQ5.sumR (igNode 20000 110) (1000 * 11) 1000) = true := by
  decide +kernel

end GwPaper.Ik
