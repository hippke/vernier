-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcCapData

/-!
# Ic: kernel blocks of the capped sum, file 0 (blocks 0..3 of 16, 500 nodes each)

Package `IcCapParts0`. Block `i` covers the right nodes `k = 500 i + 1 … 500 i + 500` of
`icCapVal` (`K = 8000`); `icCapPart i` (`IcCapData.lean`) is the exact block sum. Each block theorem is proved by `decide +kernel` (kernel evaluation
with GMP-accelerated `Nat` arithmetic; no `native_decide`).

## Proof plan
Replace each `sorry` by `decide +kernel`. Measured (2026-12-23, see the design notes of part Ic): one block
of 500 computed nodes takes about 25 s CPU and 1.8 GB above the import footprint; blocks with `k ≥ 3187`
(`λ ≥ 220`) are trivial (`icCapNode` returns `2^128` after one comparison). If a block fails (`Nat.ble … = false`),
the mirror and `IcDefs.lean` disagree: `#eval GwQ5.sumR icCapVal (500*i+1) 500` and report; do not change the
table. If the file exceeds the 6 GB cap, move blocks into a new file `IcCapParts3.lean` (same statements).
-/

namespace GwPaper.Ik

theorem icCap_blk0 : Nat.ble (GwQ5.sumR icCapVal (500 * 0 + 1) 500) (icCapPart 0) = true := by
  decide +kernel

theorem icCap_blk1 : Nat.ble (GwQ5.sumR icCapVal (500 * 1 + 1) 500) (icCapPart 1) = true := by
  decide +kernel

theorem icCap_blk2 : Nat.ble (GwQ5.sumR icCapVal (500 * 2 + 1) 500) (icCapPart 2) = true := by
  decide +kernel

theorem icCap_blk3 : Nat.ble (GwQ5.sumR icCapVal (500 * 3 + 1) 500) (icCapPart 3) = true := by
  decide +kernel

end GwPaper.Ik
