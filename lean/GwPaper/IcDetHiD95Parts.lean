-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `hi_D95` (3 blocks of 1000 nodes, `K = 3000`, `J = 150`)

Package `IcDetHiD95Parts`. Node function `icHiD95` (`IcDefs.lean`); right nodes `k = 1 … K`, lower bounds of `cdfLo` (`icDetHiNode`).
`icDetHiD95Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetHiD95_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetHiD95_blk0 | … | n + 3, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetHiD95_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icHiD95 (k+1) : ℝ)) 1000 3`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + 1 + k = 1000 * i + k + 1` by `ring`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD95Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 3 blocks of `hi_D95` (lower bounds for the kernel checks). -/
def icDetHiD95Part : ℕ → ℕ
  | 0 => 234135363814931175306195049543452888387061614245927217988913751364026155126949388028009142900476375001296113572882153479975234906333787670158669138072336488637894780965711799858029240954836502193298477330996734141792864663485056630524
  | 1 => 9207422445042939627671111210366713155753575074296489642420783865920392555155831031840031384664608853595681943335167467100564239477416785611026504066430342943549123817643089236894175808101471739862442520441626031685460984733153632
  | 2 => 33876530528938333959807404207174392490350387469437034606632339692975938927927625808332476501110675081490237454979920792927834970163341407283883462987503388014631864877187927961821943870608773736585245228
  | _ => 0

theorem icDetHiD95_blk0 : Nat.ble (icDetHiD95Part 0) (GwQ5.sumR icHiD95 (1000 * 0 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD95_blk1 : Nat.ble (icDetHiD95Part 1) (GwQ5.sumR icHiD95 (1000 * 1 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD95_blk2 : Nat.ble (icDetHiD95Part 2) (GwQ5.sumR icHiD95 (1000 * 2 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD95_parts_ok : ∀ i < 3, Nat.ble (icDetHiD95Part i) (GwQ5.sumR icHiD95 (1000 * i + 1) 1000) = true := by
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact icDetHiD95_blk0
  · exact icDetHiD95_blk1
  · exact icDetHiD95_blk2

theorem icDetHiD95_sum_ge : (234144571237376218245822720654697131630746306154961321882763346540382425906973980893647615271554015549077636880633821123943446145654755324399260085369330753951001671496813326410253638518659235529915527701478997711695158898206375029384 : ℝ) ≤ ∑ k ∈ Finset.range 3000, (icHiD95 (k + 1) : ℝ) := by
  have key : (234144571237376218245822720654697131630746306154961321882763346540382425906973980893647615271554015549077636880633821123943446145654755324399260085369330753951001671496813326410253638518659235529915527701478997711695158898206375029384 : ℝ) = ∑ i ∈ Finset.range 3, ((icDetHiD95Part i : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD95Part]
    norm_num
  have hb := GwQ5.sum_blocks (fun k => (icHiD95 (k + 1) : ℝ)) 1000 3
  rw [show 1000 * 3 = 3000 from rfl] at hb
  refine le_trans (le_of_eq key) ?_
  rw [hb]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (icDetHiD95_parts_ok i (Finset.mem_range.1 hi))
  have h3 : ∑ k ∈ Finset.range 1000, icHiD95 (1000 * i + 1 + k) =
      ∑ k ∈ Finset.range 1000, icHiD95 (1000 * i + k + 1) :=
    Finset.sum_congr rfl fun k _ => by rw [show 1000 * i + 1 + k = 1000 * i + k + 1 by omega]
  rw [GwQ5.sumR_eq, h3] at h
  exact_mod_cast h

end GwPaper.Ik
