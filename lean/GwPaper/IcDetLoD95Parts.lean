-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `lo_D95` (4 blocks of 1000 nodes, `K = 4000`, `J = 150`)

Package `IcDetLoD95Parts`. Node function `icLoD95` (`IcDefs.lean`); left nodes `k = 0 … K-1`, lower bounds (`icBndNode`).
`icDetLoD95Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetLoD95_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetLoD95_blk0 | … | n + 4, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetLoD95_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icLoD95 k : ℝ)) 1000 4`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + k`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetLoD95Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 4 blocks of `lo_D95` (lower bounds for the kernel checks). -/
def icDetLoD95Part : ℕ → ℕ
  | 0 => 50205180131759642227411237500770022295824933745601963671708303012153120370144214051707118552070141419367496882374262067943060257937663170640530812400513336498721731891260152052801680570655378653274321371
  | 1 => 62563546814576338785513842960049238290056448412083393173089578477972368187956762396052602307610632028869634297047384861766700756013104566410232175325305000917239032149702489001045504464274451431107427119
  | 2 => 62628947397089285556452694349598914240606999172291806615593940449365480895927030203092922786437851675047433920161904803963865826079942656632757427571462788120637550900651262323056739587710076506251216635
  | 3 => 62628947397090807239878918248697810195675976867694531846956429264207380138092481099577561604357118165382867593891238519709808196087822485125282198106199365493907837323507803898575291573529933239141862384
  | _ => 0

theorem icDetLoD95_blk0 : Nat.ble (icDetLoD95Part 0) (GwQ5.sumR icLoD95 (1000 * 0) 1000) = true := by
  decide +kernel

theorem icDetLoD95_blk1 : Nat.ble (icDetLoD95Part 1) (GwQ5.sumR icLoD95 (1000 * 1) 1000) = true := by
  decide +kernel

theorem icDetLoD95_blk2 : Nat.ble (icDetLoD95Part 2) (GwQ5.sumR icLoD95 (1000 * 2) 1000) = true := by
  decide +kernel

theorem icDetLoD95_blk3 : Nat.ble (icDetLoD95Part 3) (GwQ5.sumR icLoD95 (1000 * 3) 1000) = true := by
  decide +kernel

theorem icDetLoD95_parts_ok : ∀ i < 4, Nat.ble (icDetLoD95Part i) (GwQ5.sumR icLoD95 (1000 * i) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetLoD95_blk0
  | 1, _ => exact icDetLoD95_blk1
  | 2, _ => exact icDetLoD95_blk2
  | 3, _ => exact icDetLoD95_blk3
  | n + 4, h => exact (Nat.not_lt.mpr (Nat.le_add_left 4 n) h).elim

theorem icDetLoD95_sum_ge : (238026621740516073809256693059115985022164358197671695307348251203698349592120487750430205250475743288667432693474790253383435036118532878808802613403480491030506152265121707275479216196169839829774827509 : ℝ) ≤ ∑ k ∈ Finset.range 4000, (icLoD95 k : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (icLoD95 k : ℝ)) 1000 4
  rw [show 1000 * 4 = 4000 from rfl] at hb
  have key : ∀ i ∈ Finset.range 4, ((icDetLoD95Part i : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range 1000, (icLoD95 (1000 * i + k) : ℝ) := by
    intro i hi
    have h := Nat.le_of_ble_eq_true (icDetLoD95_parts_ok i (Finset.mem_range.1 hi))
    rw [GwQ5.sumR_eq] at h
    exact_mod_cast h
  have hs := Finset.sum_le_sum key
  refine le_trans (le_of_eq ?_) (hs.trans (le_of_eq hb.symm))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetLoD95Part]
  norm_num

end GwPaper.Ik
