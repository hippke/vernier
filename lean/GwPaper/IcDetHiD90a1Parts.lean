-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `hi_D90a1` (4 blocks of 1000 nodes, `K = 4000`, `J = 150`)

Package `IcDetHiD90a1Parts`. Node function `icHiD90a1` (`IcDefs.lean`); right nodes `k = 1 … K`, lower bounds of `cdfLo` (`icDetHiNode`).
`icDetHiD90a1Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetHiD90a1_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetHiD90a1_blk0 | … | n + 4, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetHiD90a1_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icHiD90a1 (k+1) : ℝ)) 1000 4`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + 1 + k = 1000 * i + k + 1` by `ring`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD90a1Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 4 blocks of `hi_D90a1` (lower bounds for the kernel checks). -/
def icDetHiD90a1Part : ℕ → ℕ
  | 0 => 610165832787553880686141172300671132693393174067819886713307143439696023913535501546137287492143929084564970298481275869858307672730741106305555705755253505664050681196835037491820258695565926762604344585472044048382372967011810080354
  | 1 => 12413717768007138720232081415453759435629253597492872507735312291527088603452940436042781345602859200700860198116220442754913127954924756799350190108751866819244446569229322715947055504814894646797048238957707976145164014381849071595
  | 2 => 77823884110782042210288382589385858669399565225808103341288306074461997802580373079371932755369776006053976776092782930524656007883104630244474347322675835303288461805296450660397064546756519709520186550663919768703399019791
  | 3 => 9052404657140700108061505690269109916884168680464018948284399043195840778851429439756853340097311852336362250851353814523937896878866583345490628181875521784805968002740773525370941807821252810899829
  | _ => 0

theorem icDetHiD90a1_blk0 : Nat.ble (icDetHiD90a1Part 0) (GwQ5.sumR icHiD90a1 (1000 * 0 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a1_blk1 : Nat.ble (icDetHiD90a1Part 1) (GwQ5.sumR icHiD90a1 (1000 * 1 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a1_blk2 : Nat.ble (icDetHiD90a1Part 2) (GwQ5.sumR icHiD90a1 (1000 * 2 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a1_blk3 : Nat.ble (icDetHiD90a1Part 3) (GwQ5.sumR icHiD90a1 (1000 * 3 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a1_parts_ok : ∀ i < 4, Nat.ble (icDetHiD90a1Part i) (GwQ5.sumR icHiD90a1 (1000 * i + 1) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetHiD90a1_blk0
  | 1, _ => exact icDetHiD90a1_blk1
  | 2, _ => exact icDetHiD90a1_blk2
  | 3, _ => exact icDetHiD90a1_blk3
  | n + 4, h => omega

theorem icDetHiD90a1_sum_ge : (622579550633384903517155295926413283770812943475412432508356249341621335475619120248779390201517764236476385354080912845559343828522174207350261377462294243743867841935936167503691946736299670762125915274723463946133264571349869071569 : ℝ) ≤ ∑ k ∈ Finset.range 4000, (icHiD90a1 (k + 1) : ℝ) := by
  have key : ∀ i ∈ Finset.range 4, ((icDetHiD90a1Part i : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range 1000, (icHiD90a1 (1000 * i + k + 1) : ℝ) := by
    intro i hi
    have h := Nat.le_of_ble_eq_true (icDetHiD90a1_parts_ok i (Finset.mem_range.1 hi))
    rw [GwQ5.sumR_eq] at h
    have e : ∑ k ∈ Finset.range 1000, icHiD90a1 (1000 * i + 1 + k) =
        ∑ k ∈ Finset.range 1000, icHiD90a1 (1000 * i + k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      ring
    rw [e] at h
    exact_mod_cast h
  have hb := GwQ5.sum_blocks (fun k => (icHiD90a1 (k + 1) : ℝ)) 1000 4
  rw [show 1000 * 4 = 4000 from rfl] at hb
  rw [hb]
  refine le_trans ?_ (Finset.sum_le_sum key)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD90a1Part]
  norm_num

end GwPaper.Ik
