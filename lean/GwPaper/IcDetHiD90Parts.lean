-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `hi_D90` (5 blocks of 1000 nodes, `K = 5000`, `J = 150`)

Package `IcDetHiD90Parts`. Node function `icHiD90` (`IcDefs.lean`); right nodes `k = 1 … K`, lower bounds of `cdfLo` (`icDetHiNode`).
`icDetHiD90Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetHiD90_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetHiD90_blk0 | … | n + 5, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetHiD90_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icHiD90 (k+1) : ℝ)) 1000 5`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + 1 + k = 1000 * i + k + 1` by `ring`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD90Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 5 blocks of `hi_D90` (lower bounds for the kernel checks). -/
def icDetHiD90Part : ℕ → ℕ
  | 0 => 717658954619471579670030582469485884973715334142026103088620681952789555486451891283764105111548668485687999913150263369226630923939386226969808747882598985279405307574292662610400766030538694210038694254613249729712506652273160219752
  | 1 => 60026847378501383552706244866715384646999979874336796216152749925933911008801123044474604012436597310009214504830774252384644407966106301331403311721170427472829635265336929261623130173736387964206889373459964488541189450341148221160
  | 2 => 2804995322611420566156640113400765047991398168973111972291026043405518795135550390532629718210998896574530409903350330454649145758277489628916552757909665345680956801121606968586220529241659269533411748576646705806330199293845900
  | 3 => 1459566008689459035342004868887751022103009655981536732404059642012555034092597745847762394125784769368581548414898137524838891232489053730936634772029647517432479121879450795877428798483110145407463197048002662104880
  | 4 => 1146817768548039657493490149395111484812219446955173441248722634573308212013020984722854829525259079943713788376232339459387247914043685719778767289510423348762235875388256819245152820575304
  | _ => 0

theorem icDetHiD90_blk0 : Nat.ble (icDetHiD90Part 0) (GwQ5.sumR icHiD90 (1000 * 0 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90_blk1 : Nat.ble (icDetHiD90Part 1) (GwQ5.sumR icHiD90 (1000 * 1 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90_blk2 : Nat.ble (icDetHiD90Part 2) (GwQ5.sumR icHiD90 (1000 * 2 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90_blk3 : Nat.ble (icDetHiD90Part 3) (GwQ5.sumR icHiD90 (1000 * 3 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90_blk4 : Nat.ble (icDetHiD90Part 4) (GwQ5.sumR icHiD90 (1000 * 4 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90_parts_ok : ∀ i < 5, Nat.ble (icDetHiD90Part i) (GwQ5.sumR icHiD90 (1000 * i + 1) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetHiD90_blk0
  | 1, _ => exact icDetHiD90_blk1
  | 2, _ => exact icDetHiD90_blk2
  | 3, _ => exact icDetHiD90_blk3
  | 4, _ => exact icDetHiD90_blk4
  | n + 5, h => omega

theorem icDetHiD90_sum_ge : (777688606993295576102868992665773705727768175449100663067795036379793753813219276703403722801474663891078817647483922353544263118804217855888812152359369429586554855213326144955157324083022409221367264285167811660679518725969084966996 : ℝ) ≤ ∑ k ∈ Finset.range 5000, (icHiD90 (k + 1) : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (icHiD90 (k + 1) : ℝ)) 1000 5
  rw [show 1000 * 5 = 5000 from rfl] at hb
  rw [hb]
  have hle : ∑ i ∈ Finset.range 5, (icDetHiD90Part i : ℝ) ≤
      ∑ i ∈ Finset.range 5, ∑ k ∈ Finset.range 1000, (icHiD90 (1000 * i + k + 1) : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Nat.le_of_ble_eq_true (icDetHiD90_parts_ok i (Finset.mem_range.1 hi))
    rw [GwQ5.sumR_eq] at h
    have h2 : (∑ k ∈ Finset.range 1000, (icHiD90 (1000 * i + 1 + k) : ℝ)) =
        ∑ k ∈ Finset.range 1000, (icHiD90 (1000 * i + k + 1) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show 1000 * i + k + 1 = 1000 * i + 1 + k by ring]
    rw [← h2]
    exact_mod_cast h
  refine le_trans (le_of_eq ?_) hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD90Part]
  norm_num

end GwPaper.Ik
