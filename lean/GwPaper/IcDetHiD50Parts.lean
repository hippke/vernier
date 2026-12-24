-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `hi_D50` (8 blocks of 1000 nodes, `K = 8000`, `J = 150`)

Package `IcDetHiD50Parts`. Node function `icHiD50` (`IcDefs.lean`); right nodes `k = 1 … K`, lower bounds of `cdfLo` (`icDetHiNode`).
`icDetHiD50Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetHiD50_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetHiD50_blk0 | … | n + 8, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetHiD50_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icHiD50 (k+1) : ℝ)) 1000 8`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + 1 + k = 1000 * i + k + 1` by `ring`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD50Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 8 blocks of `hi_D50` (lower bounds for the kernel checks). -/
def icDetHiD50Part : ℕ → ℕ
  | 0 => 1552459531545880651588623134052865136952760024433884208981189050510850254414685583202435672747239265299754290827639416194769015441758056725488649740725215642975361523553612854113803768508072965121968298366190772810654899514440459530524
  | 1 => 1551716327268866996950993809247187718390049721555632324515053182278452001399350542989115541782660523099720099165280267269230795992933048593107066559765701428663380648731527703993519459603652419196007949420680484661820737579412987141148
  | 2 => 1528420828900280947915830322842872864877628226228238674162358174616236815104293782374511333002190404726194870536423740612896412074413218155971469455424511535043383382977303099238259673268622345359745874012872919344693925527831703795484
  | 3 => 1213076848344967537139666606904048306304479503530638602754834332483086739437773902261789756512018799447343501380236414870325908494257946314505032042126916850918904737334083969055820360470625700995148340011860840818560849053968200740060
  | 4 => 354459241639825556032527471080355675140885160237629739261909426898691910055618386452782195177329356737736186630357692805032085806565093758139777834040733168533513513601114703523840220372966625145448909789921937765984158288374245325360
  | 5 => 12308325000532082120992975097015895314178380698106527286766432794848629334144552147831373332884945216836583860026279802944300881047815427138590229408655174952495248618589369036088970326109163555431287881188532702735139308516506263164
  | 6 => 14535225658815792784929862505415604502110640814237617005294830053517792663459778891837547422163698619149971806507799271412868788546992470564144511349607903598492677005470545696912788994882675269712400393385223661531078233128971816
  | 7 => 167795198019808757214011494293642434239712736393012536569976898984144748533353028249070117662703295389093811462790187783696803717915482556056119193089660820570549238087344885909493731895795698730355780127240045126534255585524
  | _ => 0

theorem icDetHiD50_blk0 : Nat.ble (icDetHiD50Part 0) (GwQ5.sumR icHiD50 (1000 * 0 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk1 : Nat.ble (icDetHiD50Part 1) (GwQ5.sumR icHiD50 (1000 * 1 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk2 : Nat.ble (icDetHiD50Part 2) (GwQ5.sumR icHiD50 (1000 * 2 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk3 : Nat.ble (icDetHiD50Part 3) (GwQ5.sumR icHiD50 (1000 * 3 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk4 : Nat.ble (icDetHiD50Part 4) (GwQ5.sumR icHiD50 (1000 * 4 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk5 : Nat.ble (icDetHiD50Part 5) (GwQ5.sumR icHiD50 (1000 * 5 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk6 : Nat.ble (icDetHiD50Part 6) (GwQ5.sumR icHiD50 (1000 * 6 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_blk7 : Nat.ble (icDetHiD50Part 7) (GwQ5.sumR icHiD50 (1000 * 7 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD50_parts_ok : ∀ i < 8, Nat.ble (icDetHiD50Part i) (GwQ5.sumR icHiD50 (1000 * i + 1) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetHiD50_blk0
  | 1, _ => exact icDetHiD50_blk1
  | 2, _ => exact icDetHiD50_blk2
  | 3, _ => exact icDetHiD50_blk3
  | 4, _ => exact icDetHiD50_blk4
  | 5, _ => exact icDetHiD50_blk5
  | 6, _ => exact icDetHiD50_blk6
  | 7, _ => exact icDetHiD50_blk7
  | n + 8, h => exact absurd h (by omega)

theorem icDetHiD50_sum_ge : (6212455638093807785561228006300862506878125561564657050972128430982196766522674957740710738350815575888907977760864130817260119343460529684736632562059202602080298368063786407594374251248537833944816070613464653455351285477311487353080 : ℝ) ≤ ∑ k ∈ Finset.range 8000, (icHiD50 (k + 1) : ℝ) := by
  have hb : ∑ k ∈ Finset.range 8000, (icHiD50 (k + 1) : ℝ) =
      ∑ i ∈ Finset.range 8, ∑ k ∈ Finset.range 1000, (icHiD50 (1000 * i + k + 1) : ℝ) := by
    rw [show (8000 : ℕ) = 1000 * 8 from rfl, GwQ5.sum_blocks]
  have hstep : ∀ i ∈ Finset.range 8,
      (icDetHiD50Part i : ℝ) ≤ ∑ k ∈ Finset.range 1000, (icHiD50 (1000 * i + k + 1) : ℝ) := by
    intro i hi
    have h := Nat.le_of_ble_eq_true (icDetHiD50_parts_ok i (Finset.mem_range.1 hi))
    rw [GwQ5.sumR_eq] at h
    have e : ∀ k : ℕ, 1000 * i + 1 + k = 1000 * i + k + 1 := fun k => by omega
    simp only [e] at h
    exact_mod_cast h
  rw [hb]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hstep)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD50Part]
  norm_num


end GwPaper.Ik
