-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `lo_D90a1` (4 blocks of 1000 nodes, `K = 4000`, `J = 150`)

Package `IcDetLoD90a1Parts`. Node function `icLoD90a1` (`IcDefs.lean`); left nodes `k = 0 … K-1`, lower bounds (`icBndNode`).
`icDetLoD90a1Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetLoD90a1_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetLoD90a1_blk0 | … | n + 4, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetLoD90a1_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icLoD90a1 k : ℝ)) 1000 4`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + k`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetLoD90a1Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 4 blocks of `lo_D90a1` (lower bounds for the kernel checks). -/
def icDetLoD90a1Part : ℕ → ℕ
  | 0 => 3496732785919937106999950028928645101346013164763645489332691207281328695881775646614595377370238131782208062197074041519961030762188539961250346350910056960774444017804980116986752414765153310931230860
  | 1 => 5697269061448248492873507772445374713224142892181648636726212104310848051967786065414129514860963424502693058587570448623401317887330537332488596074458276376946908036562735846777099123562521066179098916
  | 2 => 5742689127050879825420762120157354707618235878442745590641907697540695380212235615943720348591309758261125311202906116260039475347897877284125866650928260065288234806560526500725152926873716659138892905
  | 3 => 5742689127334842168467256219518432118002570965073179105026937115508284290619356954189283781772962482391493862261192129420606227955903114610491696111335545168555975914326542874772935718172529116174709802
  | _ => 0

theorem icDetLoD90a1_blk0 : Nat.ble (icDetLoD90a1Part 0) (GwQ5.sumR icLoD90a1 (1000 * 0) 1000) = true := by
  decide +kernel

theorem icDetLoD90a1_blk1 : Nat.ble (icDetLoD90a1Part 1) (GwQ5.sumR icLoD90a1 (1000 * 1) 1000) = true := by
  decide +kernel

theorem icDetLoD90a1_blk2 : Nat.ble (icDetLoD90a1Part 2) (GwQ5.sumR icLoD90a1 (1000 * 2) 1000) = true := by
  decide +kernel

theorem icDetLoD90a1_blk3 : Nat.ble (icDetLoD90a1Part 3) (GwQ5.sumR icLoD90a1 (1000 * 3) 1000) = true := by
  decide +kernel

theorem icDetLoD90a1_parts_ok : ∀ i < 4, Nat.ble (icDetLoD90a1Part i) (GwQ5.sumR icLoD90a1 (1000 * i) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetLoD90a1_blk0
  | 1, _ => exact icDetLoD90a1_blk1
  | 2, _ => exact icDetLoD90a1_blk2
  | 3, _ => exact icDetLoD90a1_blk3
  | n + 4, h => exact absurd h (by omega)

theorem icDetLoD90a1_sum_ge : (20679380101753907593761476141049806640190962900461218821727748124641156418681154282161729022595473796937520294248742735824008051953320069188356505187632138571565562775254785339261940183373920152423932483 : ℝ) ≤ ∑ k ∈ Finset.range 4000, (icLoD90a1 k : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (icLoD90a1 k : ℝ)) 1000 4
  rw [show 1000 * 4 = 4000 from rfl] at hb
  rw [hb]
  have hsum : (20679380101753907593761476141049806640190962900461218821727748124641156418681154282161729022595473796937520294248742735824008051953320069188356505187632138571565562775254785339261940183373920152423932483 : ℝ) = ∑ i ∈ Finset.range 4, (icDetLoD90a1Part i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetLoD90a1Part]
    norm_num
  rw [hsum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (icDetLoD90a1_parts_ok i (Finset.mem_range.1 hi))
  rw [GwQ5.sumR_eq] at h
  exact_mod_cast h

end GwPaper.Ik
