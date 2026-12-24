-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `lo_D90a3` (4 blocks of 1000 nodes, `K = 4000`, `J = 150`)

Package `IcDetLoD90a3Parts`. Node function `icLoD90a3` (`IcDefs.lean`); left nodes `k = 0 … K-1`, lower bounds (`icBndNode`).
`icDetLoD90a3Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetLoD90a3_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetLoD90a3_blk0 | … | n + 4, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetLoD90a3_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icLoD90a3 k : ℝ)) 1000 4`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + k`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetLoD90a3Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 4 blocks of `lo_D90a3` (lower bounds for the kernel checks). -/
def icDetLoD90a3Part : ℕ → ℕ
  | 0 => 396833428147644713420607288927251369171528526797041409011904186953926952141711124117585469491400601808407336433756592292951254163787407757101324261104323930991797920715066716549175390642851748796139135272
  | 1 => 648484730835218394568269504839299538321796989011283283392494771450916254902736994367189440135339502498625486628455910992947983460057415400171289504571330999446703128350424298925329053960698954255775325562
  | 2 => 652935003888895311844980476985164340508643942901908731900329968766789719379136087731423645666828217576985554018458078585477633924328092019586309010881509497469393720153045720830585669671628519818610529421
  | 3 => 652935003896352924904475684901859475819205544669402193670523595081882662438584287460354911941795796372684993106241694534135127730365066752717387803653410745474869917486276990620149601366837850070250966105
  | _ => 0

theorem icDetLoD90a3_blk0 : Nat.ble (icDetLoD90a3Part 0) (GwQ5.sumR icLoD90a3 (1000 * 0) 1000) = true := by
  decide +kernel

theorem icDetLoD90a3_blk1 : Nat.ble (icDetLoD90a3Part 1) (GwQ5.sumR icLoD90a3 (1000 * 1) 1000) = true := by
  decide +kernel

theorem icDetLoD90a3_blk2 : Nat.ble (icDetLoD90a3Part 2) (GwQ5.sumR icLoD90a3 (1000 * 2) 1000) = true := by
  decide +kernel

theorem icDetLoD90a3_blk3 : Nat.ble (icDetLoD90a3Part 3) (GwQ5.sumR icLoD90a3 (1000 * 3) 1000) = true := by
  decide +kernel

theorem icDetLoD90a3_parts_ok : ∀ i < 4, Nat.ble (icDetLoD90a3Part i) (GwQ5.sumR icLoD90a3 (1000 * i) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetLoD90a3_blk0
  | 1, _ => exact icDetLoD90a3_blk1
  | 2, _ => exact icDetLoD90a3_blk2
  | 3, _ => exact icDetLoD90a3_blk3
  | n + 4, h => (exfalso; omega)

theorem icDetLoD90a3_sum_ge : (2351188166768111344738332955653574723821175003379635617975252522253515588862168493676553467235364118256703370186912276405511999278537981929576310580210575173382764686704813726925239715642017072940775956360 : ℝ) ≤ ∑ k ∈ Finset.range 4000, (icLoD90a3 k : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (icLoD90a3 k : ℝ)) 1000 4
  rw [show 1000 * 4 = 4000 from rfl] at hb
  rw [hb]
  have hsum : (2351188166768111344738332955653574723821175003379635617975252522253515588862168493676553467235364118256703370186912276405511999278537981929576310580210575173382764686704813726925239715642017072940775956360 : ℝ) = ∑ i ∈ Finset.range 4, (icDetLoD90a3Part i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetLoD90a3Part]
    norm_num
  rw [hsum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (icDetLoD90a3_parts_ok i (Finset.mem_range.1 hi))
  rw [GwQ5.sumR_eq] at h
  exact_mod_cast h

end GwPaper.Ik
