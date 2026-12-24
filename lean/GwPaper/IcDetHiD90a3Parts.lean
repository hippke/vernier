-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcDefs

/-!
# Ic: kernel blocks of the detection sum `hi_D90a3` (4 blocks of 1000 nodes, `K = 4000`, `J = 150`)

Package `IcDetHiD90a3Parts`. Node function `icHiD90a3` (`IcDefs.lean`); right nodes `k = 1 … K`, lower bounds of `cdfLo` (`icDetHiNode`).
`icDetHiD90a3Part i` is the exact sum of block `i`.

## Proof plan
* Block theorems: `decide +kernel` (measured: 1000 detection nodes with `J = 150` take about 10 s CPU and
  0.5 GB above the import footprint).
* `icDetHiD90a3_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icDetHiD90a3_blk0 | … | n + 4, h => absurd h (by omega)`
  (pattern `GwQ5.parts_ok`, GwQ5/Parts.lean).
* `icDetHiD90a3_sum_ge`: pattern `GwQ5.nodes_ge` (GwQ5/Main.lean): `GwQ5.sum_blocks (fun k => (icHiD90a3 (k+1) : ℝ)) 1000 4`,
  `Finset.sum_le_sum`, `Nat.le_of_ble_eq_true`, `GwQ5.sumR_eq` (`1000 * i + 1 + k = 1000 * i + k + 1` by `ring`),
  `exact_mod_cast`; the total: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD90a3Part]; norm_num`.
-/

namespace GwPaper.Ik

/-- Exact sums of the 4 blocks of `hi_D90a3` (lower bounds for the kernel checks). -/
def icDetHiD90a3Part : ℕ → ℕ
  | 0 => 612180538484115857717649670730427077112456699729398134031395599945762656248552840583468822849200552312140017401444155973876919018831941794035788798461478260664123599218882386857222004271717320675998859281422616472326837088266628909383
  | 1 => 10713024056312519492556058190025640098594845240041380813371713839681111544833923506282837905948898497273087456271021414866751178023250356552775666385489862346039383590032990602439218564967364008808522738216640918318744046734244000817
  | 2 => 17855041936469558173505533728590269772946928936704302217880199952121382176583464969762845189839360544329337907041358003569765626823513766706284682680522786272730169604101126222476719004243489639630826402368196337970848212985
  | 3 => 12632417335615210495171342320896538247543169112501424464306529726538928431930981651879287144532352354426485063876746925269342704693361607558101647813615787867885104987886332645481520586469549236692
  | _ => 0

theorem icDetHiD90a3_blk0 : Nat.ble (icDetHiD90a3Part 0) (GwQ5.sumR icHiD90a3 (1000 * 0 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a3_blk1 : Nat.ble (icDetHiD90a3Part 1) (GwQ5.sumR icHiD90a3 (1000 * 1 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a3_blk2 : Nat.ble (icDetHiD90a3Part 2) (GwQ5.sumR icHiD90a3 (1000 * 2 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a3_blk3 : Nat.ble (icDetHiD90a3Part 3) (GwQ5.sumR icHiD90a3 (1000 * 3 + 1) 1000) = true := by
  decide +kernel

theorem icDetHiD90a3_parts_ok : ∀ i < 4, Nat.ble (icDetHiD90a3Part i) (GwQ5.sumR icHiD90a3 (1000 * i + 1) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icDetHiD90a3_blk0
  | 1, _ => exact icDetHiD90a3_blk1
  | 2, _ => exact icDetHiD90a3_blk2
  | 3, _ => exact icDetHiD90a3_blk3
  | n + 4, h => omega

theorem icDetHiD90a3_sum_ge : (622893562558283419146675287093958250952274232078001654276642958324220505993051315378836550189218825725791393833975496947664315344957310131838563295429999730960028473775007154621863996872777191556935976647156416438495298059441270359877 : ℝ) ≤ ∑ k ∈ Finset.range 4000, (icHiD90a3 (k + 1) : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (icHiD90a3 (k + 1) : ℝ)) 1000 4
  rw [show 1000 * 4 = 4000 from rfl] at hb
  rw [hb]
  have hle : ∑ i ∈ Finset.range 4, (icDetHiD90a3Part i : ℝ) ≤
      ∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range 1000, (icHiD90a3 (1000 * i + k + 1) : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := Nat.le_of_ble_eq_true (icDetHiD90a3_parts_ok i (Finset.mem_range.1 hi))
    rw [GwQ5.sumR_eq] at h
    have h2 : (∑ k ∈ Finset.range 1000, (icHiD90a3 (1000 * i + 1 + k) : ℝ)) =
        ∑ k ∈ Finset.range 1000, (icHiD90a3 (1000 * i + k + 1) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show 1000 * i + k + 1 = 1000 * i + 1 + k by ring]
    rw [← h2]
    exact_mod_cast h
  refine le_trans (le_of_eq ?_) hle
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, icDetHiD90a3Part]
  norm_num

end GwPaper.Ik
