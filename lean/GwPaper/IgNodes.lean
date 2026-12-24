-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IgPart0
import GwPaper.IgPart1
import GwPaper.IgPart2
import GwPaper.IgPart3
import GwPaper.IgPart4

/-!
# Sub-part Ig, package IgNodes: the 20 kernel blocks give `igLtot ≤ Σ_{k<20000} igNode 20000 110 k`

## Proof plan (template `GwQ5.parts_ok`, `GwQ5.Ltot_eq`, `GwQ5.nodes_ge` in `GwQ5/Parts.lean`, `GwQ5/Main.lean`)
* `ig_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact igp0 | … | 19, _ => exact igp19 |
  n + 20, h => exact absurd h (by omega)`.
* `ig_Ltot_eq`: `simp only [Finset.sum_range_succ, Finset.sum_range_zero, igLp, igLtot]; norm_num`.
* `ig_nodes_ge`: `have hb := GwQ5.sum_blocks (fun k => (igNode 20000 110 k : ℝ)) 1000 20`;
  `rw [show 1000 * 20 = 20000 from rfl] at hb`; `rw [← ig_Ltot_eq, hb]`; `refine Finset.sum_le_sum fun i hi => ?_`;
  `have h := Nat.le_of_ble_eq_true (ig_parts_ok i (Finset.mem_range.1 hi))`; `rw [GwQ5.sumR_eq] at h`;
  `exact_mod_cast h`.
-/

open Finset

set_option exponentiation.threshold 2048

namespace GwPaper.Ik

theorem ig_parts_ok : ∀ i < 20,
    Nat.ble (igLp i) (GwQ5.sumR (igNode 20000 110) (1000 * i) 1000) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact igp0
  | 1, _ => exact igp1
  | 2, _ => exact igp2
  | 3, _ => exact igp3
  | 4, _ => exact igp4
  | 5, _ => exact igp5
  | 6, _ => exact igp6
  | 7, _ => exact igp7
  | 8, _ => exact igp8
  | 9, _ => exact igp9
  | 10, _ => exact igp10
  | 11, _ => exact igp11
  | 12, _ => exact igp12
  | 13, _ => exact igp13
  | 14, _ => exact igp14
  | 15, _ => exact igp15
  | 16, _ => exact igp16
  | 17, _ => exact igp17
  | 18, _ => exact igp18
  | 19, _ => exact igp19
  | n + 20, h => exact absurd h (by omega)

theorem ig_Ltot_eq : ∑ i ∈ range 20, (igLp i : ℝ) = igLtot := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, igLp, igLtot]
  norm_num

theorem ig_nodes_ge : (igLtot : ℝ) ≤ ∑ k ∈ range 20000, (igNode 20000 110 k : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (igNode 20000 110 k : ℝ)) 1000 20
  rw [show 1000 * 20 = 20000 from rfl] at hb
  rw [← ig_Ltot_eq, hb]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (ig_parts_ok i (Finset.mem_range.1 hi))
  rw [GwQ5.sumR_eq] at h
  exact_mod_cast h

end GwPaper.Ik
