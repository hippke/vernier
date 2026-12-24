-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcCapNode
import GwPaper.IcCapParts0
import GwPaper.IcCapParts1
import GwPaper.IcCapParts2
import GwPaper.IcExpCap

/-!
# Ic: the capped sum at `D = 145.8` (`ic_capped_nodes` with `K = 8000`, `t = 122.75`, `J = 200`)

Package `IcCapSum`.
* `icCap_parts_ok`: the 16 kernel blocks (`IcCapParts0..2`).
* `icCap_sum_le`: `Σ_{k<8000} icCapVal (k+1) ≤ icCapTot`.
* `icCap_node`: `min 1 (capUpper nCells (1/100) (lamOf (729/5) ((k+1)/8000)) (491/4) 200) ≤ icCapVal (k+1) / 2^128`.
* `ic_capped_nodes_8000`: the frozen leaf of `IcMain.ic_capped_nodes` for `K = 8000`
  (float value of the sum / K: `0.8999416659`, margin `5.83e-5`,
  independent 50-digit evaluation).

## Proof plan
* `icCap_parts_ok`: `intro i hi; match i, hi with | 0, _ => exact icCap_blk0 | … | 15, _ => exact icCap_blk15 |
  n + 16, h => absurd h (by omega)` (pattern `GwQ5.parts_ok`).
* `icCap_sum_le`: `GwQ5.sum_blocks (fun k => (icCapVal (k+1) : ℝ)) 500 16` (`500 * 16 = 8000`), `Finset.sum_le_sum`,
  for each block `Nat.le_of_ble_eq_true (icCap_parts_ok i hi)`, `GwQ5.sumR_eq` with `500 * i + 1 + k = 500 * i + k + 1`,
  `exact_mod_cast`; total: `icCapTot = Σ_{i<16} icCapPart i` by `simp only [Finset.sum_range_succ, …, icCapPart, icCapTot]; norm_num`
  (pattern `GwQ5.nodes_ge`/`Ltot_eq`, GwQ5/Main.lean, with `≤` reversed).
* `icCap_node`: `ic_capNode_sound (729/5) icLc icEc 491 8 200 110 29565000 531441 8000 (k+1)` with
  `hC : Rdepth (729/5) · 5/32 = 29565000/531441` (`unfold GwQ1.Rdepth; norm_num`), `ic_exp_capLo'`, `ic_exp_capHi'`;
  `2 · (491/8) = 491/4`, `((k+1 : ℕ) : ℝ)/((8000 : ℕ) : ℝ) = ((k : ℝ) + 1)/8000` (`push_cast`), `GwQ9.sQ_eq`;
  `icCapVal (k+1) = icCapNode … 8000 (k+1)` by `rfl` (`unfold icCapVal icKc`).
* `ic_capped_sum_le`: `Finset.sum_le_sum` of `icCap_node`, `← Finset.sum_div`, `icCap_sum_le`, then
  `icCapTot / 2^128 ≤ 449971/500000 · 8000` by `unfold icCapTot; norm_num` (`icCapTot/(8000·2^128) = 0.8999416659`).
* `ic_capped_nodes_8000`: done (from `ic_capped_sum_le`; `subst` only inside the `≤` goal).
-/

open Real Finset

-- The statements contain `Finset.range` with literal bounds (8000, 5000, …) under `<` on `ℝ`; the elaborator and the
-- linters then unfold the sum and hit the default recursion limit (checked 2026-12-23). The option does not change
-- any statement.
set_option maxRecDepth 100000

namespace GwPaper.Ik

theorem icCap_parts_ok : ∀ i < 16, Nat.ble (GwQ5.sumR icCapVal (500 * i + 1) 500) (icCapPart i) = true := by
  intro i hi
  match i, hi with
  | 0, _ => exact icCap_blk0
  | 1, _ => exact icCap_blk1
  | 2, _ => exact icCap_blk2
  | 3, _ => exact icCap_blk3
  | 4, _ => exact icCap_blk4
  | 5, _ => exact icCap_blk5
  | 6, _ => exact icCap_blk6
  | 7, _ => exact icCap_blk7
  | 8, _ => exact icCap_blk8
  | 9, _ => exact icCap_blk9
  | 10, _ => exact icCap_blk10
  | 11, _ => exact icCap_blk11
  | 12, _ => exact icCap_blk12
  | 13, _ => exact icCap_blk13
  | 14, _ => exact icCap_blk14
  | 15, _ => exact icCap_blk15
  | n + 16, h => exfalso; exact Nat.lt_irrefl 16 (Nat.lt_of_le_of_lt (Nat.le_add_left 16 n) h)

theorem icCap_sum_le : ∑ k ∈ range 8000, (icCapVal (k + 1) : ℝ) ≤ (icCapTot : ℝ) := by
  have hb := GwQ5.sum_blocks (fun k => (icCapVal (k + 1) : ℝ)) 500 16
  rw [show 500 * 16 = 8000 from rfl] at hb
  rw [hb]
  have htot : (icCapTot : ℝ) = ∑ i ∈ range 16, (icCapPart i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, icCapPart, icCapTot]
    norm_num
  rw [htot]
  refine sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (icCap_parts_ok i (mem_range.1 hi))
  rw [GwQ5.sumR_eq] at h
  have h2 : ∑ k ∈ range 500, ((icCapVal (500 * i + k + 1) : ℕ) : ℝ) =
      ((∑ j ∈ range 500, icCapVal (500 * i + 1 + j) : ℕ) : ℝ) := by
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [show 500 * i + j + 1 = 500 * i + 1 + j by ring]
  show ∑ k ∈ range 500, ((icCapVal (500 * i + k + 1) : ℕ) : ℝ) ≤ _
  rw [h2]
  exact_mod_cast h

theorem icCap_node (k : ℕ) :
    min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf (729 / 5) (((k : ℝ) + 1) / ((8000 : ℕ) : ℝ))) (491 / 4) 200) ≤
      (icCapVal (k + 1) : ℝ) / 2 ^ 128 := by
  have hC : GwQ1.Rdepth (729 / 5) * 5 / 32 = ((29565000 : ℕ) : ℝ) / ((531441 : ℕ) : ℝ) := by
    unfold GwQ1.Rdepth; norm_num
  have h := ic_capNode_sound (729 / 5) icLc icEc 491 8 200 110 29565000 531441 8000 (k + 1)
    (by norm_num) (by norm_num) (by norm_num) hC ic_exp_capLo' ic_exp_capHi'
  have e1 : 2 * (((491 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = 491 / 4 := by norm_num
  have e2 : (((k + 1 : ℕ)) : ℝ) / ((8000 : ℕ) : ℝ) = ((k : ℝ) + 1) / ((8000 : ℕ) : ℝ) := by
    push_cast; ring
  have hs : (GwQ9.sQ : ℝ) = 2 ^ 128 := by
    unfold GwQ9.sQ; rw [Nat.pow_eq]; push_cast; ring
  rw [e1, e2, hs] at h
  have e3 : icCapVal (k + 1) = icCapNode icLc icEc 491 8 200 110 29565000 531441 8000 (k + 1) := rfl
  rw [e3]
  exact h

/-- The capped sum with the literal `K = 8000`, as a non-strict bound (`≤` with a literal `Finset.range` elaborates
without problems; see the note on strict inequalities below). -/
theorem ic_capped_sum_le :
    ∑ k ∈ range 8000, min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf (729 / 5) (((k : ℝ) + 1) / ((8000 : ℕ) : ℝ)))
      (491 / 4) 200) ≤ 449971 / 500000 * ((8000 : ℕ) : ℝ) := by
  have hsum := sum_le_sum (fun k (_ : k ∈ range 8000) => icCap_node k)
  rw [← sum_div] at hsum
  refine hsum.trans ?_
  have htot := icCap_sum_le
  have h2 : (icCapTot : ℝ) / 2 ^ 128 ≤ 449971 / 500000 * ((8000 : ℕ) : ℝ) := by
    unfold icCapTot; norm_num
  calc (∑ k ∈ range 8000, (icCapVal (k + 1) : ℝ)) / 2 ^ 128 ≤ (icCapTot : ℝ) / 2 ^ 128 := by
        gcongr
    _ ≤ 449971 / 500000 * ((8000 : ℕ) : ℝ) := h2

/-- The frozen leaf of `IcMain.ic_capped_nodes` (`K = 8000`), stated for a symbolic `K` with `K = 8000`:
a term whose type is a strict inequality `Σ_{k ∈ range 8000} … < c` on `ℝ` with a literal range makes the elaborator
unfold the sum (`maximum recursion depth` / `whnf` timeouts, reproduced in plain Mathlib, the design notes of part Ic §8);
with a symbolic `K` it does not. (Proved here from `ic_capped_sum_le`: check of the workaround.) -/
theorem ic_capped_nodes_8000 (K : ℕ) (hK : K = 8000) :
    ∑ k ∈ range K, min 1 (capUpper nCells (1 / 100) (GwQ1.lamOf (729 / 5) (((k : ℝ) + 1) / (K : ℝ)))
      (491 / 4) 200) < 9 / 10 * (K : ℝ) := by
  refine lt_of_le_of_lt (b := 449971 / 500000 * (K : ℝ)) ?_ ?_
  · subst hK
    exact ic_capped_sum_le
  · subst hK
    norm_num

end GwPaper.Ik
