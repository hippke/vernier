-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbLex

/-!
# Tb package `TbCellClosed`: the nearest-point cell lies in the closed truncated octahedron

Statements:
* `tb_cell_halfspace`: `y ∈ tbCell`, `k ≠ 0` → `2 ⟨bccHom k, y⟩ ≤ sqn (bccHom k)`;
* `tb_cell_sub_truncOct`: `tbCell ⊆ truncOct`.

Proof plan.
1. `tb_cell_halfspace`: `tb_sqn_le_of_key _ _ (hy k hk)` gives `sqn y ≤ sqn (y - b)`; expand both sides with
   `tb_sqn_eq` (`Pi.sub_apply`) and `Fin.sum_univ_three`; `nlinarith`/`linarith` after `ring_nf` (the difference is
   `sqn b - 2⟨b,y⟩`).
2. `tb_cell_sub_truncOct`: apply 1 to the 14 neighbours (`k` ↦ `bccHom k`):
   `(1,0,0) ↦ (2,0,0)`, `(0,1,0) ↦ (0,2,0)`, `(-1,-1,2) ↦ (0,0,2)` and their negatives (give `|y i| ≤ 1`);
   `(0,0,1) ↦ (1,1,1)`, `(1,1,-1) ↦ (1,1,-1)`, `(0,-1,1) ↦ (1,-1,1)`, `(1,0,-1) ↦ (1,-1,-1)` and their negatives
   (give the four `|y0 ± y1 ± y2| ≤ 3/2`). Each `k` as `![a, b, c]`, `k ≠ 0` by `decide`/`simp` (evaluate at an index),
   the inequality simplified with `simp [tb_bccHom_apply0, tb_bccHom_apply1, tb_bccHom_apply2, Fin.sum_univ_three]`
   and `norm_num`; conclude with `abs_le.2 ⟨by linarith, by linarith⟩` and `Fin.forall_fin_succ` / `fin_cases i` for
   `∀ i, |y i| ≤ 1`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cell_halfspace (y : Fin 3 → ℝ) (hy : y ∈ tbCell) (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    2 * ∑ i, bccHom k i * y i ≤ sqn (bccHom k) := by
  have h : sqn y ≤ sqn (y - bccHom k) := tb_sqn_le_of_key _ _ (hy k hk)
  rw [tb_sqn_eq, tb_sqn_eq] at h
  rw [tb_sqn_eq, Fin.sum_univ_three]
  simp only [Pi.sub_apply] at h
  nlinarith [h]

theorem tb_cell_sub_truncOct : tbCell ⊆ truncOct := by
  intro y hy
  have a1 := tb_cell_halfspace y hy ![1, 0, 0] (by decide)
  have a2 := tb_cell_halfspace y hy ![-1, 0, 0] (by decide)
  have a3 := tb_cell_halfspace y hy ![0, 1, 0] (by decide)
  have a4 := tb_cell_halfspace y hy ![0, -1, 0] (by decide)
  have a5 := tb_cell_halfspace y hy ![-1, -1, 2] (by decide)
  have a6 := tb_cell_halfspace y hy ![1, 1, -2] (by decide)
  have b1 := tb_cell_halfspace y hy ![0, 0, 1] (by decide)
  have b2 := tb_cell_halfspace y hy ![0, 0, -1] (by decide)
  have b3 := tb_cell_halfspace y hy ![1, 1, -1] (by decide)
  have b4 := tb_cell_halfspace y hy ![-1, -1, 1] (by decide)
  have b5 := tb_cell_halfspace y hy ![0, -1, 1] (by decide)
  have b6 := tb_cell_halfspace y hy ![0, 1, -1] (by decide)
  have b7 := tb_cell_halfspace y hy ![1, 0, -1] (by decide)
  have b8 := tb_cell_halfspace y hy ![-1, 0, 1] (by decide)
  norm_num [Fin.sum_univ_three, tb_sqn_eq] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8
  have c0 : |y 0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have c1 : |y 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have c2 : |y 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact c0
    · exact c1
    · exact c2
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

end GwPaper.Ct
