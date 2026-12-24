-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs

/-!
# Tf package `TfInstDet` (instance: generator determinants and `tfK`)

Statements: the determinants of the (upper-triangular) generators are the products of their diagonals, nonzero;
`tfA1⁻¹ * tfA0 = tfK`.

Proof plans (~50 lines). `Matrix.det_fin_three` + `simp [tfA0, tfA1]` + `norm_num`. For `tf_det_ne`: `intro k; unfold tfA
tfTwo; split_ifs` and the two values. For `tf_K_eq`: show `tfA1 * tfK = tfA0` entrywise (`ext i j; fin_cases i <;>
fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, tfA1, tfK, tfA0] <;> norm_num`; the products are exact by
construction), then `Matrix.inv_mul_eq_iff_eq_mul_of_invertible` (with
`Matrix.invertibleOfIsUnitDet`) or `← Matrix.mul_inv_cancel_left_of_invertible`.
-/

open Matrix

namespace GwPaper.Ct

theorem tf_det_A0 : tfA0.det = (1996385033865021 / 37778931862957161709568 : ℝ) *
    (171499523586021 / 19807040628566084398385987584) * (8545253488162301 / 2658455991569831745807614120560689152) := by
  rw [Matrix.det_fin_three]
  norm_num [tfA0]

theorem tf_det_A1 : tfA1.det = (4235384290058877 / 1208925819614629174706176 : ℝ) *
    (8780658489313741 / 10141204801825835211973625643008) * (6951679679410925 / 21267647932558653966460912964485513216) := by
  rw [Matrix.det_fin_three]
  norm_num [tfA1]

theorem tf_det_ne : ∀ k, (tfA k).det ≠ 0 := by
  intro k
  unfold tfA tfTwo
  split_ifs with h
  · rw [tf_det_A0]
    norm_num
  · rw [tf_det_A1]
    norm_num

theorem tf_K_eq : tfA1⁻¹ * tfA0 = tfK := by
  have hA1 : tfA1 * tfK = tfA0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, tfA1, tfK, tfA0] <;> norm_num
  have hu : IsUnit tfA1.det := by
    rw [tf_det_A1]
    norm_num
  rw [← hA1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end GwPaper.Ct
