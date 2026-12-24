-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs

/-!
# Tf package `TfLeafCount` (numeric leaf: the two Voronoi packing bounds)

Statements (plain rational inequalities; exact values): the packing bounds of the padded
regions are below `NB_k + 1`: stage 0 bound `2.506413418052558598...e21 < 2506413418052558782464 + 1`
(`lean_inputs` NB_0 is above the exact rational bound), stage 1 bound `3717134200912141494582133.6... < NB_1 + 1`
(`NB_1 = floor`; `lean_inputs` NB_1 = 3717134200912141489274880 is 1.4e-15 below it, float rounding of the region).

Proof plan (~40 lines each): `toSupp` of the rows of the upper-triangular generators: unfold `toSupp`, `tfA`, `tfTwo`,
`tfA0`/`tfA1` (`Matrix.of_apply`, `Matrix.cons_val_*`), `abs_of_pos/neg`, `max_eq_left/right` by `norm_num`
(row 0: `|a00| + |a02|/2`; rows 1, 2: the diagonal entry); `Matrix.det_fin_three` (or `TfInstDet` if frozen first);
then `norm_num [tfLo, tfHi, tfTau, tfPadO, tfPadO0, tfPadO1, tfNB, tfTwo]`. Exact big rationals: `norm_num` handles them
(denominators up to 2^150).
-/

open Matrix

namespace GwPaper.Ct

theorem tf_count_leaf0 :
    ∏ d, (tfHi d - tfLo d + 2 * tfPadO 0 d + 2 * toSupp (fun e => tfA 0 d e)) <
      ((tfNB 0 : ℝ) + 1) * (4 * |(tfA 0).det|) := by
  rw [Fin.prod_univ_three, abs_of_pos]
  · simp only [tfA, tfTwo_zero, tfA0, tfPadO, tfPadO0, tfHi, tfLo, tfNB, tfTau, toSupp,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, tfTwo_zero]
    norm_num [max_def, abs_div]
  · simp [tfA, tfTwo, tfA0, Matrix.det_fin_three]

theorem tf_count_leaf1 :
    ∏ d, (tfHi d - tfLo d + 2 * tfPadO 1 d + 2 * toSupp (fun e => tfA 1 d e)) <
      ((tfNB 1 : ℝ) + 1) * (4 * |(tfA 1).det|) := by
  rw [Fin.prod_univ_three, abs_of_pos]
  · simp only [tfA, tfTwo_one, tfA1, tfPadO, tfPadO1, tfHi, tfLo, tfNB, tfTau, toSupp,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num [max_def, abs_div]
  · simp [tfA, tfTwo, tfA1, Matrix.det_fin_three]

end GwPaper.Ct
