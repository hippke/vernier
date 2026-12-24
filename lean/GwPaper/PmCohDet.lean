-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmCohEntries

/-!
# PmCohDet: Eq. (detcoh), `√det G_coh(L) = π³ L⁶ / (360 √105)`

Source: paper Sect. 2.2, Eq. (detcoh). `det G_coh(L) = π⁶ L¹² / 13608000` and `13608000 = 360² · 105`.

Proof plan:
* `det_Gcoh_two`: `rw [Gcoh_two L hL, Matrix.det_fin_three]`; `simp` the literal entries; `ring`.
* `sqrt_det_Gcoh_two`: `rw [det_Gcoh_two L hL]`; show `π^6 L^12/13608000 = (π^3 L^6/(360 √105))^2` (`div_pow`, `mul_pow`,
  `Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)`, `ring_nf`/`field_simp`, `norm_num`), then `Real.sqrt_sq` (nonnegativity:
  `positivity`).
* `det_Gcoh_two_pos`: from `det_Gcoh_two` by `positivity`.

Helper lemmas: `private` or prefix `pmCohDet_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem det_Gcoh_two (L : ℝ) (hL : 0 < L) : (Gcoh 2 L).det = π ^ 6 * L ^ 12 / 13608000 := by
  rw [Gcoh_two L hL, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  ring

theorem sqrt_det_Gcoh_two (L : ℝ) (hL : 0 < L) : √((Gcoh 2 L).det) = π ^ 3 * L ^ 6 / (360 * √105) := by
  have h : π ^ 6 * L ^ 12 / 13608000 = (π ^ 3 * L ^ 6 / (360 * √105)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)]
    ring
  rw [det_Gcoh_two L hL, h]
  exact Real.sqrt_sq (by positivity)

theorem det_Gcoh_two_pos (L : ℝ) (hL : 0 < L) : 0 < (Gcoh 2 L).det := by
  rw [det_Gcoh_two L hL]
  positivity

end GwPaper.Pm
