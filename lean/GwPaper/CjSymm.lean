-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjDefs

/-!
# CjSymm: symmetries of `|G|` and `cdV` (package)

`|G(a,-b,c)| = |G(a,b,c)|` and `|G(-a,b,-c)| = |G(a,b,c)|` (the U6 overlap-integral notes, §1: `s ↦ -s` and complex conjugation);
`cdV` has the same symmetries. Used to reduce every statement to the quarter `b ≥ 0, c ≥ 0`.

Plan.
* `cj_G_neg_ac`: substitution `s ↦ -s` in the interval integral (`intervalIntegral.integral_comp_neg`):
  `cdPhi ![-a,b,-c] (-s) = cdPhi ![a,b,c] s`... precisely `cdPhi ![-a, b, -c] s = cdPhi ![a, b, c] (-s)` (`ring`),
  so `cdG ![-a,b,-c] = cdG ![a,b,c]` (equality, not only of norms).
* `cj_G_neg_b`: `cdG ![a,-b,c] = conj (cdG ![-a,b,-c])` (`cdPhi ![a,-b,c] s = - cdPhi ![-a,b,-c] s`,
  `Complex.exp_conj`, `integral_conj` (`intervalIntegral` version via `integral_of_le` and `integral_conj`)),
  then `Complex.abs_conj`/`norm_conj` and `cj_G_neg_ac`.
* `cj_V_neg_*`: unfold `cdV`, `simp [Matrix.cons_val_zero, ...]`, `ring`.
* `cj_norm_G_quarter`: for any `y` there is `y'` with `0 ≤ y' 1`, `0 ≤ y' 2`, `‖cdG y'‖ = ‖cdG y‖`, `cdV y' = cdV y`:
  case split on the signs of `y 1`, `y 2`; write `y = ![y 0, y 1, y 2]` (`funext` + `Fin.cases`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_G_neg_ac (a b c : ℝ) : cdG ![-a, b, -c] = cdG ![a, b, c] := by
  unfold cdG
  have hphi : ∀ s : ℝ, cdPhi ![-a, b, -c] s = cdPhi ![a, b, c] (-s) := by
    intro s
    simp only [cdPhi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  simp_rw [hphi]
  rw [intervalIntegral.integral_comp_neg (fun s => Complex.exp (Complex.I * (cdPhi ![a, b, c] s : ℂ)))]
  norm_num

theorem cj_G_neg_b (a b c : ℝ) : ‖cdG ![a, -b, c]‖ = ‖cdG ![a, b, c]‖ := by
  have hpt : ∀ s : ℝ, Complex.exp (Complex.I * (cdPhi ![a, -b, c] s : ℂ)) =
      (starRingEnd ℂ) (Complex.exp (Complex.I * (cdPhi ![a, b, c] (-s) : ℂ))) := by
    intro s
    rw [← Complex.exp_conj]
    congr 1
    simp only [cdPhi, map_mul, Complex.conj_I, Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  have hconj : cdG ![a, -b, c] = (starRingEnd ℂ) (cdG ![a, b, c]) := by
    unfold cdG
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_neg (fun s => (starRingEnd ℂ) (Complex.exp (Complex.I * (cdPhi ![a, b, c] s : ℂ))))]
    rw [neg_neg, intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num), integral_conj]
    rw [← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    simp [h2]
  rw [hconj, Complex.norm_conj]

theorem cj_V_neg_ac (a b c : ℝ) : cdV ![-a, b, -c] = cdV ![a, b, c] := by
  simp only [cdV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem cj_V_neg_b (a b c : ℝ) : cdV ![a, -b, c] = cdV ![a, b, c] := by
  simp only [cdV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem cj_norm_G_quarter (y : Θ) :
    ∃ y' : Θ, 0 ≤ y' 1 ∧ 0 ≤ y' 2 ∧ ‖cdG y'‖ = ‖cdG y‖ ∧ cdV y' = cdV y := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, y = ![a, b, c] :=
    ⟨y 0, y 1, y 2, by funext i; fin_cases i <;> rfl⟩
  rcases le_or_gt 0 b with hb | hb <;> rcases le_or_gt 0 c with hc | hc
  · exact ⟨![a, b, c], by simpa using hb, by simpa using hc, rfl, rfl⟩
  · refine ⟨![-a, b, -c], by simpa using hb, by simpa using (neg_nonneg.mpr hc.le), ?_, cj_V_neg_ac a b c⟩
    rw [cj_G_neg_ac]
  · refine ⟨![a, -b, c], by simpa using (neg_nonneg.mpr hb.le), by simpa using hc, cj_G_neg_b a b c,
      cj_V_neg_b a b c⟩
  · refine ⟨![-a, -b, -c], by simpa using (neg_nonneg.mpr hb.le), by simpa using (neg_nonneg.mpr hc.le), ?_, ?_⟩
    · rw [cj_G_neg_ac a (-b) c, cj_G_neg_b a b c]
    · rw [cj_V_neg_ac a (-b) c, cj_V_neg_b a b c]

end GwPaper.Cr
