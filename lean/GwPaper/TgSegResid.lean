-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: per-segment sub-bin residuals are i.i.d. uniform (R8 Lemma S3 b)

Sub-part Tg (group Ct), package `TgSegResid`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S3 (b): "Given (w, v), the R_s are independent and uniform on [-1/2, 1/2]"; R9 Lemma FDMT-0.

## Statement
For independent shifts `u_s ~ U[0,1)` (product law) and ANY fixed `X : Fin M → ℝ` (the template bin positions,
functions of the source and of the other shifts), the residuals `X_s - u_s - (nearest grid point)` are i.i.d.
uniform on `[-1/2, 1/2)`.

## Proof plan
Instance of `GwReach.pi_offsets` with `L s = grid 1`, `F s = Ico (-1/2) (-1/2+1)` (`isFundCell_Ico one_pos`),
`F' s = Ico 0 1` (`isFundCell_Ico one_pos 0`, `simpa`), `measurableSet_Ico`, `Real.volume_Ico` (`≠ 0`, `≠ ∞`).
The conditioning on `(w, v)` is by `GwReach.map_skew` (independent blocks of shifts) where it is used.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_seg_resid {M : ℕ} (X : Fin M → ℝ) :
    (Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1)).map
        (fun u s => GwReach.cellRep (GwReach.isFundCell_Ico (one_pos) (-(1 / 2 : ℝ))) (X s - u s)) =
      Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) := by
  have h0 : GwReach.IsFundCell (GwReach.grid 1) (Ico (0 : ℝ) 1) := by
    have := GwReach.isFundCell_Ico (one_pos) (0 : ℝ)
    simpa using this
  have hv1 : volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) ≠ 0 := by
    rw [Real.volume_Ico]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hv2 : volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) ≠ ∞ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  exact GwReach.pi_offsets volume (fun _ => GwReach.grid 1) (fun _ => Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1))
    (fun _ => Ico (0 : ℝ) 1) (fun _ => GwReach.isFundCell_Ico (one_pos) (-(1 / 2 : ℝ))) (fun _ => h0)
    (fun _ => measurableSet_Ico) (fun _ => measurableSet_Ico)
    (fun _ => hv1) (fun _ => hv2) X

end GwPaper.Ct
