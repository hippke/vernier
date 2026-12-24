-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmBlockMoment
import GwPaper.TmCellMoment
import GwPaper.TmMarkov

/-!
# Tm: signal tail of a cell of the U(1) surrogate

  sigTail (cellNull J) (cellLRnn lams) l ≤ exp(∑_b blm s (lams b)) / l^s   (s ≥ 0, l > 0, lams ≥ 0),
together with the facts the step theorem needs about `cellLRnn` (measurable, integrable, mean 1).

Proof plan.
* `(cellLRnn lams g : ℝ) = cellLR lams g` (`Real.coe_toNNReal`, `cellLR_pos`); measurability from
  `measurable_cellLR.real_toNNReal`.
* `cellLRnn_of_nb_zero`: `subst hJ`; the product over `Fin 0` is 1 (`Finset.univ_eq_empty`, `prod_empty`).
* `sigTail_le_moment` with `integrable_cellLR_rpow`, then `integral_cellLR_rpow`,
  `Finset.prod_le_prod` with `integral_blockLR_moment_le` (factors nonnegative: `integral_nonneg`), and
  `Real.exp_sum`.
-/

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

theorem coe_cellLRnn {J : ℕ} (lams : Fin J → ℝ) (g : Fin J → ℝ × ℝ) :
    (cellLRnn lams g : ℝ) = cellLR lams g := by
  unfold cellLRnn
  exact Real.coe_toNNReal _ (cellLR_pos lams g).le

theorem measurable_cellLRnn {J : ℕ} (lams : Fin J → ℝ) : Measurable (cellLRnn lams) := by
  unfold cellLRnn
  exact (measurable_cellLR lams).real_toNNReal

theorem integrable_cellLRnn {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) :
    Integrable (fun g => (cellLRnn lams g : ℝ)) (cellNull J) := by
  simp_rw [coe_cellLRnn]
  exact integrable_cellLR lams hl

theorem integral_cellLRnn {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) :
    ∫ g, (cellLRnn lams g : ℝ) ∂(cellNull J) = 1 := by
  simp_rw [coe_cellLRnn]
  exact integral_cellLR lams hl

theorem sigTail_cell_le {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) (s l : ℝ) (hs : 0 ≤ s) (hl0 : 0 < l) :
    sigTail (cellNull J) (cellLRnn lams) l ≤ Real.exp (∑ b, blm s (lams b)) / l ^ s := by
  have hint : Integrable (fun g => (cellLRnn lams g : ℝ) ^ (1 + s)) (cellNull J) := by
    simp_rw [coe_cellLRnn]
    exact integrable_cellLR_rpow lams hl (1 + s) (by linarith)
  have hmom := sigTail_le_moment (cellNull J) (cellLRnn lams) (measurable_cellLRnn lams) s l hs hl0 hint
  have hprod : ∫ g, (cellLRnn lams g : ℝ) ^ (1 + s) ∂(cellNull J) ≤ Real.exp (∑ b, blm s (lams b)) := by
    simp_rw [coe_cellLRnn]
    rw [integral_cellLR_rpow lams hl (1 + s) (by linarith), Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro b _
      exact integral_nonneg (fun x => Real.rpow_nonneg (blockLR_pos _ _).le _)
    · intro b _
      exact integral_blockLR_moment_le (lams b) s (hl b) hs
  calc sigTail (cellNull J) (cellLRnn lams) l
      ≤ (∫ g, (cellLRnn lams g : ℝ) ^ (1 + s) ∂(cellNull J)) / l ^ s := hmom
    _ ≤ Real.exp (∑ b, blm s (lams b)) / l ^ s :=
        div_le_div_of_nonneg_right hprod (Real.rpow_nonneg hl0.le _)

/-- The start state (no blocks) carries no evidence. -/
theorem cellLRnn_of_nb_zero {J : ℕ} (hJ : J = 0) (lams : Fin J → ℝ) (g : Fin J → ℝ × ℝ) :
    cellLRnn lams g = 1 := by
  subst hJ
  unfold cellLRnn cellLR
  simp

end GwPaper.Tm
