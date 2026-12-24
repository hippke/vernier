-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmBlockJensen

/-!
# Tm: the cell ratio is a product over independent blocks

Proof plan.
* `cellLR_pos`, `measurable_cellLR` (`Finset.prod_pos` with `blockLR_pos`; `Finset.measurable_prod` with
  `(continuous_blockLR _).measurable.comp (measurable_pi_apply b)`).
* `integral_cellLR_rpow`: `(∏ b, x b) ^ p = ∏ b, x b ^ p` for nonnegative factors (`Real.finset_prod_rpow`), then
  `MeasureTheory.integral_fintype_prod_eq_prod` for `Measure.pi`.
* `integrable_cellLR_rpow`: `MeasureTheory.Integrable.fintype_prod` (product of integrable functions of different
  coordinates under `Measure.pi`) with `integrable_blockLR_rpow`.
* `integral_cellLR`: `p = 1` and `integral_blockLR`; `integrable_cellLR` likewise.
-/

open MeasureTheory
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

instance isProbabilityMeasure_cellNull (J : ℕ) : IsProbabilityMeasure (cellNull J) := by
  unfold cellNull
  infer_instance

theorem cellLR_pos {J : ℕ} (lams : Fin J → ℝ) (g : Fin J → ℝ × ℝ) : 0 < cellLR lams g := by
  unfold cellLR
  exact Finset.prod_pos (fun b _ => blockLR_pos _ _)

theorem measurable_cellLR {J : ℕ} (lams : Fin J → ℝ) : Measurable (cellLR lams) := by
  unfold cellLR
  refine Finset.measurable_prod _ (fun b _ => ?_)
  exact (continuous_blockLR (lams b)).measurable.comp (measurable_pi_apply b)

private lemma tmcm_rpow_prod {J : ℕ} (lams : Fin J → ℝ) (p : ℝ) (g : Fin J → ℝ × ℝ) :
    cellLR lams g ^ p = ∏ b, blockLR (lams b) (g b) ^ p := by
  unfold cellLR
  exact (Real.finsetProd_rpow _ _ (fun b _ => (blockLR_pos _ _).le) p).symm

theorem integrable_cellLR_rpow {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun g => cellLR lams g ^ p) (cellNull J) := by
  simp_rw [tmcm_rpow_prod]
  unfold cellNull
  exact Integrable.fintype_prod (f := fun b (x : ℝ × ℝ) => blockLR (lams b) x ^ p)
    (fun b => integrable_blockLR_rpow _ p (hl b) hp)

theorem integral_cellLR_rpow {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) (p : ℝ) (hp : 0 ≤ p) :
    ∫ g, cellLR lams g ^ p ∂(cellNull J) = ∏ b, ∫ x, blockLR (lams b) x ^ p ∂gauss2 := by
  simp_rw [tmcm_rpow_prod]
  unfold cellNull
  exact integral_fintype_prod_eq_prod (f := fun b (x : ℝ × ℝ) => blockLR (lams b) x ^ p)

theorem integrable_cellLR {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) :
    Integrable (cellLR lams) (cellNull J) := by
  simpa using integrable_cellLR_rpow lams hl 1 zero_le_one

theorem integral_cellLR {J : ℕ} (lams : Fin J → ℝ) (hl : ∀ b, 0 ≤ lams b) :
    ∫ g, cellLR lams g ∂(cellNull J) = 1 := by
  have h := integral_cellLR_rpow lams hl 1 zero_le_one
  simp only [Real.rpow_one] at h
  rw [h]
  exact Finset.prod_eq_one (fun b _ => integral_blockLR _ (hl b))

end GwPaper.Tm
