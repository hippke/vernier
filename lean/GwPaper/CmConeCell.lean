-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmConeCell: the near part of a cone lies in one cone cell (package)

Plan. (1) `cm_cone_sub_cell`: for `y ∈ cmCone i s` with `cmSg s * y i ≤ T` take `w = (cmSg s * y i, y_{oth 0}/w₀, y_{oth 1}/w₀)`
(`w₀ > 0`, `|y_j| ≤ w₀` gives `|v_j| ≤ 1`; `cmFaceMap i s w = y` by `funext k`, cases `k = i` / `k = oth 0` / `k = oth 1`
(`Fin.succAbove` is a bijection onto `{k ≠ i}`: `Fin.exists_succAbove_eq`), `cmSg s * cmSg s = 1`, `field_simp`).
(2) `cm_near_cone_T`: on `cmNear` (`cdV ≤ 6`): `i = 2`: `cdV ≥ 4c²/175` gives `c² ≤ 262.5`, `|c| ≤ 17`; `i = 1`:
`cdV ≥ 4b²/45`, `|b| ≤ 9`; `i = 0`: in the cone `|c| ≤ |a|`, so `|a + 3c/5| ≥ 2|a|/5` and `cdV ≥ 4a²/75`, `|a| ≤ 11`
(`fin_cases i`, `nlinarith`/`abs_le` with the explicit `cdV`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_cone_sub_cell (i : Fin 3) (s : Bool) (T : ℝ) :
    cmCone i s ∩ {y | cmSg s * y i ≤ T} ⊆ cmCell i s 0 T (fun _ => -1) (fun _ => 1) := by
  rintro y ⟨⟨hpos, hbd⟩, hT⟩
  have hsq : cmSg s * cmSg s = 1 := by unfold cmSg; split_ifs <;> norm_num
  have hne : cmSg s * y i ≠ 0 := hpos.ne'
  have hq : ∀ j, |y j / (cmSg s * y i)| ≤ 1 := by
    intro j
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hbd j
  have hcov : ∀ i k : Fin 3, k ≠ i →
      (k = cmOth i 0 ∧ k ≠ cmOth i 1) ∨ (k ≠ cmOth i 0 ∧ k = cmOth i 1) := by decide
  refine ⟨![cmSg s * y i, y (cmOth i 0) / (cmSg s * y i), y (cmOth i 1) / (cmSg s * y i)], ?_, ?_⟩
  · obtain ⟨h1a, h1b⟩ := abs_le.mp (hq (cmOth i 0))
    obtain ⟨h2a, h2b⟩ := abs_le.mp (hq (cmOth i 1))
    exact ⟨hpos.le, hT, h1a, h1b, h2a, h2b⟩
  · funext k
    by_cases hk : k = i
    · subst hk
      simp only [cmFaceMap, Matrix.cons_val_zero, ite_true]
      rw [← mul_assoc, hsq, one_mul]
    · simp only [cmFaceMap]
      rcases hcov i k hk with h | h
      · rw [if_neg hk, if_pos h.1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h.1]
        exact mul_div_cancel₀ _ hne
      · rw [if_neg hk, if_neg h.1]
        show cmSg s * y i * (y (cmOth i 1) / (cmSg s * y i)) = y k
        rw [h.2]
        exact mul_div_cancel₀ _ hne

theorem cm_near_cone_T (i : Fin 3) (s : Bool) :
    ∀ y ∈ cmNear ∩ cmCone i s, cmSg s * y i ≤ ![11, 9, 17] i := by
  rintro y ⟨⟨_, hV⟩, hpos, hbd⟩
  have hV6 : cdV y ≤ 6 := hV
  unfold cdV at hV6
  have hσ : cmSg s = 1 ∨ cmSg s = -1 := by unfold cmSg; split_ifs <;> simp
  fin_cases i
  · show cmSg s * y 0 ≤ 11
    have hpos' : 0 < cmSg s * y 0 := hpos
    have hbd2 : |y 2| ≤ cmSg s * y 0 := hbd 2
    obtain ⟨h2a, h2b⟩ := abs_le.mp hbd2
    generalize cmSg s = σ at hσ hpos' h2a h2b ⊢
    rcases hσ with rfl | rfl
    all_goals
      have hx : (2 * y 0 / 5) ^ 2 ≤ (y 0 + 3 * y 2 / 5) ^ 2 := by nlinarith
      have hy : y 0 ^ 2 ≤ 112.5 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      nlinarith
  · show cmSg s * y 1 ≤ 9
    have hy : y 1 ^ 2 ≤ 67.5 := by nlinarith [sq_nonneg (y 0 + 3 * y 2 / 5), sq_nonneg (y 2)]
    generalize cmSg s = σ at hσ ⊢
    rcases hσ with rfl | rfl <;> nlinarith
  · show cmSg s * y 2 ≤ 17
    have hy : y 2 ^ 2 ≤ 262.5 := by nlinarith [sq_nonneg (y 0 + 3 * y 2 / 5), sq_nonneg (y 1)]
    generalize cmSg s = σ at hσ ⊢
    rcases hσ with rfl | rfl <;> nlinarith

end GwPaper.Cr
