-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmBoxLin: linear forms on boxes (package)

Plan. For `y ∈ cmBox lo hi`: each term `p_i y_i ≥ p_i (if 0 ≤ p_i then lo_i else hi_i)` (cases on the sign,
`mul_le_mul_of_nonneg_left` / `mul_le_mul_of_nonpos_left`), sum with `Finset.sum_le_sum`; `Fin.sum_univ_three`
for the bridge to `p 0 * y 0 + p 1 * y 1 + p 2 * y 2`. The max version is the min version for `-p` (or the same proof).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cm_lmin_le (lo hi p y : Θ) (hy : y ∈ cmBox lo hi) :
    cmLmin lo hi p ≤ p 0 * y 0 + p 1 * y 1 + p 2 * y 2 := by
  have key : ∀ i : Fin 3, p i * (if 0 ≤ p i then lo i else hi i) ≤ p i * y i := by
    intro i
    obtain ⟨hl, hh⟩ := hy i
    split_ifs with hp
    · exact mul_le_mul_of_nonneg_left hl hp
    · exact mul_le_mul_of_nonpos_left hh (le_of_lt (not_le.mp hp))
  unfold cmLmin
  rw [Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]

theorem cm_le_lmax (lo hi p y : Θ) (hy : y ∈ cmBox lo hi) :
    p 0 * y 0 + p 1 * y 1 + p 2 * y 2 ≤ cmLmax lo hi p := by
  have key : ∀ i : Fin 3, p i * y i ≤ p i * (if 0 ≤ p i then hi i else lo i) := by
    intro i
    obtain ⟨hl, hh⟩ := hy i
    split_ifs with hp
    · exact mul_le_mul_of_nonneg_left hh hp
    · exact mul_le_mul_of_nonpos_left hl (le_of_lt (not_le.mp hp))
  unfold cmLmax
  rw [Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]

end GwPaper.Cr
