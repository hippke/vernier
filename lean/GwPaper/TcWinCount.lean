-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcIntCount

/-!
# TcWinCount: child count of a 1-d rectangular window (package of sub-part Tc, group Ct)

Statement `tc_window_count_aux` (restated as `tc_window_count` in `TcMain`): the grid points `s + j δ₁` within
`(δ₀ + δ₁)/2` of `x` number at most `⌊(δ₀ + δ₁)/δ₁⌋₊ + 1`, for every shift `s` (R8 §5.2; the child count of a
`rect_window` stage is the product of such per-axis counts, R8's `512 = 4·4·32`).

Proof plan (8-15 lines): apply `tc_card_int_scaled S (s - x) δ1 (-((δ0 + δ1)/2)) ((δ0 + δ1)/2) h1.ne'`; membership
from `hS` (`abs_le`, the expression `s - x + δ1 * j = s + j * δ1 - x` by `ring`); then rewrite
`((δ0+δ1)/2 - (-((δ0+δ1)/2))) / |δ1| = (δ0 + δ1)/δ1` (`abs_of_pos h1`, `ring`).
-/

namespace GwPaper.Ct

theorem tc_window_count_aux (δ0 δ1 x s : ℝ) (h0 : 0 < δ0) (h1 : 0 < δ1) (S : Finset ℤ)
    (hS : ∀ j ∈ S, |s + j * δ1 - x| ≤ (δ0 + δ1) / 2) : S.card ≤ ⌊(δ0 + δ1) / δ1⌋₊ + 1 := by
  have hα : δ1 ≠ 0 := h1.ne'
  have hmem : ∀ j ∈ S, (s - x) + δ1 * (j : ℝ) ∈ Set.Icc (-((δ0 + δ1) / 2)) ((δ0 + δ1) / 2) := by
    intro j hj
    have h := abs_le.mp (hS j hj)
    have he : (s - x) + δ1 * (j : ℝ) = s + (j : ℝ) * δ1 - x := by ring
    rw [he]
    exact ⟨h.1, h.2⟩
  have hcard := tc_card_int_scaled S (s - x) δ1 (-((δ0 + δ1) / 2)) ((δ0 + δ1) / 2) hα hmem
  have hfl : ((δ0 + δ1) / 2 - -((δ0 + δ1) / 2)) / |δ1| = (δ0 + δ1) / δ1 := by
    rw [abs_of_pos h1]; ring
  rw [hfl] at hcard
  exact hcard

end GwPaper.Ct
