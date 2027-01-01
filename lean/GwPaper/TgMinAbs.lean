-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: smallest and largest |A| over an interval (the R9 audit notes, m2)

Sub-part Tg (group Ct), package `TgMinAbs`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S5/S6 (intervals of `A_s` over a cell, `psi(max_I |A|)`, `e2(min_I |A|)`); the R9 audit notes, m2 (the minimum over the corners is not `min |A|` when the interval contains 0).

## Statement
For `A ∈ [lo, hi]`: `0 ≤ minAbs lo hi ≤ |A| ≤ maxAbs lo hi`; `minAbs lo hi = 0` when `lo ≤ 0 ≤ hi`.

## Proof plan
`unfold minAbs maxAbs`, `split_ifs`, `abs_le`, `le_abs_self`, `neg_abs_le`, `min_le_iff`, `le_max_iff`, cases on the
signs (`push_neg` gives `0 < lo` or `hi < 0`), `abs_of_pos`, `abs_of_neg`, `linarith`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_minAbs_nonneg (lo hi : ℝ) : 0 ≤ minAbs lo hi := by
  unfold minAbs
  split_ifs
  · exact le_refl 0
  · exact le_min (abs_nonneg lo) (abs_nonneg hi)

theorem tg_minAbs_le (lo hi A : ℝ) (hA : A ∈ Icc lo hi) : minAbs lo hi ≤ |A| := by
  obtain ⟨h1, h2⟩ := hA
  unfold minAbs
  split_ifs with h
  · exact abs_nonneg A
  · rcases lt_or_ge 0 lo with hl | hl
    · have hA0 : 0 < A := lt_of_lt_of_le hl h1
      refine le_trans (min_le_left _ _) ?_
      rw [abs_of_pos hl, abs_of_pos hA0]
      exact h1
    · have hi0 : hi < 0 := by
        by_contra hc
        push_neg at hc
        exact h ⟨hl, hc⟩
      have hA0 : A < 0 := lt_of_le_of_lt h2 hi0
      refine le_trans (min_le_right _ _) ?_
      rw [abs_of_neg hi0, abs_of_neg hA0]
      linarith

theorem tg_le_maxAbs (lo hi A : ℝ) (hA : A ∈ Icc lo hi) : |A| ≤ maxAbs lo hi := by
  obtain ⟨h1, h2⟩ := hA
  unfold maxAbs
  rcases le_total 0 A with hA0 | hA0
  · rw [abs_of_nonneg hA0]
    refine le_max_of_le_right ?_
    rw [abs_of_nonneg (le_trans hA0 h2)]
    exact h2
  · rw [abs_of_nonpos hA0]
    refine le_max_of_le_left ?_
    rw [abs_of_nonpos (le_trans h1 hA0)]
    linarith

theorem tg_minAbs_zero (lo hi : ℝ) (h : lo ≤ 0 ∧ 0 ≤ hi) : minAbs lo hi = 0 := by
  unfold minAbs
  rw [if_pos h]

end GwPaper.Ct
