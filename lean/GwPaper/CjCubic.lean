-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjCubicPieces
import GwPaper.CjCubicNum

/-!
# CjCubic: `c ≥ 9 ⇒ ‖G‖ ≤ 43/50` for all `a, b` (package)

Put `w = a - b²/(3c)`. If `w ≥ 0`: `cj_cubic_num_pos` and `cj_cubic_pos`. If `w < 0`: `σ = √(-w/(3c))`
(`Real.sq_sqrt`, `-w/(3c) ≥ 0`), so `w = -3cσ²`; `cj_cubic_num_neg` gives `d₁, d₂`; `cj_cubic_neg`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_sup_cubic (a b c : ℝ) (hc : cjC1 ≤ c) : ‖cdG ![a, b, c]‖ ≤ 43 / 50 := by
  have hc9 : (9 : ℝ) ≤ c := by
    unfold cjC1 at hc
    exact hc
  have hc0 : (0 : ℝ) < c := by linarith
  by_cases hw : 0 ≤ a - b ^ 2 / (3 * c)
  · obtain ⟨d0, hd0, h0, hle⟩ := cj_cubic_num_pos c hc9
    exact (cj_cubic_pos a b c d0 hc0 hw hd0 h0).trans hle
  · have hw' : a - b ^ 2 / (3 * c) < 0 := not_le.mp hw
    obtain ⟨σ, hσ0, hw'⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ a - b ^ 2 / (3 * c) = -(3 * c * σ ^ 2) := by
      have hnn : 0 ≤ -(a - b ^ 2 / (3 * c)) / (3 * c) :=
        div_nonneg (by linarith) (by positivity)
      refine ⟨Real.sqrt (-(a - b ^ 2 / (3 * c)) / (3 * c)), Real.sqrt_nonneg _, ?_⟩
      rw [Real.sq_sqrt hnn]
      have h3c : (3 * c) ≠ 0 := by positivity
      field_simp
    obtain ⟨d1, d2, hd1, h1, h2, hle⟩ := cj_cubic_num_neg c σ hc9 hσ0
    exact (cj_cubic_neg a b c σ d1 d2 hc0 hσ0 hw' hd1 h1 h2).trans hle

end GwPaper.Cr
