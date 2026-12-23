-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetW
import GwExponent.Algebra.DetSpreadAux
import GwExponent.Algebra.SpreadCriteria

/-!
# A scan statistic with gap at least 1/2 is a (1, 4)-spread detector (package `DetScanSpread`)

If `|μ| ≤ 1` and `gap μ (scanFun μ t) ≥ 1/2`, then `nullVar (scanFun μ t) > 0` and the scan statistic is
`(1, 4)`-spread.

Source: LOWER.md Lemma 1.3 (a) (`spread_of_bounded`), brief of part Det.

Proof plan.
* `spread_of_bounded μ (scanFun μ t) hμ (scanFun_mem μ t) (by norm_num : (0:ℝ) < 1/2) hg` gives
  `IsSpread μ f (2 * (1/2)) (1 / (1/2)^2)`; rewrite the constants with
  `have e1 : (2:ℝ) * (1/2) = 1 := by norm_num`, `have e2 : (1:ℝ) / (1/2)^2 = 4 := by norm_num` and `rw [e1, e2] at h`.
* `nullVar_pos_of_gap_ne μ f (by linarith : gap μ f ≠ 0)` (use `ne_of_gt`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem scan_spread_of_gap (μ : Θ → ι → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1) {t : ℝ}
    (hg : 1 / 2 ≤ gap μ (scanFun μ t)) :
    0 < nullVar (scanFun μ t) ∧ IsSpread μ (scanFun μ t) 1 4 := by
  have hspread := spread_of_bounded μ (scanFun μ t) hμ (scanFun_mem μ t)
    (by norm_num : (0:ℝ) < 1/2) hg
  have e1 : (2:ℝ) * (1/2) = 1 := by norm_num
  have e2 : (1:ℝ) / (1/2)^2 = 4 := by norm_num
  rw [e1, e2] at hspread
  have hpos : (0:ℝ) < gap μ (scanFun μ t) := by linarith
  exact ⟨nullVar_pos_of_gap_ne μ (scanFun μ t) hpos.ne', hspread⟩

end GwExponent.Algebra
