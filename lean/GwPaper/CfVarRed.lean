-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfVarRed: `varBound` rewritten with nonnegative weights `μ_m - μ_201`

`Σ_{m=1}^{200} c_m μ_m + (R - Σ c_m) μ_201 = Σ c_m (μ_m - μ_201) + R μ_201`, `R = radSecond - radMean²`.

## Plan
`unfold varBound; rw [Finset.sum_sub_distrib … ]`: `simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; ring`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cf_varBound_eq (h : ℝ → ℝ) (μ : ℕ → ℝ) :
    varBound h 200 μ = ∑ m ∈ Finset.Icc 1 200, chaosCoef h m * (μ m - μ 201) +
      (radSecond h - radMean h ^ 2) * μ 201 := by
  unfold varBound
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

end GwPaper.Cr
