-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs

/-!
# OpInner: the data–amplitude inner product in circular coordinates

`⟨A(μ,ψ,φ), y⟩ = √aR2(μ) (yRr cos(φ+2ψ) + yRi sin(φ+2ψ)) + √aL2(μ) (yLr cos(φ−2ψ) + yLi sin(φ−2ψ))` with
`yRr = (y0 − y3)/√2`, `yRi = (y1 + y2)/√2`, `yLr = (y0 + y3)/√2`, `yLi = (y1 − y2)/√2` (checked).
Also `yRr² + yRi² = circR y`, `yLr² + yLi² = circL y`.

## Proof plan
`√aR2 μ = (1+μ)²/√6.4` and `√aL2 μ = (1−μ)²/√6.4` (`Real.sqrt_eq_iff`, squares are nonnegative); `√6.4 = 2 √0.8 √2`
(`Real.sqrt_mul`); expand `cos (φ ± 2ψ)`, `sin (φ ± 2ψ)` (`Real.cos_add`, `Real.sin_add`, `Real.cos_sub`, `Real.sin_sub`),
unfold `ampPhys aPlus aCross`, `Fin.sum_univ_four`, `field_simp`, `ring` (after naming `√0.8`, `√2` and using their squares).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_inner_ampPhys (μ ψ φ : ℝ) (y : V4) :
    ∑ i, ampPhys μ ψ φ i * y i =
      Real.sqrt (aR2 μ) * ((y 0 - y 3) / Real.sqrt 2 * Real.cos (φ + 2 * ψ) +
          (y 1 + y 2) / Real.sqrt 2 * Real.sin (φ + 2 * ψ)) +
        Real.sqrt (aL2 μ) * ((y 0 + y 3) / Real.sqrt 2 * Real.cos (φ - 2 * ψ) +
          (y 1 - y 2) / Real.sqrt 2 * Real.sin (φ - 2 * ψ)) := by
  have hr : 0 < Real.sqrt (8 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt (8 / 10 : ℝ) ^ 2 = 8 / 10 := Real.sq_sqrt (by norm_num)
  have ht : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR : Real.sqrt (aR2 μ) = (1 + μ) ^ 2 / (2 * Real.sqrt (8 / 10) * Real.sqrt 2) := by
    have h : aR2 μ = ((1 + μ) ^ 2 / (2 * Real.sqrt (8 / 10) * Real.sqrt 2)) ^ 2 := by
      unfold aR2
      rw [div_pow, mul_pow, mul_pow, hr2, ht2]; ring
    rw [h]; exact Real.sqrt_sq (by positivity)
  have hL : Real.sqrt (aL2 μ) = (1 - μ) ^ 2 / (2 * Real.sqrt (8 / 10) * Real.sqrt 2) := by
    have h : aL2 μ = ((1 - μ) ^ 2 / (2 * Real.sqrt (8 / 10) * Real.sqrt 2)) ^ 2 := by
      unfold aL2
      rw [div_pow, mul_pow, mul_pow, hr2, ht2]; ring
    rw [h]; exact Real.sqrt_sq (by positivity)
  rw [hR, hL]
  simp only [Fin.sum_univ_four, ampPhys, aPlus, aCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  rw [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  field_simp
  rw [ht2]
  ring

theorem op_circR_polar (y : V4) :
    ((y 0 - y 3) / Real.sqrt 2) ^ 2 + ((y 1 + y 2) / Real.sqrt 2) ^ 2 = circR y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold circR
  rw [div_pow, div_pow, h2]
  ring

theorem op_circL_polar (y : V4) :
    ((y 0 + y 3) / Real.sqrt 2) ^ 2 + ((y 1 - y 2) / Real.sqrt 2) ^ 2 = circL y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold circL
  rw [div_pow, div_pow, h2]
  ring

end GwPaper.Op
