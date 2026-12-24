-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfTruncInt

/-!
# CfTruncSecond: `radSecond h = e^{-65} cfE2R`

`h(2x)² x e^{-x} = 1{x ≤ 65} Σ_j Σ_k ŵ_j ŵ_k/((j+1)!(k+1)!) x^{j+k+1} e^{-x}`.

## Plan
As CfTruncMean, with `(if p then a else 0)^2 = if p then a^2 else 0` (`ite_pow`, `zero_pow two_ne_zero`), `sq`,
`Finset.sum_mul_sum` and `Finset.sum_product'`-free double sums (`cf_intervalIntegral_poly` applied to the inner and outer
sums via `intervalIntegral.integral_finset_sum` twice, or to the product finset `range 100 ×ˢ range 100`),
`x^j x^k x = x^{j+k+1}` (`pow_add`, `pow_succ`; `ring`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cf_radSecond_eq : radSecond (htr 130 cfWhat 100) = Real.exp (-65) * cfE2R := by
  have hint : (fun x : ℝ => htr 130 cfWhat 100 (2 * x) ^ 2 * x * Real.exp (-x)) =
      fun x : ℝ => if 2 * x ≤ 130 then ∑ j ∈ Finset.range 100, ∑ k ∈ Finset.range 100,
        (cfWhat j * cfWhat k / (((j + 1).factorial : ℝ) * ((k + 1).factorial : ℝ))) *
          (x ^ (j + k + 1) * Real.exp (-x)) else 0 := by
    funext x
    rw [cf_htr_two_mul]
    split_ifs
    · rw [sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · simp
  have hcont : Continuous fun x : ℝ => ∑ j ∈ Finset.range 100, ∑ k ∈ Finset.range 100,
        (cfWhat j * cfWhat k / (((j + 1).factorial : ℝ) * ((k + 1).factorial : ℝ))) *
          (x ^ (j + k + 1) * Real.exp (-x)) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => by fun_prop
  have hexp : Real.exp (-65) * Real.exp 65 = 1 := by
    rw [← Real.exp_add]
    norm_num
  unfold radSecond
  rw [hint, cf_setIntegral_trunc _ hcont, intervalIntegral.integral_finsetSum]
  · unfold cfE2R
    simp only [cfJ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cf_intervalIntegral_poly (Finset.range 100)
      (fun k => cfWhat j * cfWhat k / (((j + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)))
      (fun k => j + k + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cfSx]
    linear_combination (-(cfWhat j * cfWhat k / (((j + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) *
      cfG (j + k + 1))) * hexp
  · intro j _
    exact (continuous_finsetSum _ fun k _ => by fun_prop :
      Continuous fun x : ℝ => ∑ k ∈ Finset.range 100,
        (cfWhat j * cfWhat k / (((j + 1).factorial : ℝ) * ((k + 1).factorial : ℝ))) *
          (x ^ (j + k + 1) * Real.exp (-x))).intervalIntegrable _ _

end GwPaper.Cr
