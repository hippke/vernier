-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfTruncInt

/-!
# CfTruncMean: `radMean h = e^{-65} P'_0`

`radMean h = ∫_{x>0} h(2x) x e^{-x} = Σ_j ŵ_j/(j+1)! G_{j+1} = e^{-65} Σ_j ŵ_j/(j+1)! S_{j+1}` (`S = e^{65} G`).

## Plan
`unfold radMean`; rewrite the integrand with `cf_htr_two_mul` into `if 2x ≤ 130 then f x else 0`,
`f x = Σ_j (ŵ_j/(j+1)!) * (x^(j+1) * e^{-x})` (`Finset.sum_mul`, `pow_succ`; `ite_mul`, `zero_mul`), then
`cf_setIntegral_trunc` (`f` continuous: `continuous_finset_sum`, `fun_prop`) and `cf_intervalIntegral_poly`;
finally `cfPp`, `cfSx`: `exp(-65) * exp 65 = 1` (`Real.exp_neg`, `inv_mul_cancel₀`), `Finset.mul_sum`, `cfJ = 100`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cf_radMean_eq : radMean (htr 130 cfWhat 100) = Real.exp (-65) * cfPp 0 := by
  have hint : (fun x : ℝ => htr 130 cfWhat 100 (2 * x) * x * Real.exp (-x)) =
      fun x : ℝ => if 2 * x ≤ 130 then ∑ j ∈ Finset.range 100,
        (cfWhat j / ((j + 1).factorial : ℝ)) * (x ^ (j + 1) * Real.exp (-x)) else 0 := by
    funext x
    rw [cf_htr_two_mul]
    split_ifs
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp
  have hcont : Continuous fun x : ℝ => ∑ j ∈ Finset.range 100,
      (cfWhat j / ((j + 1).factorial : ℝ)) * (x ^ (j + 1) * Real.exp (-x)) :=
    continuous_finsetSum (Finset.range 100) fun j _ => by fun_prop
  have hexp : Real.exp (-65) * Real.exp 65 = 1 := by
    rw [← Real.exp_add]
    norm_num
  unfold radMean
  rw [hint, cf_setIntegral_trunc _ hcont,
    cf_intervalIntegral_poly (Finset.range 100) (fun j => cfWhat j / ((j + 1).factorial : ℝ))
      (fun j => j + 1)]
  simp only [cfPp, cfJ, cfSx, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (-(cfWhat j / ((j + 1).factorial : ℝ) * cfG (j + 1))) * hexp

end GwPaper.Cr
