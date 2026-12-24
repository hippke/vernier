-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfData

/-!
# CfTruncInt: the truncated radial integrals as finite sums of `G_n`

For `h = htr 130 cfWhat 100`: `h(2x) = 1{x ≤ 65} Σ_{j<100} ŵ_j x^j/(j+1)!`, so every radial integral
`∫_{x>0} (if 2x ≤ 130 then f x else 0) dx` with continuous `f` equals `∫_0^65 f`; polynomial-times-`e^{-x}` integrands
give sums of `cfG n`.

## Plan
* `cf_setIntegral_trunc`: the integrand is `Set.indicator (Iic 65) f` on `Ioi 0` (`2x ≤ 130 ↔ x ≤ 65`); so
  `∫_{Ioi 0} = ∫_{Ioc 0 65} f` (`MeasureTheory.setIntegral_indicator`, `Set.Ioi_inter_Iic`), and
  `intervalIntegral.integral_of_le (by norm_num)`. Integrability: `f` continuous on `Icc 0 65` (`ContinuousOn.integrableOn_Icc`,
  `integrableOn_Icc_iff_integrableOn_Ioc`).
* `cf_htr_two_mul`: `unfold htr`; `(2*x/2)^j = x^j` (`mul_div_cancel_left₀`).
* `cf_intervalIntegral_poly`: `intervalIntegral.integral_finsetSum` (each term continuous, hence interval integrable),
  `intervalIntegral.integral_const_mul`, `cfG` by definition.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cf_setIntegral_trunc (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x in Set.Ioi (0 : ℝ), (if 2 * x ≤ 130 then f x else 0) = ∫ x in (0 : ℝ)..65, f x := by
  have h1 : (fun x : ℝ => if 2 * x ≤ 130 then f x else 0) = Set.indicator (Set.Iic (65 : ℝ)) f := by
    ext x
    by_cases hx : x ≤ 65
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic (65 : ℝ) from hx), if_pos (by linarith)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (65 : ℝ) from hx), if_neg (by linarith)]
  rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    intervalIntegral.integral_of_le (by norm_num)]

theorem cf_htr_two_mul (x : ℝ) :
    htr 130 cfWhat 100 (2 * x) =
      if 2 * x ≤ 130 then ∑ j ∈ Finset.range 100, cfWhat j * x ^ j / ((j + 1).factorial : ℝ) else 0 := by
  unfold htr
  have h : 2 * x / 2 = x := by ring
  rw [h]

theorem cf_intervalIntegral_poly (s : Finset ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) :
    ∫ x in (0 : ℝ)..65, ∑ i ∈ s, c i * (x ^ e i * Real.exp (-x)) = ∑ i ∈ s, c i * cfG (e i) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  · intro i _
    exact (by fun_prop : Continuous fun x : ℝ => c i * (x ^ e i * Real.exp (-x))).intervalIntegrable _ _

end GwPaper.Cr
