-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjDefs

/-!
# CjLip: Lipschitz bound of `G` (package)

`‖G(y) - G(y')‖ ≤ ½∫_{-1}^{1} ½|φ_y(s) - φ_{y'}(s)| ds ≤ |Δa|/2 + |Δb|/3 + |Δc|/4`
(`|e^{iu} - e^{iv}| ≤ |u - v|`, `E|s| = 1/2`, `E s² = 1/3`, `E|s|³ = 1/4` for `s` uniform on `[-1,1]`).

Plan. `cdG y - cdG y' = ½∫ (e^{iφ_y} - e^{iφ_y'})` (`intervalIntegral.integral_sub`, continuity → integrable);
`intervalIntegral.norm_integral_le_of_norm_le` (or `norm_integral_le_integral_norm` with `-1 ≤ 1`) and the pointwise
bound `‖exp(I u) - exp(I v)‖ ≤ |u - v|` (Mathlib: `Complex.norm_exp_I_mul_ofReal_sub_one_le` /
`Real.dist_exp_I`-type lemma; else `‖e^{iu}-e^{iv}‖ = ‖e^{i(u-v)} - 1‖ = 2|sin((u-v)/2)| ≤ |u-v|`);
then `|Δa s + Δb s² + Δc s³| ≤ |Δa||s| + |Δb|s² + |Δc||s|³` and the three integrals
`∫_{-1}^{1}|s| = 1`, `∫ s² = 2/3`, `∫|s|³ = 1/2` (split at 0, `integral_pow`, `integral_comp_neg`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- `‖e^{iu} - e^{iv}‖ ≤ |u - v|` for real `u, v`. -/
private theorem cj_lip_exp_diff (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have e : Complex.exp (Complex.I * (u : ℂ))
      = Complex.exp (Complex.I * (v : ℂ)) * Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h : Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))
      = Complex.exp (Complex.I * (v : ℂ)) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← e]
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  calc ‖Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1‖ ≤ ‖u - v‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |u - v| := Real.norm_eq_abs _

/-- `∫_{-1}^{1} |s|^k ds = 2/(k+1)`. -/
private theorem cj_lip_abs_pow (k : ℕ) :
    ∫ s in (-1 : ℝ)..1, |s| ^ k = 2 / ((k : ℝ) + 1) := by
  have hc : Continuous fun s : ℝ => |s| ^ k := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
  have h1 : ∫ s in (-1 : ℝ)..0, |s| ^ k = ∫ s in (-1 : ℝ)..0, (-s) ^ k := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp only [abs_of_nonpos hs.2]
  have h2 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
    (f := fun x : ℝ => x ^ k)
  simp only [neg_zero, neg_neg] at h2
  have h3 : ∫ s in (0 : ℝ)..1, |s| ^ k = ∫ s in (0 : ℝ)..1, s ^ k := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [abs_of_nonneg hs.1]
  rw [h1, h2, h3, integral_pow]
  simp
  ring

theorem cj_G_lip (y y' : Θ) :
    ‖cdG y - cdG y'‖ ≤ |y 0 - y' 0| / 2 + |y 1 - y' 1| / 3 + |y 2 - y' 2| / 4 := by
  have c1 : Continuous fun s : ℝ => Complex.exp (Complex.I * (cdPhi y s : ℂ)) := by
    unfold cdPhi; fun_prop
  have c2 : Continuous fun s : ℝ => Complex.exp (Complex.I * (cdPhi y' s : ℂ)) := by
    unfold cdPhi; fun_prop
  have hG : cdG y - cdG y' = (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1,
      (Complex.exp (Complex.I * (cdPhi y s : ℂ)) - Complex.exp (Complex.I * (cdPhi y' s : ℂ))) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable (-1) 1) (c2.intervalIntegrable (-1) 1)]
    unfold cdG
    ring
  have hcg : Continuous fun s : ℝ =>
      |y 0 - y' 0| * |s| + |y 1 - y' 1| * |s| ^ 2 + |y 2 - y' 2| * |s| ^ 3 := by
    fun_prop
  have hbound : ‖∫ s in (-1 : ℝ)..1,
      (Complex.exp (Complex.I * (cdPhi y s : ℂ)) - Complex.exp (Complex.I * (cdPhi y' s : ℂ)))‖
      ≤ ∫ s in (-1 : ℝ)..1,
        (|y 0 - y' 0| * |s| + |y 1 - y' 1| * |s| ^ 2 + |y 2 - y' 2| * |s| ^ 3) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun s _ => ?_) (hcg.intervalIntegrable (-1) 1)
    refine (cj_lip_exp_diff _ _).trans ?_
    have e : cdPhi y s - cdPhi y' s
        = (y 0 - y' 0) * s + (y 1 - y' 1) * s ^ 2 + (y 2 - y' 2) * s ^ 3 := by
      unfold cdPhi; ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    simp only [abs_mul, abs_pow]
  have hI : ∫ s in (-1 : ℝ)..1,
      (|y 0 - y' 0| * |s| + |y 1 - y' 1| * |s| ^ 2 + |y 2 - y' 2| * |s| ^ 3)
      = |y 0 - y' 0| * 1 + |y 1 - y' 1| * (2 / 3) + |y 2 - y' 2| * (1 / 2) := by
    have hAB : IntervalIntegrable
        (fun s : ℝ => |y 0 - y' 0| * |s| + |y 1 - y' 1| * |s| ^ 2) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hC : IntervalIntegrable (fun s : ℝ => |y 2 - y' 2| * |s| ^ 3) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hA : IntervalIntegrable (fun s : ℝ => |y 0 - y' 0| * |s|) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hB : IntervalIntegrable (fun s : ℝ => |y 1 - y' 1| * |s| ^ 2) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hAB hC,
      intervalIntegral.integral_add hA hB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have h1 : ∫ s in (-1 : ℝ)..1, |s| = 1 := by
      have h := cj_lip_abs_pow 1
      norm_num at h
      exact h
    have h2 : ∫ s in (-1 : ℝ)..1, |s| ^ 2 = 2 / 3 := by
      rw [cj_lip_abs_pow 2]; norm_num
    have h3 : ∫ s in (-1 : ℝ)..1, |s| ^ 3 = 1 / 2 := by
      rw [cj_lip_abs_pow 3]; norm_num
    rw [h1, h2, h3]
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hI] at hmul
  rw [hG, norm_mul, hn]
  linarith

end GwPaper.Cr
