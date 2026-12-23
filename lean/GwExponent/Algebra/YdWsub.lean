-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdQuad

/-!
# Part Yd, package YdWsub: `W(s) = ∫_{v>0} [v |v - 1/32| |s - 1/96 - v|]^{-1/2} dv`

Statements:
* `yd_yeWint_shift`: `yeWint s (t + 1/2) = 1/(√|1/4 - 8 (t²/8)| √|s - 1/96 - t²/8|)` (a function of `t²/8`);
* `yd_W_pointwise`: for `w > 0`, `ofReal (1/(√|1/4 - 8w| √|s - 1/96 - w|)) * ofReal (1/(√(1/8) √w)) =
  ofReal (ydF w) * ofReal (ydG (s - 1/96 - w))`;
* `yd_W_sub`: `yeW s = ydWv (s - 1/96)`.
Source: EXTENSION.md sect. C ("With `v = (z-1/2)²/8` the integral is a constant times ..."). The constant is
exactly `1` (checked numerically: `yd_check.py`, columns `Wz` and `Wv` agree to 4 digits).

Proof plan.
* `yd_yeWint_shift`: `unfold yeWint`; `congr 3` and `ring_nf` inside the absolute values:
  `(t + 1/2) * (1 - (t + 1/2)) = 1/4 - 8 * (t^2/8)` and `(t + 1/2 - 1/2)^2/8 = t^2/8`.
* `yd_W_pointwise`: `|1/4 - 8w| = 8 |w - 1/32|` (`abs_mul`, `ring_nf`), `√(8 |w - 1/32|) = √8 √|w - 1/32|`
  (`Real.sqrt_mul`), `√8 * √(1/8) = 1` (`← Real.sqrt_mul`, `norm_num`); then `← ENNReal.ofReal_mul` (both factors
  nonneg) on both sides and `congr 1`; `ydF`, `ydG` unfold to `1/(√w √|w - 1/32|)` and `1/√|s - 1/96 - w|`;
  `field_simp` when all square roots are positive, and the degenerate cases (`w = 1/32` or `w = s - 1/96`) give
  `0 = 0` (`by_cases`, `Real.sqrt_eq_zero'`, `div_zero`, `mul_zero`, `one_div`, `mul_inv`).
* `yd_W_sub`.
  1. `unfold yeW`; translation `z = t + 1/2`: `← lintegral_add_right_eq_self _ (1/2)`; `yd_yeWint_shift`.
  2. The integrand is `Ψ ((1/8) * t ^ 2 + 0)` with `Ψ w = ofReal (1 / (√|1/4 - 8w| * √|s - 1/96 - w|))`
     (measurable: `ENNReal.measurable_ofReal.comp (by fun_prop)`); `yd_quad_pos (1/8) 0 (by norm_num) Ψ hΨ` gives
     `∫⁻ w in Ioi 0, Ψ (w + 0) * ofReal (1 / (√(1/8) * √w))`.
  3. `setLIntegral_congr_fun measurableSet_Ioi` with `yd_W_pointwise` (and `add_zero`); the result is
     `ydWv (s - 1/96)` (`unfold ydWv`; `s - 1/96 - w` matches `(s - 1/96) - w`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The integrand of `W` after `z = t + 1/2` depends on `t²/8` only. -/
theorem yd_yeWint_shift (s t : ℝ) :
    yeWint s (t + 1 / 2) =
      1 / (Real.sqrt |1 / 4 - 8 * (t ^ 2 / 8)| * Real.sqrt |s - 1 / 96 - t ^ 2 / 8|) := by
  unfold yeWint
  have h1 : (t + 1 / 2) * (1 - (t + 1 / 2)) = 1 / 4 - 8 * (t ^ 2 / 8) := by ring
  have h2 : (t + 1 / 2 - 1 / 2) ^ 2 / 8 = t ^ 2 / 8 := by ring
  rw [h1, h2]

/-- After `v = t²/8` the integrand is `ydF v · ydG (c - v)`, `c = s - 1/96`. -/
theorem yd_W_pointwise (s w : ℝ) (hw : 0 < w) :
    ENNReal.ofReal (1 / (Real.sqrt |1 / 4 - 8 * w| * Real.sqrt |s - 1 / 96 - w|)) *
        ENNReal.ofReal (1 / (Real.sqrt (1 / 8) * Real.sqrt w)) =
      ENNReal.ofReal (ydF w) * ENNReal.ofReal (ydG (s - 1 / 96 - w)) := by
  have hF : 0 ≤ 1 / (Real.sqrt |1 / 4 - 8 * w| * Real.sqrt |s - 1 / 96 - w|) := by positivity
  have hF' : 0 ≤ 1 / (Real.sqrt (1 / 8) * Real.sqrt w) := by positivity
  have hF2 : 0 ≤ ydF w := by unfold ydF; positivity
  have hG2 : 0 ≤ ydG (s - 1 / 96 - w) := by unfold ydG; positivity
  rw [← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul hF2]
  congr 1
  unfold ydF ydG
  have habs : |1 / 4 - 8 * w| = 8 * |w - 1 / 32| := by
    rw [show 1 / 4 - 8 * w = -(8 * (w - 1 / 32)) by ring, abs_neg, abs_mul]
    norm_num
  have hsq : Real.sqrt |1 / 4 - 8 * w| = Real.sqrt 8 * Real.sqrt |w - 1 / 32| := by
    rw [habs, Real.sqrt_mul (by norm_num)]
  have h81 : Real.sqrt 8 * Real.sqrt (1 / 8) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hpq : (Real.sqrt 8)⁻¹ * (Real.sqrt (1 / 8))⁻¹ = 1 := by
    rw [← mul_inv, h81, inv_one]
  rw [hsq]
  simp only [one_div, mul_inv] at hpq ⊢
  linear_combination ((Real.sqrt |w - 32⁻¹|)⁻¹ * (Real.sqrt w)⁻¹ *
    (Real.sqrt |s - 96⁻¹ - w|)⁻¹) * hpq

/-- `W(s) = ydWv (s - 1/96) = ∫_{v>0} [v |v - 1/32| |s - 1/96 - v|]^{-1/2} dv`. -/
theorem yd_W_sub (s : ℝ) : yeW s = ydWv (s - 1 / 96) := by
  unfold yeW
  rw [← lintegral_add_right_eq_self (fun z => ENNReal.ofReal (yeWint s z)) (1 / 2)]
  simp_rw [yd_yeWint_shift]
  have hΨ : Measurable (fun w : ℝ =>
      ENNReal.ofReal (1 / (Real.sqrt |1 / 4 - 8 * w| * Real.sqrt |s - 1 / 96 - w|))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have key := yd_quad_pos (1 / 8) 0 (by norm_num) _ hΨ
  simp only [add_zero] at key
  rw [show (fun t : ℝ => ENNReal.ofReal (1 / (Real.sqrt |1 / 4 - 8 * (t ^ 2 / 8)| *
        Real.sqrt |s - 1 / 96 - t ^ 2 / 8|))) =
      fun t : ℝ => (fun w : ℝ => ENNReal.ofReal (1 / (Real.sqrt |1 / 4 - 8 * w| *
        Real.sqrt |s - 1 / 96 - w|))) (1 / 8 * t ^ 2) from by
      funext t; simp only; ring_nf]
  rw [key]
  unfold ydWv
  exact setLIntegral_congr_fun measurableSet_Ioi (fun w hw => yd_W_pointwise s w hw)

end GwExponent.Algebra
