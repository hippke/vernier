-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmOrient: the orientation factor `g` has unit mean

Source: paper Sect. 2.1: "g = [(1+c²)²/4 + c²]/0.8 is the sky-averaged orientation factor of unit mean for c = |cos ι|
uniform on [0,1]". `∫_0^1 ((1+c²)²/4 + c²) dc = (1 + 2/3 + 1/5)/4 + 1/3 = 7/15 + 5/15 = 4/5`.

Proof plan:
* `integral_gOrient`: `unfold gOrient`; expand `(1+c²)²/4 + c² = 1/4 + (3/2)c² + c⁴/4` (`funext; ring` under the integral via
  `intervalIntegral.integral_congr`), split with `intervalIntegral.integral_add`/`integral_const_mul` (polynomials are
  interval integrable: `Continuous.intervalIntegrable`, or `intervalIntegrable_pow`), `integral_pow`, `integral_const`, `norm_num`.
  Alternatively `intervalIntegral.integral_eq_sub_of_hasDerivAt` with the antiderivative `(c/4 + c³/2 + c⁵/20)/0.8`.
* `gOrient_ge`: `(1+c²)² ≥ 1`, `c² ≥ 0`: `unfold gOrient; nlinarith [sq_nonneg c, sq_nonneg (c^2)]` after `div_le_div_iff₀`/`le_div_iff₀`.
* `gOrient_le`: for `c ∈ [0,1]`, `c² ≤ 1`: `(1+c²)²/4 + c² ≤ 2`; `nlinarith`.

Helper lemmas: `private` or prefix `pmOrient_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem integral_gOrient : ∫ c in (0 : ℝ)..1, gOrient c = 1 := by
  have hf : (fun c : ℝ => gOrient c) = fun c : ℝ => (1/4 + (3/2) * c^2 + c^4/4) / 0.8 := by
    funext c; unfold gOrient; ring
  have i1 : IntervalIntegrable (fun _ : ℝ => (1/4 : ℝ)) MeasureTheory.volume 0 1 := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun c : ℝ => (3/2 : ℝ) * c ^ 2) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i4 : IntervalIntegrable (fun c : ℝ => c ^ 4 / 4) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have e1 : ∫ _c in (0 : ℝ)..1, (1/4 : ℝ) = 1/4 := by simp
  have e2 : ∫ c in (0 : ℝ)..1, (3/2 : ℝ) * c ^ 2 = 1/2 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have e4 : ∫ c in (0 : ℝ)..1, c ^ 4 / 4 = 1/20 := by
    rw [intervalIntegral.integral_div, integral_pow]; norm_num
  rw [hf, intervalIntegral.integral_div, intervalIntegral.integral_add (i1.add i2) i4,
    intervalIntegral.integral_add i1 i2, e1, e2, e4]
  norm_num

theorem gOrient_ge (c : ℝ) : 5 / 16 ≤ gOrient c := by
  unfold gOrient
  have h1 : (1 : ℝ) ≤ (1 + c ^ 2) ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg (c^2)]
  have h2 : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
  have h3 : (5 / 16 : ℝ) * 0.8 ≤ (1 + c ^ 2) ^ 2 / 4 + c ^ 2 := by nlinarith
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem gOrient_le (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : gOrient c ≤ 5 / 2 := by
  unfold gOrient
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hc0 : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
  have h4 : (1 + c ^ 2) ^ 2 ≤ 4 := by nlinarith
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

end GwPaper.Pm
