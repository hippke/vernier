-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmPhase

/-!
# PmAvgPoly: averages of monomials, linearity of `avg`, reference-time shift

Statements: `integral_sub_pow` (`∫_a^b (t-t0)^n = ((b-t0)^(n+1) - (a-t0)^(n+1))/(n+1)`), `avg_sub_pow`, `avg_add`,
`avg_const_mul`, `avg_const`, `avg_shift`, `metricOn_shift` (moving the reference time = shifting the interval).

Proof plan:
* `integral_sub_pow`: `intervalIntegral.integral_comp_sub_right (fun t => t ^ n)` turns it into `∫_{a-t0}^{b-t0} t^n`; then
  `integral_pow`; `field_simp`.
* `avg_sub_pow`: `unfold avg; rw [integral_sub_pow]; field_simp` (if `b = a` both sides are `0`: `div_zero`, `mul_zero`; split
  `by_cases hab : b - a = 0`).
* `avg_add`: `unfold avg; rw [intervalIntegral.integral_add h1 h2, add_div]`.
* `avg_const_mul`: `unfold avg; rw [intervalIntegral.integral_const_mul, mul_div_assoc]`.
* `avg_const`: `unfold avg; simp [intervalIntegral.integral_const]; field_simp [sub_ne_zero.mpr hab.symm]`.
* `avg_shift`: `unfold avg; rw [intervalIntegral.integral_comp_sub_right]`; the denominators agree: `(b - t0) - (a - t0) = b - a` (`ring_nf`).
* `metricOn_shift`: `ext i j; unfold metricOn covOn`; rewrite `phaseGrad s t0 i t = phaseGrad s 0 i (t - t0)` (`PmPhase.phaseGrad_shift`)
  under `avg` (`funext`) and use `avg_shift` three times.

Helper lemmas: `private` or prefix `pmAvg_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem integral_sub_pow (a b t0 : ℝ) (n : ℕ) :
    ∫ t in a..b, (t - t0) ^ n = ((b - t0) ^ (n + 1) - (a - t0) ^ (n + 1)) / ((n : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) t0 (a := a) (b := b)
  rw [h, integral_pow]

theorem avg_sub_pow (a b t0 : ℝ) (n : ℕ) :
    avg a b (fun t => (t - t0) ^ n) = ((b - t0) ^ (n + 1) - (a - t0) ^ (n + 1)) / (((n : ℝ) + 1) * (b - a)) := by
  unfold avg
  rw [integral_sub_pow, div_div]

theorem avg_add (a b : ℝ) (h₁ h₂ : ℝ → ℝ) (hi₁ : IntervalIntegrable h₁ volume a b)
    (hi₂ : IntervalIntegrable h₂ volume a b) :
    avg a b (fun t => h₁ t + h₂ t) = avg a b h₁ + avg a b h₂ := by
  unfold avg
  rw [intervalIntegral.integral_add hi₁ hi₂, add_div]

theorem avg_const_mul (a b r : ℝ) (h : ℝ → ℝ) : avg a b (fun t => r * h t) = r * avg a b h := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_const (a b r : ℝ) (hab : a ≠ b) : avg a b (fun _ => r) = r := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  unfold avg
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp

theorem avg_shift (a b t0 : ℝ) (h : ℝ → ℝ) : avg a b (fun t => h (t - t0)) = avg (a - t0) (b - t0) h := by
  unfold avg
  rw [intervalIntegral.integral_comp_sub_right h t0]
  congr 1
  ring

theorem metricOn_shift (s : ℕ) (t0 a b : ℝ) : metricOn s t0 a b = metricOn s 0 (a - t0) (b - t0) := by
  have hg : ∀ i : Fin (s + 1), phaseGrad s t0 i = fun t => phaseGrad s 0 i (t - t0) := fun i =>
    funext (fun t => phaseGrad_shift s t0 i t)
  have h1 : ∀ i j : Fin (s + 1), avg a b (fun t => phaseGrad s t0 i t * phaseGrad s t0 j t)
      = avg (a - t0) (b - t0) (fun t => phaseGrad s 0 i t * phaseGrad s 0 j t) := by
    intro i j
    rw [← avg_shift]
    congr 1
    funext t
    rw [phaseGrad_shift s t0 i t, phaseGrad_shift s t0 j t]
  have h0 : ∀ i : Fin (s + 1), avg a b (phaseGrad s t0 i) = avg (a - t0) (b - t0) (phaseGrad s 0 i) := by
    intro i
    rw [hg i, avg_shift]
  ext i j
  unfold metricOn covOn
  rw [h1 i j, h0 i, h0 j]

end GwPaper.Pm
