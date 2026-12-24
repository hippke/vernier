-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfGamma: the truncated gamma integrals `G_n = ∫_0^65 x^n e^{-x} dx`

`G_n = (65^{n+1} e^{-65} + G_{n+1})/(n+1)` (integration by parts), so `S_n = e^{65} G_n` satisfies
`S_n = (65^{n+1} + S_{n+1})/(n+1)`; top bounds `e^{-65} ∫_0^65 x^N ≤ G_N ≤ ∫_0^65 x^N = 65^{N+1}/(N+1)`, and
`e^{65} ≤ 3^65`.

## Plan
* `cfG_nonneg`: `intervalIntegral.integral_nonneg` (`x^n e^{-x} ≥ 0` on `[0,65]`).
* `cfSx_rec`: `intervalIntegral.integral_mul_deriv_eq_deriv_mul` with `u = x^{n+1}/(n+1)`, `v = -e^{-x}` (or
  `integral_deriv_mul_eq_sub`): `∫_0^65 x^n e^{-x} = [x^{n+1}/(n+1) e^{-x}]_0^65 + ∫ x^{n+1}/(n+1) e^{-x}`;
  then multiply by `e^{65}` (`Real.exp_neg`, `Real.exp_ne_zero`) and `field_simp; ring`.
* `cfSx_top`: `intervalIntegral.integral_mono_on` with `e^{-65} ≤ e^{-x} ≤ 1` on `[0,65]`,
  `integral_pow : ∫ x in a..b, x^n = (b^{n+1} - a^{n+1})/(n+1)`; `exp 65 ≤ 3^65` from `Real.exp_one_lt_d9`
  (`Real.exp_natCast_mul` / `← Real.exp_one_pow`: `exp 65 = (exp 1)^65 ≤ 3^65`, `pow_le_pow_left`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cfG_nonneg (n : ℕ) : 0 ≤ cfG n := by
  unfold cfG
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have := hx.1
  positivity

theorem cfSx_nonneg (n : ℕ) : 0 ≤ cfSx n := by
  unfold cfSx
  exact mul_nonneg (Real.exp_pos _).le (cfG_nonneg n)

private theorem cf_gamma_ibp (n : ℕ) :
    cfG n = ((65 : ℝ) ^ (n + 1) * Real.exp (-65) + cfG (n + 1)) / ((n : ℝ) + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 65)
    (u := fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (v := fun x : ℝ => -Real.exp (-x))
    (u' := fun x : ℝ => x ^ n) (v' := fun x : ℝ => Real.exp (-x))
    (fun x _ => by
      have := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
      convert this using 1
      push_cast
      field_simp)
    (fun x _ => by
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
      have := (Real.hasDerivAt_exp (-x)).comp x h1
      have := this.neg
      convert this using 1
      · ext y; simp
      · ring)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have e1 : ∫ x in (0 : ℝ)..65, (x ^ (n + 1) / ((n : ℝ) + 1)) * Real.exp (-x)
      = cfG (n + 1) / ((n : ℝ) + 1) := by
    unfold cfG
    rw [← intervalIntegral.integral_div]
    congr 1
    ext x
    ring
  have e2 : ∫ x in (0 : ℝ)..65, x ^ n * (-Real.exp (-x)) = -cfG n := by
    unfold cfG
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext x
    ring
  rw [e1, e2] at h
  field_simp at h ⊢
  simp at h
  linarith

theorem cfSx_rec (n : ℕ) : cfSx n = ((65 : ℝ) ^ (n + 1) + cfSx (n + 1)) / ((n : ℝ) + 1) := by
  unfold cfSx
  rw [cf_gamma_ibp n]
  have h65 : Real.exp 65 * Real.exp (-65) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp
  linear_combination (65 : ℝ) ^ (n + 1) * h65

private theorem cf_exp65_le : Real.exp 65 ≤ 3 ^ 65 := by
  have h : Real.exp 65 = (Real.exp 1) ^ 65 := by
    rw [← Real.exp_natCast_mul]; norm_num
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; linarith) 65

theorem cfSx_top (N : ℕ) :
    (65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1) ≤ cfSx N ∧ cfSx N ≤ 3 ^ 65 * (65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hI : ∫ x in (0 : ℝ)..65, x ^ N = (65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1) := by
    rw [integral_pow]; simp
  have hint1 : IntervalIntegrable (fun x : ℝ => x ^ N * Real.exp (-x)) MeasureTheory.volume 0 65 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint2 : IntervalIntegrable (fun x : ℝ => x ^ N) MeasureTheory.volume 0 65 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint3 : IntervalIntegrable (fun x : ℝ => x ^ N * Real.exp (-65)) MeasureTheory.volume 0 65 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hup : cfG N ≤ (65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1) := by
    rw [← hI]
    unfold cfG
    apply intervalIntegral.integral_mono_on (by norm_num) hint1 hint2
    intro x hx
    have h0 := hx.1
    have : Real.exp (-x) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    calc x ^ N * Real.exp (-x) ≤ x ^ N * 1 := by gcongr
      _ = x ^ N := by ring
  have hlo : Real.exp (-65) * ((65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) ≤ cfG N := by
    rw [← hI, ← intervalIntegral.integral_const_mul]
    unfold cfG
    apply intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop) hint1
    intro x hx
    have h0 := hx.1
    have h1 := hx.2
    have : Real.exp (-65) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have hp : 0 ≤ x ^ N := by positivity
    nlinarith
  have h65 : Real.exp 65 * Real.exp (-65) = 1 := by
    rw [← Real.exp_add]; simp
  have hE := cf_exp65_le
  have hEp := Real.exp_pos 65
  unfold cfSx
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hEp.le
    calc (65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)
        = Real.exp 65 * (Real.exp (-65) * ((65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1))) := by
          rw [← mul_assoc, h65, one_mul]
      _ ≤ _ := this
  · calc Real.exp 65 * cfG N ≤ Real.exp 65 * ((65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hup hEp.le
      _ ≤ 3 ^ 65 * ((65 : ℝ) ^ (N + 1) / ((N : ℝ) + 1)) := by
          gcongr
      _ = _ := by ring

end GwPaper.Cr
