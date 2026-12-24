-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaParseval

/-!
# Ca: Fourier coefficients of the even extension — cosine form and two integrations by parts

Checked numerically (30 digits, `T = 1`).

**Statements.**
* cosine form: `caCoef θ n = T⁻¹ ∫_{-T/2}^{T/2} E_θ(t) cos(π n (t + T/2)/T) dt`;
* for `n ≠ 0`, with `κ = (T/(π n))² / T`:
  `caCoef θ n = κ (cos(π n) E'_θ(T/2) - E'_θ(-T/2)) - κ ∫_{-T/2}^{T/2} E''_θ(t) cos(π n (t + T/2)/T) dt`.

**Plan.**
* `ca_coef_cos`: with `ca_caTri_eq` (CaParseval):
  `∫_0^{2T} G e^{-iπnx/T} = ∫_0^T f(x) (e^{-iπnx/T} + e^{iπnx/T}) dx` (second half reflected, `e^{-2π i n} = 1`),
  `= 2 ∫_0^T f cos` (`Complex.cos` as average of exponentials, `Complex.ofReal_cos`), `f(x) = E_θ(x - T/2)`, shift.
* `ca_hasDerivAt_caE`, `ca_hasDerivAt_caE1`: `HasDerivAt (caE θ) (caE1 θ t) t`, `HasDerivAt (caE1 θ) (caE2 θ t) t`
  (`HasDerivAt.cexp`, chain rule; polynomial derivative of `phase` is `caPhase1`, of `caPhase1` is `caPhase2`).
* `ca_coef_ibp`: `intervalIntegral.integral_mul_deriv_eq_deriv_mul` twice with `u = f`, `v' = cos(k(t+T/2))`,
  `v = sin(k(t+T/2))/k` (`k = πn/T ≠ 0`), then `u = f'`, `v' = sin`, `v = -cos/k`; boundary values
  `sin(0) = sin(πn) = 0`, `cos 0 = 1`. About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma caCoefIBP_phase (θ : Θ) (t : ℝ) : HasDerivAt (phase θ) (caPhase1 θ t) t := by
  unfold phase caPhase1
  have h1 : HasDerivAt (fun t : ℝ => θ 0 * t) (θ 0) t := by simpa using (hasDerivAt_id t).const_mul (θ 0)
  have h2 : HasDerivAt (fun t : ℝ => θ 1 * t ^ 2 / 2) (θ 1 * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (θ 1)).div_const 2
    convert this using 1
    simp; ring
  have h3 : HasDerivAt (fun t : ℝ => θ 2 * t ^ 3 / 6) (θ 2 * t ^ 2 / 2) t := by
    have := ((hasDerivAt_pow 3 t).const_mul (θ 2)).div_const 6
    convert this using 1
    simp; ring
  have := ((h1.add h2).add h3).const_mul (2 * π)
  convert this using 1

private lemma caCoefIBP_phase1 (θ : Θ) (t : ℝ) : HasDerivAt (caPhase1 θ) (caPhase2 θ t) t := by
  unfold caPhase1 caPhase2
  have h2 : HasDerivAt (fun t : ℝ => θ 1 * t) (θ 1) t := by simpa using (hasDerivAt_id t).const_mul (θ 1)
  have h3 : HasDerivAt (fun t : ℝ => θ 2 * t ^ 2 / 2) (θ 2 * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (θ 2)).div_const 2
    convert this using 1
    simp; ring
  have := (((hasDerivAt_const t (θ 0)).add h2).add h3).const_mul (2 * π)
  convert this using 1
  ring

theorem ca_hasDerivAt_caE (θ : Θ) (t : ℝ) : HasDerivAt (caE θ) (caE1 θ t) t := by
  have h0 : HasDerivAt (fun t : ℝ => -(Complex.I * (phase θ t : ℂ))) (-(Complex.I * (caPhase1 θ t : ℂ))) t :=
    ((caCoefIBP_phase θ t).ofReal_comp.const_mul Complex.I).neg
  have h := h0.cexp
  have e : caE θ = fun t => Complex.exp (-(Complex.I * (phase θ t : ℂ))) := rfl
  rw [e]
  exact h.congr_deriv (by unfold caE1 caE; ring)

theorem ca_hasDerivAt_caE1 (θ : Θ) (t : ℝ) : HasDerivAt (caE1 θ) (caE2 θ t) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(Complex.I * (caPhase1 θ t : ℂ))) (-(Complex.I * (caPhase2 θ t : ℂ))) t :=
    ((caCoefIBP_phase1 θ t).ofReal_comp.const_mul Complex.I).neg
  have h2 := h1.mul (ca_hasDerivAt_caE θ t)
  have e : caE1 θ = fun t => -(Complex.I * (caPhase1 θ t : ℂ)) * caE θ t := rfl
  rw [e]
  exact h2.congr_deriv (by unfold caE2 caE1; linear_combination ((caPhase1 θ t : ℂ) ^ 2 * caE θ t) * Complex.I_sq)

private lemma caCoefIBP_T : 0 < Tspan := by unfold Tspan; norm_num

private lemma caCoefIBP_contE (θ : Θ) : Continuous (caE θ) := by
  unfold caE phase; fun_prop

private lemma caCoefIBP_tri2 {x : ℝ} (h1 : Tspan ≤ x) (h2 : x ≤ 2 * Tspan) : caTri x = 2 * Tspan - x := by
  rw [ca_caTri_eq (by linarith [caCoefIBP_T]) h2]
  split_ifs with h
  · have : x = Tspan := le_antisymm h h1
    rw [this]; ring
  · rfl

theorem ca_coef_cos (θ : Θ) (n : ℤ) :
    caCoef θ n = (Tspan : ℂ)⁻¹ *
      ∫ t in (-(Tspan / 2))..(Tspan / 2), caE θ t * ((Real.cos (π * n * (t + Tspan / 2) / Tspan) : ℝ) : ℂ) := by
  have hT := caCoefIBP_T
  have hEc := caCoefIBP_contE θ
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => caGfun θ x * Complex.exp (-(Complex.I * ((π * n * x / Tspan : ℝ) : ℂ)))) volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    have := ca_caGfun_continuous θ
    fun_prop
  unfold caCoef
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 Tspan) (hint Tspan (2 * Tspan))]
  have h1 : ∫ x in (0:ℝ)..Tspan, caGfun θ x * Complex.exp (-(Complex.I * ((π * n * x / Tspan : ℝ) : ℂ)))
      = ∫ x in (0:ℝ)..Tspan, caE θ (x - Tspan / 2) * Complex.exp (-(Complex.I * ((π * n * x / Tspan : ℝ) : ℂ))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hT.le] at hx
    simp only [caGfun]
    rw [ca_caTri_eq hx.1 (by linarith [hx.2]), if_pos hx.2]
  have h2 : ∫ x in Tspan..(2 * Tspan), caGfun θ x * Complex.exp (-(Complex.I * ((π * n * x / Tspan : ℝ) : ℂ)))
      = ∫ x in Tspan..(2 * Tspan), (fun y => caE θ (y - Tspan / 2) * Complex.exp (-(Complex.I * ((π * n * (2 * Tspan - y) / Tspan : ℝ) : ℂ)))) (2 * Tspan - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only [caGfun]
    rw [caCoefIBP_tri2 hx.1 hx.2]
    congr 3; ring
  rw [h1, h2, intervalIntegral.integral_comp_sub_left (fun y => caE θ (y - Tspan / 2) * Complex.exp (-(Complex.I * ((π * n * (2 * Tspan - y) / Tspan : ℝ) : ℂ)))) (2 * Tspan)]
  have e1 : 2 * Tspan - 2 * Tspan = 0 := by ring
  have e2 : 2 * Tspan - Tspan = Tspan := by ring
  rw [e1, e2]
  have hper : ∀ y : ℝ, Complex.exp (-(Complex.I * ((π * n * (2 * Tspan - y) / Tspan : ℝ) : ℂ)))
      = Complex.exp (Complex.I * ((π * n * y / Tspan : ℝ) : ℂ)) := by
    intro y
    have : -(Complex.I * ((π * n * (2 * Tspan - y) / Tspan : ℝ) : ℂ))
        = Complex.I * ((π * n * y / Tspan : ℝ) : ℂ) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      have hT' : (Tspan : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hper]
  have hc1 : Continuous fun y : ℝ => caE θ (y - Tspan / 2) * Complex.exp (-(Complex.I * ((π * n * y / Tspan : ℝ) : ℂ))) := by
    have := hEc; fun_prop
  have hc2 : Continuous fun y : ℝ => caE θ (y - Tspan / 2) * Complex.exp (Complex.I * ((π * n * y / Tspan : ℝ) : ℂ)) := by
    have := hEc; fun_prop
  rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hsum : ∀ y : ℝ, caE θ (y - Tspan / 2) * Complex.exp (-(Complex.I * ((π * n * y / Tspan : ℝ) : ℂ)))
      + caE θ (y - Tspan / 2) * Complex.exp (Complex.I * ((π * n * y / Tspan : ℝ) : ℂ))
      = 2 * (caE θ (y - Tspan / 2) * ((Real.cos (π * n * y / Tspan) : ℝ) : ℂ)) := by
    intro y
    rw [← mul_add, Complex.ofReal_cos, Complex.cos]
    have e1 : Complex.exp (-(Complex.I * ((π * n * y / Tspan : ℝ) : ℂ))) = Complex.exp (-((π * n * y / Tspan : ℝ) : ℂ) * Complex.I) := by
      congr 1; ring
    have e2 : Complex.exp (Complex.I * ((π * n * y / Tspan : ℝ) : ℂ)) = Complex.exp (((π * n * y / Tspan : ℝ) : ℂ) * Complex.I) := by
      congr 1; ring
    rw [e1, e2]
    ring
  simp_rw [hsum]
  rw [intervalIntegral.integral_const_mul]
  have hshift := intervalIntegral.integral_comp_add_right (a := -(Tspan / 2)) (b := Tspan / 2)
    (fun y : ℝ => caE θ (y - Tspan / 2) * ((Real.cos (π * n * y / Tspan) : ℝ) : ℂ)) (Tspan / 2)
  have e3 : -(Tspan / 2) + Tspan / 2 = 0 := by ring
  have e4 : Tspan / 2 + Tspan / 2 = Tspan := by ring
  rw [e3, e4] at hshift
  rw [← hshift]
  have hT' : (Tspan : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have : ∀ t : ℝ, caE θ (t + Tspan / 2 - Tspan / 2) = caE θ t := fun t => by ring_nf
  simp only [this]
  push_cast
  field_simp

theorem ca_coef_ibp (θ : Θ) {n : ℤ} (hn : n ≠ 0) :
    caCoef θ n =
      (((Tspan / (π * n)) ^ 2 / Tspan : ℝ) : ℂ) *
          (((Real.cos (π * n) : ℝ) : ℂ) * caE1 θ (Tspan / 2) - caE1 θ (-(Tspan / 2))) -
        (((Tspan / (π * n)) ^ 2 / Tspan : ℝ) : ℂ) *
          ∫ t in (-(Tspan / 2))..(Tspan / 2), caE2 θ t * ((Real.cos (π * n * (t + Tspan / 2) / Tspan) : ℝ) : ℂ) := by
  have hT := caCoefIBP_T
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hk0 : π * n / Tspan ≠ 0 := by positivity
  set k : ℝ := π * n / Tspan with hk
  have hcos : ∀ t : ℝ, π * n * (t + Tspan / 2) / Tspan = k * (t + Tspan / 2) := fun t => by rw [hk]; ring
  simp_rw [hcos]
  rw [ca_coef_cos θ n]
  simp_rw [hcos]
  have hkT : k * (Tspan / 2 + Tspan / 2) = π * n := by rw [hk]; field_simp; ring
  have hk0' : k * (-(Tspan / 2) + Tspan / 2) = 0 := by ring
  -- antiderivatives
  have hs : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.sin (k * (t + Tspan / 2)) / k) (Real.cos (k * (t + Tspan / 2))) t := by
    intro t
    have := (((hasDerivAt_id' t).add_const (Tspan / 2)).const_mul k).sin.div_const k
    convert this using 1
    simp; field_simp
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -Real.cos (k * (t + Tspan / 2)) / k ^ 2) (Real.sin (k * (t + Tspan / 2)) / k) t := by
    intro t
    have := (((hasDerivAt_id' t).add_const (Tspan / 2)).const_mul k).cos.neg.div_const (k ^ 2)
    convert this using 1
    simp; field_simp
  have cE : Continuous (caE θ) := caCoefIBP_contE θ
  have cE1 : Continuous (caE1 θ) := by
    unfold caE1 caPhase1 caE phase; fun_prop
  have cE2 : Continuous (caE2 θ) := by
    unfold caE2 caPhase1 caPhase2 caE phase; fun_prop
  have ccos : Continuous fun t : ℝ => ((Real.cos (k * (t + Tspan / 2)) : ℝ) : ℂ) := by fun_prop
  have csin : Continuous fun t : ℝ => ((Real.sin (k * (t + Tspan / 2)) / k : ℝ) : ℂ) := by fun_prop
  have A := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -(Tspan / 2)) (b := Tspan / 2)
    (u := caE θ) (v := fun t : ℝ => ((Real.sin (k * (t + Tspan / 2)) / k : ℝ) : ℂ))
    (u' := caE1 θ) (v' := fun t : ℝ => ((Real.cos (k * (t + Tspan / 2)) : ℝ) : ℂ))
    (fun x _ => ca_hasDerivAt_caE θ x) (fun x _ => (hs x).ofReal_comp)
    (cE1.intervalIntegrable _ _) (ccos.intervalIntegrable _ _)
  have B := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -(Tspan / 2)) (b := Tspan / 2)
    (u := caE1 θ) (v := fun t : ℝ => ((-Real.cos (k * (t + Tspan / 2)) / k ^ 2 : ℝ) : ℂ))
    (u' := caE2 θ) (v' := fun t : ℝ => ((Real.sin (k * (t + Tspan / 2)) / k : ℝ) : ℂ))
    (fun x _ => ca_hasDerivAt_caE1 θ x) (fun x _ => (hc x).ofReal_comp)
    (cE2.intervalIntegrable _ _) (csin.intervalIntegrable _ _)
  have hsin : Real.sin (π * n) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi n
  simp only [hkT, hk0', Real.sin_zero, Real.cos_zero, zero_div, Complex.ofReal_zero, mul_zero, sub_zero, hsin] at A B
  have hI : ∫ x in (-(Tspan / 2))..(Tspan / 2), caE2 θ x * ((-Real.cos (k * (x + Tspan / 2)) / k ^ 2 : ℝ) : ℂ)
      = -(((1 / k ^ 2 : ℝ) : ℂ)) * ∫ x in (-(Tspan / 2))..(Tspan / 2), caE2 θ x * ((Real.cos (k * (x + Tspan / 2)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    push_cast
    ring
  rw [B, hI] at A
  rw [A]
  generalize (∫ x in (-(Tspan / 2))..(Tspan / 2), caE2 θ x * ((Real.cos (k * (x + Tspan / 2)) : ℝ) : ℂ)) = J
  have hκ : (Tspan / (π * n)) ^ 2 / Tspan = 1 / (k ^ 2 * Tspan) := by rw [hk]; field_simp
  rw [hκ]
  have hT' : (Tspan : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  push_cast
  field_simp
  ring


end GwPaper.Cr
