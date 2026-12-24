-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# Cb: elementary properties of the template correlation `γ`

`γ(0) = 1`, `‖γ(Δ)‖ ≤ 1`, `γ` continuous. Used for the field covariance at equal points
(`Rcov (gam 0) = I₄`), for the hypothesis `‖g‖ ≤ 1` of `cc_pair_cov_le`, and for measurability of
`(θ, θ') ↦ ‖γ(θ' - θ)‖^{2m}` in the overlap moments.

## Proof plan
* `cbTspan_pos : 0 < Tspan` by `norm_num [Tspan]`.
* `cbGam_zero`: `phase 0 t = 0` (`simp [phase]`), so the integrand is `exp 0 = 1`;
  `intervalIntegral.integral_const` gives `(T/2 - (-(T/2))) • 1 = T`; then `inv_mul_cancel₀` (as complex numbers,
  `(Tspan : ℂ) ≠ 0` from `cbTspan_pos`).
* `cbGam_norm_le`: `‖Complex.exp (I * x)‖ = 1` for real `x` (`Complex.norm_exp_ofReal_mul_I` after
  `mul_comm`); `intervalIntegral.norm_integral_le_of_norm_le_const` gives `‖∫‖ ≤ 1 * |T/2 - (-(T/2))| = T`;
  `norm_mul`, `norm_inv`, `Complex.norm_real`, and `T⁻¹ * T = 1`.
* `cbGam_continuous`: `continuous_const.mul` and
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` (joint continuity of
  `(Δ, t) ↦ exp(I * phase Δ t)`: `phase` is a polynomial in `Δ i` and `t`, `fun_prop`/`continuity`).
-/

open MeasureTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbTspan_pos : 0 < Tspan := by
  norm_num [Tspan]

theorem cbGam_zero : gam 0 = 1 := by
  have hT : (Tspan : ℂ) ≠ 0 := by
    exact_mod_cast cbTspan_pos.ne'
  have h0 : ∀ t : ℝ, Complex.exp (Complex.I * (phase 0 t : ℂ)) = 1 := by
    intro t
    simp [phase]
  unfold gam
  simp only [h0]
  rw [intervalIntegral.integral_const]
  have hlen : Tspan / 2 - -(Tspan / 2) = Tspan := by ring
  rw [hlen, Complex.real_smul, mul_one]
  exact inv_mul_cancel₀ hT

theorem cbGam_norm_le (Δ : Θ) : ‖gam Δ‖ ≤ 1 := by
  have hT := cbTspan_pos
  have hint : ‖∫ t in (-(Tspan / 2))..(Tspan / 2), Complex.exp (Complex.I * (phase Δ t : ℂ))‖
      ≤ 1 * |Tspan / 2 - -(Tspan / 2)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have habs : |Tspan / 2 - -(Tspan / 2)| = Tspan := by
    rw [abs_of_pos (by linarith)]
    ring
  rw [habs, one_mul] at hint
  unfold gam
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
  have h2 := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
  rwa [inv_mul_cancel₀ hT.ne'] at h2

theorem cbGam_continuous : Continuous gam := by
  have hph : Continuous (fun p : Θ × ℝ => phase p.1 p.2) := by
    unfold phase
    fun_prop
  have hjoint : Continuous (fun p : Θ × ℝ => Complex.exp (Complex.I * (phase p.1 p.2 : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hph))
  unfold gam
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _)

end GwPaper.Cr
