-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgPhase

/-!
# Yg package: the pointwise footprint integrand and the amplitude algebra

Statements:
* `yg_amp_nonneg`: `0 ≤ ygAmp B D κ` for `D > 0`.
* `yg_amp_pow`: `ygAmp B D κ ^ 12 · B⁶ = κ⁶ D^{-12}` for `B > 0`, `D > 0`, `κ ≥ 0` (`c^{12} B⁶ = κ⁶ D^{-12}`).
* `yg_pointwise`: `ofReal(|Tm(s_λ,…,s_λ)|^{12/l}) = ofReal(ygAmp^{12}) · ‖∑_ε yeDisc ε t (ygCoef U Tm ε) λ‖ₑ^{12/l}` (`l ≥ 1`).
Source:, plan item 4. Difficulty: easy-medium.

Proof plan.
* `yg_amp_nonneg`: `div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD.le (Real.sqrt_nonneg _))`.
* `yg_amp_pow`: unfold `ygAmp`; `div_pow`, `mul_pow`; `Real.sqrt κ ^ 12 = κ ^ 6` and `Real.sqrt B ^ 12 = B ^ 6`
  (`show (12 : ℕ) = 2 * 6`, `pow_mul`, `Real.sq_sqrt`); `D ^ (-12 : ℝ) = (D ^ 12)⁻¹` (`Real.rpow_neg hD.le`,
  `Real.rpow_natCast`); `field_simp`.
* `yg_pointwise`: `c := ygAmp B D κ ≥ 0`, `S := ∑_ε yeDisc …`. `|x| = ‖(x : ℂ)‖` (`Complex.norm_real`, `Real.norm_eq_abs`),
  `yg_signal_expand`: `‖(x:ℂ)‖ = c ^ l · ‖S‖` (`norm_mul`, `norm_pow`, `Complex.norm_real`, `abs_of_nonneg`). Then
  `ENNReal.ofReal ((c ^ l * ‖S‖) ^ q) = ENNReal.ofReal (c ^ 12) * ‖S‖ₑ ^ q` with `q = 12 / l`:
  `Real.mul_rpow`, `← Real.rpow_natCast`, `← Real.rpow_mul hc`, `(l : ℝ) * (12 / l) = 12` (`field_simp`, `l ≠ 0`),
  `Real.rpow_natCast` back; `ENNReal.ofReal_mul`, `ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)`, `ofReal_norm_eq_enorm`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The amplitude is nonnegative. -/
theorem yg_amp_nonneg (B : ℝ) {D : ℝ} (κ : ℝ) (hD : 0 < D) : 0 ≤ ygAmp B D κ := by
  unfold ygAmp
  exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD.le (Real.sqrt_nonneg _))

/-- `(√x)^12 = x^6` for `x ≥ 0`. -/
private theorem yg_sqrt_pow_twelve {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 12 = x ^ 6 := by
  rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, Real.sq_sqrt hx]

/-- `c^{12} B⁶ = κ⁶ D^{-12}`. -/
theorem yg_amp_pow {B D κ : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ : 0 ≤ κ) :
    ygAmp B D κ ^ 12 * B ^ 6 = κ ^ 6 * D ^ (-12 : ℝ) := by
  unfold ygAmp
  rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hD.le, Real.rpow_natCast]
  rw [div_pow, mul_pow, yg_sqrt_pow_twelve hκ, yg_sqrt_pow_twelve hB.le]
  have hD12 : D ^ 12 ≠ 0 := pow_ne_zero _ hD.ne'
  have hB6 : B ^ 6 ≠ 0 := pow_ne_zero _ hB.ne'
  field_simp

/-- `((c^l))^{12/l} = c^{12}` for `c ≥ 0` and `l ≥ 1`. -/
private theorem yg_rpow_pow_div {c : ℝ} (hc : 0 ≤ c) {l : ℕ} (hl : 1 ≤ l) :
    (c ^ l) ^ ((12 : ℝ) / l) = c ^ 12 := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : (l : ℝ) * ((12 : ℝ) / l) = 12 := by field_simp
  rw [← Real.rpow_natCast c l, ← Real.rpow_mul hc, hprod, ← Real.rpow_natCast]
  norm_num

/-- The footprint integrand at one source as the amplitude power times the `q`-th power of a sum of sampled sums. -/
theorem yg_pointwise {n d l : ℕ} (hl : 1 ≤ l) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ) (t : Fin n → ℝ) {B D : ℝ} (κ : ℝ) (hD : 0 < D)
    (lam : ℝ × ℝ × ℝ) :
    ENNReal.ofReal (|Tm (fun _ => gwSignal U t B D κ lam)| ^ ((12 : ℝ) / l)) =
      ENNReal.ofReal (ygAmp B D κ ^ 12) *
        ‖∑ ε : Fin l → Bool, yeDisc ε t (ygCoef U Tm ε) lam‖ₑ ^ ((12 : ℝ) / l) := by
  have hc : 0 ≤ ygAmp B D κ := yg_amp_nonneg B κ hD
  have hx : |Tm (fun _ => gwSignal U t B D κ lam)| =
      ygAmp B D κ ^ l * ‖∑ ε : Fin l → Bool, yeDisc ε t (ygCoef U Tm ε) lam‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) (yg_signal_expand U Tm t B D κ lam)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow] at h
    rw [abs_of_nonneg hc] at h
    exact h
  have hq : (0 : ℝ) ≤ (12 : ℝ) / l := by positivity
  rw [hx, Real.mul_rpow (pow_nonneg hc _) (norm_nonneg _), yg_rpow_pow_div hc hl,
    ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq,
    ENNReal.ofReal_mul (pow_nonneg hc 12)]

end GwExponent.Algebra
