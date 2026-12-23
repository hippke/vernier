-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfTailPt
import GwExponent.Algebra.YfTailInt
import GwExponent.Algebra.YfKerInt

/-!
# Part Yf, package `YfTail`: restricting the kernel to the cube changes `B^{k/2} E_ε f` by little

Source: EXTENSION.md sect. D; Ye architect's correction 6 (restrict the synthesised kernel to `[-(T+1), T+1]ᵏ`; the
removed part is tiny in `L¹`).

Statement. `yf_tail`: for `B > 0`, `|t_j| ≤ T`, every `λ`:
`‖(√B)^k E_ε f^full(λ) - (√B)^k E_ε f_A(λ)‖ ≤ (∑_J ‖A_J‖) · k m₀^{k-1} m₂ / B²`
(`f^full = yfKer ε B t A`, `f_A = yfKerC ε B t A T`).

Plan.
1. `← mul_sub`, `norm_mul`, `norm_pow`, `Complex.norm_real`, `Real.norm_of_nonneg (Real.sqrt_nonneg B)`.
2. `yeExt ε f - yeExt ε g = ∫ (f x - g x) * yePhase λ (yeF ε x)`: unfold `yeExt`, `yeExtG`,
   `← integral_sub (yfKer_phase_integrable ..) (yfKerC_phase_integrable ..)`, `sub_mul`.
3. `norm_integral_le_integral_norm`, `norm_mul`, `norm_yePhase`, `mul_one`; then
   `integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (yf_major_integrable hB t A)
   (ae_of_all _ (yf_tail_pointwise ε B t ht A))` and `yf_major_integral hB t A`.
4. Constants: `√B^k * ((√B)⁻¹^k * c) = c` (`← mul_assoc`, `← mul_pow`, `mul_inv_cancel₀ (Real.sqrt_pos.2 hB).ne'`,
   `one_pow`, `one_mul`); `mul_le_mul_of_nonneg_left` with `√B^k ≥ 0`; `ring_nf`/`field_simp` to match
   `k * m₀^(k-1) * m₂ / B²`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_tail {k n : ℕ} (ε : Fin k → Bool) {B T : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (ht : ∀ j, |t j| ≤ T) (A : (Fin k → Fin n) → ℂ) (lam : ℝ × ℝ × ℝ) :
    ‖(Real.sqrt B : ℂ) ^ k * yeExt ε (yfKer ε B t A) lam -
        (Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B t A T) lam‖ ≤
      (∑ J, ‖A J‖) * (k * ytMom 0 ^ (k - 1) * ytMom 2 / B ^ 2) := by
  have hs : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
  -- difference of the two extensions is the integral of the difference times the phase
  have hdiff : yeExt ε (yfKer ε B t A) lam - yeExt ε (yfKerC ε B t A T) lam =
      ∫ x, (yfKer ε B t A x - yfKerC ε B t A T x) * yePhase lam (yeF ε x) := by
    unfold yeExt yeExtG
    rw [← integral_sub (yfKer_phase_integrable ε hB t A lam) (yfKerC_phase_integrable ε hB t A T lam)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [sub_mul]
  -- the integral is bounded by the integral of the major function
  have hint : ‖yeExt ε (yfKer ε B t A) lam - yeExt ε (yfKerC ε B t A T) lam‖ ≤
      (∑ J, ‖A J‖) * (k * ((Real.sqrt B)⁻¹ ^ k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2)))) := by
    rw [hdiff, ← yf_major_integral hB t A]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
      (yf_major_integrable hB t A) (ae_of_all _ fun x => ?_)
    simp only [norm_mul, norm_yePhase, mul_one]
    exact yf_tail_pointwise ε B t ht A x
  have hcancel : Real.sqrt B ^ k * (Real.sqrt B)⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  calc Real.sqrt B ^ k * ‖yeExt ε (yfKer ε B t A) lam - yeExt ε (yfKerC ε B t A T) lam‖
      ≤ Real.sqrt B ^ k * ((∑ J, ‖A J‖) *
          (k * ((Real.sqrt B)⁻¹ ^ k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2))))) :=
        mul_le_mul_of_nonneg_left hint (pow_nonneg hs.le _)
    _ = (∑ J, ‖A J‖) * (k * ytMom 0 ^ (k - 1) * ytMom 2 / B ^ 2) := by
        have : Real.sqrt B ^ k * ((∑ J, ‖A J‖) *
          (k * ((Real.sqrt B)⁻¹ ^ k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2))))) =
          (Real.sqrt B ^ k * (Real.sqrt B)⁻¹ ^ k) * ((∑ J, ‖A J‖) *
            (k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2)))) := by ring
        rw [this, hcancel, one_mul]
        ring

end GwExponent.Algebra
