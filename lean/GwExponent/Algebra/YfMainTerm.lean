-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfL2
import GwExponent.Algebra.YfScale

/-!
# Part Yf, package `YfMainTerm`: the continuous hypothesis applied to the restricted synthesised kernel

Source: `YfMain` docstring (iv); EXTENSION.md sect. D ("the continuous estimate applies to the synthesised kernel").

Statement. `yf_main_term`: if the continuous estimate `hyp` (exactly the hypothesis of `yf_transfer`) holds, then for
lattice times `ytTimes t₀ B m` (`m` injective), `T ≥ 2`, `B > 0`:
`∫⁻_{yeBox L} ‖(√B)^k E_ε f_A‖ₑ^{12/k} ≤ ofReal (B⁶ · C 2^a (1 + log T)^a) · ofReal (yeFrob A)^{6/k}`,
`f_A = yfKerC ε B (ytTimes t₀ B m) A T`.

Plan.
1. `simp_rw [yf_enorm_scale hk1 hB]`; `lintegral_const_mul' _ _ ENNReal.ofReal_ne_top`.
2. `hyp (T + 1) (by linarith) f_A (yfKerC_integrable ε hB _ A T) (yfKerC_memLp ε hB t₀ m hm A T) (yfKerC_support ε B _ A T)`.
3. `(∫⁻ ‖f_A‖ₑ²)^{6/k} ≤ ofReal (yeFrob A)^{6/k}`: `ENNReal.rpow_le_rpow (yfKerC_l2 ε hB t₀ m hm A T) (by positivity)`.
4. `ofReal (C (1 + log (T+1))^a) ≤ ofReal (C 2^a (1 + log T)^a)`: `ENNReal.ofReal_le_ofReal`,
   `mul_le_mul_of_nonneg_left (yf_log_le hT a) hC`, `mul_assoc`.
5. Combine: `mul_le_mul'` (`gcongr`), `ENNReal.ofReal_mul (by positivity : 0 ≤ B ^ 6)`, `mul_assoc`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_main_term {k n : ℕ} (hk1 : 1 ≤ k) (ε : Fin k → Bool) {L C : ℝ} {a : ℕ} (hC : 0 ≤ C)
    (hyp : ∀ T' : ℝ, 2 ≤ T' → ∀ f : (Fin k → ℝ) → ℂ, Integrable f → MemLp f 2 →
        (∀ x, x ∉ yeCube k T' → f x = 0) →
        ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T') ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k))
    {T B : ℝ} (hT : 2 ≤ T) (hB : 0 < B) (t₀ : ℝ) (m : Fin n → ℤ) (hm : Function.Injective m)
    (A : (Fin k → Fin n) → ℂ) :
    ∫⁻ lam in yeBox L,
        ‖(Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B (ytTimes t₀ B m) A T) lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal (B ^ 6 * (C * 2 ^ a * (1 + Real.log T) ^ a)) *
        ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k) := by
  simp_rw [yf_enorm_scale hk1 hB]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := hyp (T + 1) (by linarith) (yfKerC ε B (ytTimes t₀ B m) A T)
    (yfKerC_integrable ε hB _ A T) (yfKerC_memLp ε hB t₀ m hm A T) (yfKerC_support ε B _ A T)
  have h2 : (∫⁻ x, ‖yfKerC ε B (ytTimes t₀ B m) A T x‖ₑ ^ 2) ^ ((6 : ℝ) / k) ≤
      ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k) :=
    ENNReal.rpow_le_rpow (yfKerC_l2 ε hB t₀ m hm A T) (by positivity)
  have h3 : ENNReal.ofReal (C * (1 + Real.log (T + 1)) ^ a) ≤
      ENNReal.ofReal (C * (2 ^ a * (1 + Real.log T) ^ a)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (yf_log_le hT a) hC)
  calc ENNReal.ofReal (B ^ 6) * ∫⁻ lam in yeBox L,
        ‖yeExt ε (yfKerC ε B (ytTimes t₀ B m) A T) lam‖ₑ ^ ((12 : ℝ) / k)
      ≤ ENNReal.ofReal (B ^ 6) * (ENNReal.ofReal (C * (2 ^ a * (1 + Real.log T) ^ a)) *
          ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k)) := by
        gcongr
        exact h1.trans (mul_le_mul' h3 h2)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc C]

end GwExponent.Algebra
