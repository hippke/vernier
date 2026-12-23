-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfPoint
import GwExponent.Algebra.YfCS
import GwExponent.Algebra.YfConstB
import GwExponent.Algebra.YfCount

/-!
# Part Yf, package `YfPointF`: the pointwise comparison in the regime, with the final constant

Source: EXTENSION.md sect. D; `YfMain` docstring (iii).

Statement. `yf_pointwise_final`: in the regime `yeRegime L T B t`, `k ≤ 5`, for `λ ∈ yeBox L`:
`‖yeDisc ε t A λ‖ ≤ ‖(√B)^k E_ε f_A(λ)‖ + √(yeFrob A) · ((√B)^k yfC3 k)`.

Plan. `obtain ⟨hB1, hB, hB4⟩ := yf_regime_B h`; `obtain ⟨hL, hT, hB8, ht, -⟩ := h` (keep a copy of `h`);
`(yf_pointwise ε t (by linarith) hB hB4 ht A hlam).trans`; `add_le_add_left`;
`(∑ ‖A J‖) yfErrE ≤ (√n)^k √F yfErrE` (`mul_le_mul_of_nonneg_right (yf_sum_norm_le A) (yfErrE_nonneg k hL (by linarith) hB8)`)
`= √F ((√n)^k yfErrE) ≤ √F (yfC3 (√B)^k)` (`yf_err_final hk5 hL (by linarith) hB8 (yf_card h)`,
`mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)`); `ring_nf`/`linarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_pointwise_final {k n : ℕ} (hk5 : k ≤ 5) (ε : Fin k → Bool) {L T B : ℝ} {t : Fin n → ℝ}
    (h : yeRegime L T B t) (A : (Fin k → Fin n) → ℂ) {lam : ℝ × ℝ × ℝ} (hlam : lam ∈ yeBox L) :
    ‖yeDisc ε t A lam‖ ≤
      ‖(Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B t A T) lam‖ +
        Real.sqrt (yeFrob A) * (Real.sqrt B ^ k * yfC3 k) := by
  -- Facts about the regime, taken before `h` is destructed.
  obtain ⟨hB1, hB0, hB4⟩ := yf_regime_B h
  have hn := yf_card h
  obtain ⟨hL, hT, hB8, ht, -⟩ := h
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  -- Pointwise bound with the relative error `yfErrE` (sampling and truncation).
  have hpt := yf_pointwise ε t hL0 hB0 hB4 ht A hlam
  -- Sum of the entry errors: `(∑ ‖A J‖) · yfErrE ≤ √F · ((√n)^k · yfErrE)`.
  have hsum := mul_le_mul_of_nonneg_right (yf_sum_norm_le A) (yfErrE_nonneg k hL (by linarith) hB8)
  -- Constant bound on `(√n)^k · yfErrE`.
  have herr := yf_err_final hk5 hL hT0 hB8 hn
  have hfin := mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg (yeFrob A))
  have e1 : (Real.sqrt n ^ k * Real.sqrt (yeFrob A)) * yfErrE k L T B =
      Real.sqrt (yeFrob A) * (Real.sqrt n ^ k * yfErrE k L T B) := by ring
  linarith [hpt, hsum, hfin, e1]

end GwExponent.Algebra
