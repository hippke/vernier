-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfPointF
import GwExponent.Algebra.YfMainTerm
import GwExponent.Algebra.YfAssemble

/-!
# Part Yf, package `YfFinal`: assembly of `yf_transfer`

Source: `YfMain.lean` (frozen interface), EXTENSION.md sect. D.

Statement. `yf_transfer_pkg`: literally the statement of `yf_transfer` (`YfMain` is `exact yf_transfer_pkg ...`), with
`Cf = yfCf k L a = 2^{12/k-1} (2^a + 8 L³ yfC3(k)^{12/k})`.

Plan.
`
refine ⟨yfCf k L a, yfCf_nonneg k (by linarith) a, fun C hC hyp n t T B hreg A => ?_⟩
obtain ⟨hB1, hB, hB4⟩ := yf_regime_B hreg
obtain ⟨-, hT, -, -, t₀, m, hm, htm⟩ := id hreg
have htt : t = ytTimes t₀ B m := funext htm
have hX : 0 ≤ (1 + Real.log T) ^ a := pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ T)]) a
have hmain := yf_main_term hk1 ε hC hyp hT hB t₀ m hm A
rw [← htt] at hmain
refine (yf_assemble hk1 hk5 hL hB (yeFrob_nonneg A) (yfC3_nonneg k) (by positivity) (yeDisc ε t A)
  (fun lam => (Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B t A T) lam)
  (fun lam hlam => yf_pointwise_final hk5 ε hreg A hlam) hmain).trans ?_
gcongr   -- `ENNReal.ofReal_le_ofReal`, `mul_le_mul_of_nonneg_right (yf_cf_ge a (by linarith) hC hX) (by positivity)`, ring_nf
`
(`Mt = C * 2^a * (1 + log T)^a`; the final step is `2^{q-1}(Mt + 8L³c₃^q) B⁶ ≤ yfCf k L a (C (1+log T)^a + 1) B⁶`,
`yf_cf_ge` after `mul_assoc`/`mul_comm`.)
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_transfer_pkg (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (L : ℝ) (hL : 1 ≤ L) (a : ℕ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ C : ℝ, 0 ≤ C →
      (∀ T' : ℝ, 2 ≤ T' → ∀ f : (Fin k → ℝ) → ℂ, Integrable f → MemLp f 2 →
        (∀ x, x ∉ yeCube k T' → f x = 0) →
        ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T') ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k)) →
      ∀ (n : ℕ) (t : Fin n → ℝ) (T B : ℝ), yeRegime L T B t → ∀ A : (Fin k → Fin n) → ℂ,
        ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (Cf * (C * (1 + Real.log T) ^ a + 1) * B ^ 6) *
            ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k) := by
  refine ⟨yfCf k L a, yfCf_nonneg k (by linarith) a, fun C hC hyp n t T B hreg A => ?_⟩
  obtain ⟨hB1, hB, hB4⟩ := yf_regime_B hreg
  obtain ⟨hL, hT, -, -, t₀, m, hm, htm⟩ := id hreg
  have htt : t = ytTimes t₀ B m := funext htm
  have hX : 0 ≤ (1 + Real.log T) ^ a :=
    pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]) a
  have hmain := yf_main_term hk1 ε hC hyp hT hB t₀ m hm A
  rw [← htt] at hmain
  refine (yf_assemble hk1 hk5 hL hB (yeFrob_nonneg A) (yfC3_nonneg k)
    (mul_nonneg (mul_nonneg hC (by positivity)) hX) (yeDisc ε t A)
    (fun lam => (Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B t A T) lam)
    (fun lam hlam => yf_pointwise_final hk5 ε hreg A hlam) hmain).trans ?_
  have key := yf_cf_ge (k := k) a (L := L) (C := C) (X := (1 + Real.log T) ^ a) (by linarith) hC hX
  have hB6 : (0 : ℝ) ≤ B ^ 6 := by positivity
  have hreal : (2 : ℝ) ^ ((12 : ℝ) / k - 1) * (C * 2 ^ a * (1 + Real.log T) ^ a +
      8 * L ^ 3 * yfC3 k ^ ((12 : ℝ) / k)) * B ^ 6 ≤
      yfCf k L a * (C * (1 + Real.log T) ^ a + 1) * B ^ 6 := by
    linarith [mul_le_mul_of_nonneg_right key hB6]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal) (zero_le)

end GwExponent.Algebra
