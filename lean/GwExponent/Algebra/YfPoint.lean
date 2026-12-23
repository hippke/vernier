-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfMainErr
import GwExponent.Algebra.YfTail

/-!
# Part Yf, package `YfPoint`: pointwise comparison of the sampled sum with `B^{k/2} E_ε f_A`

Source: EXTENSION.md sect. D; `YfMain` docstring (i)-(iii).

Statement. `yf_pointwise`: on `yeBox L` (`B > 0`, `4 L (1+T)² ≤ B`, `|t_j| ≤ T`):
`‖yeDisc ε t A λ‖ ≤ ‖(√B)^k E_ε f_A(λ)‖ + (∑_J ‖A_J‖) yfErrE k L T B`.

Plan. Put `D = yeDisc`, `F = (√B)^k E_ε f^full`, `M = (√B)^k E_ε f_A`. `D = M + (F - M) - (F - D)` (`ring`), so
`‖D‖ ≤ ‖M‖ + ‖F - M‖ + ‖F - D‖` (`norm_sub_le`, `norm_add_le`); `yf_tail ε hB t ht A lam` and
`yf_main_err ε t hL hB hB4 ht A hlam`; unfold `yfErrE`; `mul_add`; `linarith`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_pointwise {k n : ℕ} (ε : Fin k → Bool) {L T B : ℝ} (t : Fin n → ℝ) (hL : 0 ≤ L) (hB : 0 < B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (ht : ∀ j, |t j| ≤ T) (A : (Fin k → Fin n) → ℂ)
    {lam : ℝ × ℝ × ℝ} (hlam : lam ∈ yeBox L) :
    ‖yeDisc ε t A lam‖ ≤
      ‖(Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B t A T) lam‖ + (∑ J, ‖A J‖) * yfErrE k L T B := by
  -- Pure triangle inequality: `D = M + (F - M) - (F - D)` gives `‖D‖ ≤ ‖M‖ + ‖F - M‖ + ‖F - D‖`.
  have tri : ∀ D F M : ℂ, ‖D‖ ≤ ‖M‖ + ‖F - M‖ + ‖F - D‖ := by
    intro D F M
    have e : D = M + (F - M) - (F - D) := by ring
    calc ‖D‖ = ‖M + (F - M) - (F - D)‖ := by rw [← e]
      _ ≤ ‖M + (F - M)‖ + ‖F - D‖ := norm_sub_le _ _
      _ ≤ ‖M‖ + ‖F - M‖ + ‖F - D‖ := by linarith [norm_add_le M (F - M)]
  have hD := tri (yeDisc ε t A lam)
    ((Real.sqrt B : ℂ) ^ k * yeExt ε (yfKer ε B t A) lam)
    ((Real.sqrt B : ℂ) ^ k * yeExt ε (yfKerC ε B t A T) lam)
  -- Sampling error of the full kernel (`yf_main_err`) and truncation error (`yf_tail`).
  have h1 := yf_main_err ε t hL hB hB4 ht A hlam
  have h2 := yf_tail ε hB t ht A lam
  unfold yfErrE
  rw [mul_add]
  linarith

end GwExponent.Algebra
