-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScEllDeriv

/-!
# Sc package `ScSTanBound`: `scSTanBound K λlo λhi t ≤ sTan λ t` on `[λlo, λhi]`

`sTan λ t = 2 ℓ'(t) t²/(t+2)`, `ℓ'(t) = scEllD λ t = e^{-λ/2} (λ/4) scSerFun 2 (λt/4)
≥ e^{-λhi/2} (λlo/4) scSerPart 2 K (λlo t/4)` (each factor nonneg and monotone in `λ` the right way).

Source: the S2 certificate verifier (`s_tan_lo = 2 e^{-λhi/2} I₂(z_lo) t/(t+2)`; equal to `2ℓ'(t)t²/(t+2)` since
`ℓ'(t) = e^{-μ} I₂(√(λt))/t`).

## Proof plan
`unfold sTan scSTanBound; rw [sc_deriv_ell]; unfold scEllD`; the factor `2t²/(t+2) ≥ 0`;
`mul_le_mul` three times with `Real.exp_le_exp.2 (by linarith)`, `λlo/4 ≤ λ/4`,
`sc_serPart_le_serFun 2 K` and `sc_serFun_mono 2` (`λlo t/4 ≤ λ t/4`), nonnegativity by `positivity`,
`sc_serPart_nonneg`, `sc_serFun_nonneg`.
-/

open Real

namespace GwPaper.Sg

theorem sc_sTanBound_le {K : ℕ} {lam lamLo lamHi t : ℝ} (hlo : 0 ≤ lamLo)
    (hlam : lam ∈ Set.Icc lamLo lamHi) (ht : 0 ≤ t) :
    scSTanBound K lamLo lamHi t ≤ sTan lam t := by
  have hlam0 : 0 ≤ lam := le_trans hlo hlam.1
  have ht2 : 0 < t + 2 := by linarith
  have hzlo : 0 ≤ lamLo * t / 4 := div_nonneg (mul_nonneg hlo ht) (by norm_num)
  have hzz : lamLo * t / 4 ≤ lam * t / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hlam.1 ht]
  have hexp : Real.exp (-lamHi / 2) ≤ Real.exp (-lam / 2) :=
    Real.exp_le_exp.2 (by linarith [hlam.2])
  have hq : lamLo / 4 ≤ lam / 4 := by linarith [hlam.1]
  have hA : Real.exp (-lamHi / 2) * (lamLo / 4) ≤ Real.exp (-lam / 2) * (lam / 4) :=
    mul_le_mul hexp hq (div_nonneg hlo (by norm_num)) (Real.exp_nonneg _)
  have hP : scSerPart 2 K (lamLo * t / 4) ≤ scSerFun 2 (lam * t / 4) :=
    (sc_serPart_le_serFun 2 K hzlo).trans (sc_serFun_mono 2 hzlo hzz)
  have hB : 0 ≤ Real.exp (-lam / 2) * (lam / 4) :=
    mul_nonneg (Real.exp_nonneg _) (by linarith)
  have key := mul_le_mul hA hP (sc_serPart_nonneg 2 K hzlo) hB
  have hfac : 0 ≤ 2 * t ^ 2 / (t + 2) := div_nonneg (by positivity) ht2.le
  unfold sTan scSTanBound
  rw [sc_deriv_ell]
  unfold scEllD
  refine le_trans (mul_le_mul_of_nonneg_left key hfac) (le_of_eq ?_)
  ring

end GwPaper.Sg
