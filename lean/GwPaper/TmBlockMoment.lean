-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmBlockJensen
import GwPaper.TmBlockSecond
import GwPaper.TmBesselLaplace
import GwPaper.TmLyapunov

/-!
# Tm: the per-block moment bound E0[blockLR lam ^ (1+s)] ≤ exp(blm s lam)

Proof plan (about 80 lines). Unfold `blm`.
* Jensen part (every `s ≥ 0`): `integral_blockLR_rpow_le` with `p = 1 + s`: exponent `(1+s) s lam / 2`.
* For `s ≤ 1` also: `integral_rpow_le_sq_rpow` (h = blockLR lam, `integral_blockLR`, `integrable_blockLR`,
  square integrable from `integrable_blockLR_rpow` with p = 2 and `Real.rpow_natCast`) gives
  `≤ (∫ blockLR²)^s = circAvg lam ^ s` (`integral_blockLR_sq`), and
  `circAvg lam ^ s = exp(s log circAvg lam) ≤ exp(s lapl lam)` (`Real.rpow_def_of_pos`, `circAvg_pos`,
  `log_circAvg_le_lapl`, `Real.exp_le_exp`, `mul_le_mul_of_nonneg_left`).
* The minimum of two valid upper bounds is a valid upper bound (`le_min`, `Real.exp_le_exp`, `min` cases).
-/

open MeasureTheory
open scoped Real

noncomputable section

namespace GwPaper.Tm

theorem integral_blockLR_moment_le (lam s : ℝ) (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    ∫ g, blockLR lam g ^ (1 + s) ∂gauss2 ≤ Real.exp (blm s lam) := by
  have hJ : ∫ g, blockLR lam g ^ (1 + s) ∂gauss2 ≤ Real.exp (s * (1 + s) * lam / 2) := by
    have h := integral_blockLR_rpow_le lam (1 + s) hlam (by linarith)
    have e : (1 + s) * ((1 + s) - 1) * lam / 2 = s * (1 + s) * lam / 2 := by ring
    rw [e] at h
    exact h
  rw [blm]
  by_cases hs1 : s ≤ 1
  · rw [if_pos hs1]
    have hsq : Integrable (fun g => blockLR lam g ^ 2) gauss2 := by
      have e : ∀ g, blockLR lam g ^ (2 : ℝ) = blockLR lam g ^ 2 :=
        fun g => by exact_mod_cast Real.rpow_natCast (blockLR lam g) 2
      have h2 := integrable_blockLR_rpow lam 2 hlam (by norm_num)
      simpa only [e] using h2
    have hlyap := integral_rpow_le_sq_rpow gauss2 (blockLR lam) (continuous_blockLR lam).measurable
      (fun g => (blockLR_pos lam g).le) (integral_blockLR lam hlam) (integrable_blockLR lam hlam)
      hsq s hs hs1
    rw [integral_blockLR_sq lam hlam, Real.rpow_def_of_pos (circAvg_pos lam)] at hlyap
    have hL : ∫ g, blockLR lam g ^ (1 + s) ∂gauss2 ≤ Real.exp (s * lapl lam) :=
      hlyap.trans (Real.exp_le_exp.mpr
        (by nlinarith [mul_le_mul_of_nonneg_left (log_circAvg_le_lapl lam hlam) hs]))
    rcases le_total (s * lapl lam) (s * (1 + s) * lam / 2) with h | h
    · rw [min_eq_left h]; exact hL
    · rw [min_eq_right h]; exact hJ
  · rw [if_neg hs1]
    exact hJ

end GwPaper.Tm
