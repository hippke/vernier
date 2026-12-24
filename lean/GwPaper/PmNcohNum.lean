-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmNcohNum: numeric leaf for `N_coh` at the paper's year conventions

`N_coh(T_obs = 365 d, τ = 330 Julian yr) = 4.117749...e22` (mpmath 50 digits, relative margins
1.8e-4 and 6.1e-5). The paper's `4.12e22` rounds it. Other year conventions give 4.126e22 (both 365 d), 4.135e22
(both Julian), 4.143e22: only the mixed convention of the code (`planner_shapes.YEAR = 365 d`, `REF_TAU_S = 330 · 365.25 d`)
reproduces 4.12e22 (report).

Proof plan: `π ∈ (3.141592, 3.141593)` (`Real.pi_gt_d6`, `Real.pi_lt_d6`), so `π³ ∈ (31.00625, 31.00628)`
(`pow_lt_pow_left`); `√105 ∈ [10.24695, 10.24696]` (`Real.le_sqrt`, `Real.sqrt_le'`, `norm_num` on squares); the remaining
factor is the rational number `R = (365·86400)⁶ · 5(1500³-20³) / (360 · 3 · (330·365.25·86400)³)`; then
`N = π³ R/√105` and both bounds follow from `div_le_div_iff₀`, `mul_le_mul` and `norm_num` (or `nlinarith` with the bracket facts).
Keep the numerals exact (`norm_num` evaluates the huge rationals exactly; no floating point).
-/

open Real

noncomputable section

namespace GwPaper.Pm

theorem Ncoh_value_bounds :
    4.117e22 ≤ π ^ 3 * (365 * 86400) ^ 6 / (360 * √105) *
        (5 * (1500 ^ 3 - 20 ^ 3) / (3 * (330 * (365.25 * 86400)) ^ 3)) ∧
      π ^ 3 * (365 * 86400) ^ 6 / (360 * √105) *
        (5 * (1500 ^ 3 - 20 ^ 3) / (3 * (330 * (365.25 * 86400)) ^ 3)) ≤ 4.118e22 := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A =
      (365 * 86400) ^ 6 / 360 * (5 * (1500 ^ 3 - 20 ^ 3) / (3 * (330 * (365.25 * 86400)) ^ 3)) := ⟨_, rfl⟩
  have hE : π ^ 3 * (365 * 86400) ^ 6 / (360 * √105) *
        (5 * (1500 ^ 3 - 20 ^ 3) / (3 * (330 * (365.25 * 86400)) ^ 3)) = A * (π ^ 3 / √105) := by
    rw [hAdef]; ring
  have hApos : 0 < A := by rw [hAdef]; norm_num
  have hpi1 : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi2 : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hx1 : (3.141592 : ℝ) ^ 3 ≤ π ^ 3 := by
    apply pow_le_pow_left₀ (by norm_num) hpi1.le
  have hx2 : π ^ 3 ≤ (3.141593 : ℝ) ^ 3 := by
    apply pow_le_pow_left₀ Real.pi_pos.le hpi2.le
  have hs0 : (0 : ℝ) ≤ √105 := Real.sqrt_nonneg _
  have hs2 : √105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  have hs1 : (10.24695 : ℝ) ≤ √105 := by nlinarith
  have hs3 : √105 ≤ (10.24696 : ℝ) := by nlinarith
  have ht1 : (3.141592 : ℝ) ^ 3 / 10.24696 ≤ π ^ 3 / √105 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs3 (by positivity : (0 : ℝ) ≤ (3.141592 : ℝ) ^ 3),
      mul_le_mul_of_nonneg_right hx1 (by norm_num : (0 : ℝ) ≤ 10.24696)]
  have ht2 : π ^ 3 / √105 ≤ (3.141593 : ℝ) ^ 3 / 10.24695 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ (3.141593 : ℝ) ^ 3),
      mul_le_mul_of_nonneg_right hx2 (by norm_num : (0 : ℝ) ≤ 10.24695)]
  rw [hE]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left ht1 hApos.le
    have h2 : (4.117e22 : ℝ) ≤ A * ((3.141592 : ℝ) ^ 3 / 10.24696) := by
      rw [hAdef]; norm_num
    linarith
  · have h1 := mul_le_mul_of_nonneg_left ht2 hApos.le
    have h2 : A * ((3.141593 : ℝ) ^ 3 / 10.24695) ≤ (4.118e22 : ℝ) := by
      rw [hAdef]; norm_num
    linarith

end GwPaper.Pm
