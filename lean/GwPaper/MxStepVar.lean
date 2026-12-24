-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxStepVar — variance constant of the step between adjacent segment-mean frequencies (target 5)

**Statement.** `∫₀¹∫₀¹ (1 - |s - u|) ds du = 2/3`. For a Brownian frequency `W` with diffusion `w`, the
difference of the mean frequencies of two adjacent segments of length `T` is `(1/T)∫₀ᵀ (W(T+s) - W(s)) ds`, whose
integrand has covariance `w (T - |s-u|)`; by scaling its variance is `(2/3) w T` (used with `MxFubiniSq` in
`MxMain`, kernel `stepK`).

**Proof plan.** Inner integral for `u ∈ [0,1]`: `∫₀¹ (1 - |s-u|) ds = 1 - (u² + (1-u)²)/2`: split at `s = u`
(`intervalIntegral.integral_add_adjacent_intervals`; `abs_of_nonpos`/`abs_of_nonneg` on each piece,
`integral_congr` on `uIcc`, polynomial integrals). Outer: `∫₀¹ (1 - (u² + (1-u)²)/2) du = 1 - 1/3 = 2/3`.


-/

noncomputable section

namespace GwPaper.Mx

theorem mx_stepK_inner {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ s in (0 : ℝ)..1, stepK s u = 1 - (u ^ 2 + (1 - u) ^ 2) / 2 := by
  unfold stepK
  have hc : Continuous fun s : ℝ => 1 - |s - u| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := u)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ s in (0:ℝ)..u, (1 - |s - u|) = ∫ s in (0:ℝ)..u, (1 - u + s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu0] at hs
    simp only
    rw [abs_of_nonpos (by linarith [hs.2])]
    ring
  have h2 : ∫ s in u..(1:ℝ), (1 - |s - u|) = ∫ s in u..(1:ℝ), (1 + u - s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hu1] at hs
    simp only
    rw [abs_of_nonneg (by linarith [hs.1])]
    ring
  have e1 : ∫ s in (0:ℝ)..u, (1 - u + s) = (1 - u) * u + u ^ 2 / 2 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun _ : ℝ => 1 - u).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => s).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have e2 : ∫ s in u..(1:ℝ), (1 + u - s) = (1 + u) * (1 - u) - (1 - u ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun _ : ℝ => 1 + u).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => s).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [h1, h2, e1, e2]
  ring

theorem mx_stepK_int : ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, stepK s u = 2 / 3 := by
  have h : ∀ u ∈ Set.uIcc (0:ℝ) 1,
      ∫ s in (0 : ℝ)..1, stepK s u = 1 / 2 + u - u ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [mx_stepK_inner hu.1 hu.2]
    ring
  rw [intervalIntegral.integral_congr h]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun u : ℝ => 1 / 2 + u).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => u ^ 2).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun _ : ℝ => (1 / 2 : ℝ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => u).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, integral_id, integral_pow, smul_eq_mul]
  norm_num

end GwPaper.Mx
