-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: monotonicity and sign of the block moment exponent `blm`

Proof plan.
* `lapl_nonneg`: case `lam ≤ 1`: square; case `lam > 1`: `min` of `lam²/4 ≥ 0` and
  `lam − log(8 lam/π)/2 ≥ 0` (`Real.log_le_sub_one_of_pos`: log x ≤ x − 1, so log(8lam/π)/2 ≤ (8lam/π − 1)/2 ≤ lam
  needs 8/π ≤ 3, false; use instead `Real.log_le_sub_one_of_pos` on `x = 8lam/(π e)`... simplest: `Real.add_one_le_exp`
  gives `8lam/π ≤ exp(2lam)` for lam ≥ 1 from `exp 2 ≥ 8/π` (Real.exp_one_gt_d9) and convexity, i.e.
  `Real.log_le_iff_le_exp`).
* `lapl_mono`: on `[0,1]` `lam²/4` is monotone; on `[1, ∞)` both arguments of `min` are monotone
  (`lam − log(8lam/π)/2` has derivative `1 − 1/(2lam) > 0`; or compare directly: for `1 ≤ a ≤ b`,
  `log(b/a) ≤ b/a − 1 ≤ 2(b − a)`); across `1`: `a²/4 ≤ 1/4 ≤ min(b²/4, b − log(8b/π)/2)` for `b ≥ 1`
  (second: `b − log(8b/π)/2 ≥ 1/4` for `b ≥ 1`, same estimate).
* `blm_nonneg`, `blm_mono`: unfold, `min` of monotone/nonnegative functions (`min_le_min`, `le_min`).
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

/-- For `b ≥ 1`: `log(8b/π) ≤ 2b − 1/2` (via `exp x ≥ 1 + x + x²/2` and `8/π < 2.55`). -/
private theorem tmblm_log_le {b : ℝ} (hb : 1 ≤ b) : Real.log (8 * b / π) ≤ 2 * b - 1 / 2 := by
  have hpos : 0 < 8 * b / π := div_pos (by linarith) Real.pi_pos
  rw [Real.log_le_iff_le_exp hpos]
  have hx : 0 ≤ 2 * b - 1 / 2 := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have h8 : 8 * b / π ≤ 2.55 * b := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b) (by linarith : (0 : ℝ) ≤ π - 3.14)]
  nlinarith [sq_nonneg (b - 0.3875)]

/-- For `b ≥ 1`: `b − log(8b/π)/2 ≥ 1/4`. -/
private theorem tmblm_log_sub {b : ℝ} (hb : 1 ≤ b) : 1 / 4 ≤ b - Real.log (8 * b / π) / 2 := by
  have := tmblm_log_le hb
  linarith

theorem lapl_nonneg (lam : ℝ) (hlam : 0 ≤ lam) : 0 ≤ lapl lam := by
  unfold lapl
  split_ifs with h
  · positivity
  · have h1 : 1 ≤ lam := (not_le.mp h).le
    exact le_min (by positivity) (by linarith [tmblm_log_sub h1])

theorem lapl_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : lapl a ≤ lapl b := by
  unfold lapl
  by_cases hb : b ≤ 1
  · have ha1 : a ≤ 1 := le_trans hab hb
    rw [if_pos ha1, if_pos hb]
    nlinarith
  · have hb1 : 1 ≤ b := (not_le.mp hb).le
    rw [if_neg hb]
    by_cases ha1 : a ≤ 1
    · rw [if_pos ha1]
      have hsq : a ^ 2 ≤ 1 := by nlinarith
      apply le_min
      · nlinarith
      · linarith [tmblm_log_sub hb1]
    · rw [if_neg ha1]
      have ha2 : 1 < a := not_le.mp ha1
      have hapos : 0 < a := by linarith
      have hbpos : 0 < b := by linarith
      have ha0 : a ≠ 0 := hapos.ne'
      apply le_min
      · exact le_trans (min_le_left (a ^ 2 / 4) (a - Real.log (8 * a / π) / 2)) (by nlinarith)
      · refine le_trans (min_le_right (a ^ 2 / 4) (a - Real.log (8 * a / π) / 2)) ?_
        have hpa : 0 < 8 * a / π := div_pos (by linarith) Real.pi_pos
        have hsplit : Real.log (8 * b / π) = Real.log (8 * a / π) + Real.log (b / a) := by
          rw [← Real.log_mul hpa.ne' (div_pos hbpos hapos).ne']
          congr 1
          field_simp
        have hr : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hbpos hapos)
        have h1 : b / a - 1 ≤ b - a := by
          rw [div_sub_one ha0, div_le_iff₀ hapos]
          nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha2.le)]
        linarith

theorem blm_nonneg (s lam : ℝ) (hs : 0 ≤ s) (hlam : 0 ≤ lam) : 0 ≤ blm s lam := by
  unfold blm
  have hq : 0 ≤ s * (1 + s) * lam / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hs (by linarith)) hlam) (by norm_num)
  split_ifs with h
  · exact le_min (mul_nonneg hs (lapl_nonneg lam hlam)) hq
  · exact hq

theorem blm_mono (s : ℝ) (hs : 0 ≤ s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : blm s a ≤ blm s b := by
  unfold blm
  have key : s * (1 + s) * a / 2 ≤ s * (1 + s) * b / 2 := by
    nlinarith [mul_nonneg (mul_nonneg hs (by linarith : (0 : ℝ) ≤ 1 + s)) (sub_nonneg.mpr hab)]
  split_ifs with h
  · exact min_le_min (mul_le_mul_of_nonneg_left (lapl_mono ha hab) hs) key
  · exact key

end GwPaper.Tm
