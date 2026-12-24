-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.NvMain

/-!
# Tf package `TfLeafSize` (numeric leaves: size and stage-0 tail at the TAIL thresholds)

Second design: tails at the guarded thresholds `xt_k = x_k (1 - 15/10^7)` (`cert.THRESH_GUARD_CERT`) and the rounded-up
bank count `NB_1 = 3717134201 · 10^15`. Values (mpmath 50 digits):
`chiSf 1 (xt_1) = 2.5554766584874e-27`, `NB_1 · chiSf 1 (xt_1) = 0.0094990496871 ≤ 1/100` (the row's size 0.009499049687);
`chiSf 17 (xt_0) = 6.65201507081646e-6 ≤ 6.6521e-6` (margin 8.5e-11; the row's `lean_inputs` tail 6.6520150708e-6).

Proof plan (~30 lines each): Nv toolkit (`GwPaper.NvMain`: `nv_le` with `NvExpr` built by `chiSfE`, `eval_chiSfE`;
precision `p = 128` for the first (`e^{-65.4}`), `p = 96` for the second (relative margin 1.3e-5)), as in
`NvDemo.demo_union_size`. By hand alternatively: `chiSf 1 x = e^{-x/2}(1 + x/2)` (unfold `GwQ1.chiSf`, `GwQ1.tailPoly`,
`Finset.sum_range_succ`) and upper bounds of `e^{-y} = 1/e^{y}` from Taylor lower bounds of `e^{y}`.
-/

namespace GwPaper.Ct

open GwPaper.Nv NvExpr

theorem tf_size_leaf :
    ((3717134201 * 10 ^ 15 : ℕ) : ℝ) * GwQ1.chiSf 1 (13085554122172692 / 10 ^ 14 * (1 - 15 / 10 ^ 7)) ≤ 1 / 100 := by
  have hx : (13085554122172692 / 10 ^ 14 * (1 - 15 / 10 ^ 7) : ℝ)
      = (((13085554122172692 : ℤ) * (10 ^ 7 - 15) : ℤ) : ℝ) / ((10 ^ 21 : ℕ) : ℝ) := by
    push_cast; ring
  have h := nv_le (p := 128) (e := chiSfE 1 (.rat ((13085554122172692 : ℤ) * (10 ^ 7 - 15)) (10 ^ 21)))
    (n := 26) (d := 10 ^ 28) (by decide +kernel)
  rw [nv_eval_chiSfE] at h
  simp only [NvExpr.eval] at h
  rw [hx]
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ ((3717134201 * 10 ^ 15 : ℕ) : ℝ))
  norm_num at h2 ⊢
  linarith

theorem tf_tail0_leaf : GwQ1.chiSf 17 (85471065 / 10 ^ 6 * (1 - 15 / 10 ^ 7)) ≤ 66521 / 10 ^ 10 := by
  have hx : (85471065 / 10 ^ 6 * (1 - 15 / 10 ^ 7) : ℝ)
      = (((85471065 : ℤ) * (10 ^ 7 - 15) : ℤ) : ℝ) / ((10 ^ 13 : ℕ) : ℝ) := by
    push_cast; ring
  have h := nv_le (p := 96) (e := chiSfE 17 (.rat ((85471065 : ℤ) * (10 ^ 7 - 15)) (10 ^ 13)))
    (n := 66521) (d := 10 ^ 10) (by decide +kernel)
  rw [nv_eval_chiSfE] at h
  simp only [NvExpr.eval] at h
  rw [hx]
  norm_num at h ⊢
  exact h

end GwPaper.Ct
