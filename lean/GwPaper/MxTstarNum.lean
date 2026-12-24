-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxTstarNum — numeric leaves for T_* and the step size (target 5)

**Statements.** `2.65 < 105/(4π²) < 2.67` (so `T_* = (105/(4π² w))^{1/3} ≈ (2.66/w)^{1/3}`; the paper's 2.5 comes
from the wrong `c₁ = 1/396`, which gives `99/(4π²) = 2.508`), and `1.33² < 35/(2π²) < 1.34²` (rms step of the
segment-mean frequency at `T_*` in bins of `1/T_*`: `√(2 w T_*³/3) = √(35/(2π²)) ≈ 1.332`, for every `w`).
mpmath (50 digits): 105/(4π²) = 2.659681, 35/(2π²) = 1.773121.

**Proof plan.** `Real.pi_gt_d6 : 3.141592 < π`, `Real.pi_lt_d6 : π < 3.141593`; then `π² ∈ (9.869600, 9.869607)`
(`pow_lt_pow_left`, `norm_num`), and `div_lt_div_of_pos_left` / `lt_div_iff₀` with `norm_num`.


-/

namespace GwPaper.Mx

open Real

theorem mx_tstar_const : (2.65 : ℝ) < 105 / (4 * π ^ 2) ∧ 105 / (4 * π ^ 2) < 2.67 := by
  have h1 : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have h2 : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hp0 : (0 : ℝ) < π := by linarith
  have hpl : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hpu : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hpos : (0 : ℝ) < 4 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

theorem mx_step_const : (1.33 : ℝ) ^ 2 < 35 / (2 * π ^ 2) ∧ 35 / (2 * π ^ 2) < (1.34 : ℝ) ^ 2 := by
  have h1 : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have h2 : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hp0 : (0 : ℝ) < π := by linarith
  have hpl : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hpu : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  have hpos : (0 : ℝ) < 2 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]
    norm_num
    linarith
  · rw [div_lt_iff₀ hpos]
    norm_num
    linarith

end GwPaper.Mx
