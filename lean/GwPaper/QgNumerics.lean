-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Numeric leaves of the Qg schedules (package `QgNumerics`)

Statements (checked with mpmath at 50 digits):
* `1/2 - 1/(4√2) > 0.32` (value `0.32322…`): the per-trial success bound of the fixed schedule (the quantum-search notes, sect. 2);
* `0.68^26 < 5·10⁻⁵` (value `4.418…·10⁻⁵`): failure bound after the 26 trials of the quantum-search notes, sect. 2;
* `(6/5 - 1)⁻¹ = 5`, `(1 - (3/4)(6/5))⁻¹ = 10` (BBHT constants with `λ = 6/5`).

Proof plan.
1. `√2 > 1.4` (`Real.lt_sqrt`, `norm_num`), so `1/(4√2) < 1/5.6 < 0.18`; `norm_num`/`linarith`.
2. `norm_num` (exact rational arithmetic on `(68/100)^26`).
3. `norm_num`.
-/

namespace GwPaper.Qg

theorem fixed_trial_const : (0.32 : ℝ) < 1 / 2 - 1 / (4 * Real.sqrt 2) := by
  have h2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  have h3 : 1 / (4 * Real.sqrt 2) < (0.18 : ℝ) := by
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

theorem fixed_fail_26 : (0.68 : ℝ) ^ 26 < 5e-5 := by
  norm_num

theorem bbht_consts : ((6 / 5 : ℝ) - 1)⁻¹ = 5 ∧ (1 - (3 / 4 : ℝ) * (6 / 5))⁻¹ = 10 := by
  norm_num

end GwPaper.Qg
