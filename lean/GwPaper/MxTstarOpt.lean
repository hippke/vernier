-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# MxTstarOpt — maximiser of T (1 - A T³) (target 5)

**Statement.** For `A > 0` and `T_* > 0` with `T_*³ = 1/(4A)`: for every `T > 0`,
`T (1 - A T³) ≤ T_* (1 - A T_*³)`, strictly if `T ≠ T_*`; and `1 - A T_*³ = 3/4`.

**Proof plan.** `A = 1/(4 T_*³)`. `T_*(1 - A T_*³) - T(1 - A T³) = (T - T_*)² (T² + 2 T T_* + 3 T_*²)/(4 T_*³)`
(`field_simp`, `ring`), nonnegative, and positive if `T ≠ T_*` (`sq_pos_of_ne_zero`/`pow_pos`, `positivity`).
`1 - A T_*³ = 1 - 1/4` (`field_simp`).


-/

namespace GwPaper.Mx

theorem mx_tstar_max {A Ts : ℝ} (hA : 0 < A) (hTs : 0 < Ts) (h : Ts ^ 3 = 1 / (4 * A)) {T : ℝ}
    (hT : 0 < T) :
    T * (1 - A * T ^ 3) ≤ Ts * (1 - A * Ts ^ 3) ∧
      (T ≠ Ts → T * (1 - A * T ^ 3) < Ts * (1 - A * Ts ^ 3)) := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hA' : A = 1 / (4 * Ts ^ 3) := by
    rw [h]
    field_simp
  have hpos3 : 0 < 4 * Ts ^ 3 := by
    have := pow_pos hTs 3
    linarith
  have hq : 0 < T ^ 2 + 2 * T * Ts + 3 * Ts ^ 2 := by
    have h1 := mul_pos hT hTs
    have h2 := pow_pos hT 2
    have h3 := pow_pos hTs 2
    nlinarith
  have key : Ts * (1 - A * Ts ^ 3) - T * (1 - A * T ^ 3)
      = (T - Ts) ^ 2 * (T ^ 2 + 2 * T * Ts + 3 * Ts ^ 2) / (4 * Ts ^ 3) := by
    rw [hA']
    field_simp
    ring
  have hnn : 0 ≤ (T - Ts) ^ 2 * (T ^ 2 + 2 * T * Ts + 3 * Ts ^ 2) / (4 * Ts ^ 3) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hq.le) hpos3.le
  refine ⟨by linarith, fun hne => ?_⟩
  have hsq : 0 < (T - Ts) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  have hpos : 0 < (T - Ts) ^ 2 * (T ^ 2 + 2 * T * Ts + 3 * Ts ^ 2) / (4 * Ts ^ 3) :=
    div_pos (mul_pos hsq hq) hpos3
  linarith

theorem mx_tstar_kept {A Ts : ℝ} (hA : 0 < A) (h : Ts ^ 3 = 1 / (4 * A)) : 1 - A * Ts ^ 3 = 3 / 4 := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  rw [h]
  field_simp
  norm_num

end GwPaper.Mx
