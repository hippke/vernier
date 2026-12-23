-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaMain

/-!
# Yc package `YcHolder`: Hölder between the `L²` and `L⁴` bounds

Statement `yc_holder_bound`: if `∫|G|² ≤ D₁ A` and `∫|G|⁴ ≤ D₂ A²`, `0 ≤ θ ≤ 1`, `1/q = (1-θ)/2 + θ/4`, then
`∫|G|^q ≤ D₁^{(1-θ)q/2} D₂^{θq/4} A^{q/2}` (all in `ℝ≥0∞`, no finiteness needed).

Source: architect plan step 3 (`‖E f_Q‖_q ≤ ‖E f_Q‖₂^{1-θ} ‖E f_Q‖₄^θ`).

Proof plan:
1. `q > 0`: from `hq`, `1/q ≥ 1/4 > 0` (`one_div_pos`); so all exponents `(1-θ)q/2`, `θq/4`, `q/2` are `≥ 0`.
2. `ya_holder_two_four ρ G hG q θ hθ0 hθ1 hq`: `∫|G|^q ≤ (∫|G|²)^{(1-θ)q/2} (∫|G|⁴)^{θq/4}`.
3. Monotonicity (`ENNReal.rpow_le_rpow` with nonnegative exponents, `mul_le_mul'`):
   `≤ (D₁ A)^{(1-θ)q/2} (D₂ A²)^{θq/4}`.
4. `ENNReal.mul_rpow_of_nonneg` on both factors; `(A^2)^{θq/4} = A^{θq/2}` (`← ENNReal.rpow_natCast`,
   `← ENNReal.rpow_mul`, `ring_nf` on the exponent); `A^{(1-θ)q/2} A^{θq/2} = A^{q/2}` (`← ENNReal.rpow_add_of_nonneg`,
   exponent identity by `ring`). Rearrange with `mul_comm`, `mul_assoc`, `mul_left_comm` (`ring_nf` may not work in
   `ℝ≥0∞` with rpow; use `calc` with explicit `rw`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_holder_bound {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) (G : Z → ℂ) (hG : AEMeasurable G ρ)
    (q θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq : 1 / q = (1 - θ) / 2 + θ / 4) (A D₁ D₂ : ℝ≥0∞)
    (h2 : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ρ ≤ D₁ * A) (h4 : ∫⁻ z, ‖G z‖ₑ ^ (4 : ℝ) ∂ρ ≤ D₂ * A ^ 2) :
    ∫⁻ z, ‖G z‖ₑ ^ q ∂ρ ≤ D₁ ^ ((1 - θ) * q / 2) * D₂ ^ (θ * q / 4) * A ^ (q / 2) := by
  -- Step 0: positivity of `q` and of the exponents.
  have h1 : 0 < 1 / q := by rw [hq]; linarith
  have hq0 : 0 < q := one_div_pos.mp h1
  have ha : 0 ≤ (1 - θ) * q / 2 :=
    div_nonneg (mul_nonneg (by linarith) hq0.le) (by norm_num)
  have hb : 0 ≤ θ * q / 4 := div_nonneg (mul_nonneg hθ0 hq0.le) (by norm_num)
  -- Step 1: the interpolation inequality of `ya_holder_two_four`.
  -- Step 2: monotonicity in the `L²` and `L⁴` moments.
  -- Step 3: distribute the powers and merge the powers of `A`.
  have hA2 : A ^ 2 = A ^ (2 : ℝ) := by
    rw [← ENNReal.rpow_natCast]; norm_num
  have hAb : (A ^ (2 : ℝ)) ^ (θ * q / 4) = A ^ (2 * (θ * q / 4)) := by
    rw [← ENNReal.rpow_mul]
  have hsum : A ^ ((1 - θ) * q / 2) * A ^ (2 * (θ * q / 4)) = A ^ (q / 2) := by
    rw [← ENNReal.rpow_add_of_nonneg (x := A) _ _ ha (mul_nonneg (by norm_num) hb)]
    congr 1
    ring
  calc ∫⁻ z, ‖G z‖ₑ ^ q ∂ρ
      ≤ (∫⁻ z, ‖G z‖ₑ ^ (2 : ℝ) ∂ρ) ^ ((1 - θ) * q / 2) *
          (∫⁻ z, ‖G z‖ₑ ^ (4 : ℝ) ∂ρ) ^ (θ * q / 4) :=
        ya_holder_two_four ρ G hG q θ hθ0 hθ1 hq
    _ ≤ (D₁ * A) ^ ((1 - θ) * q / 2) * (D₂ * A ^ 2) ^ (θ * q / 4) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h2 ha) (ENNReal.rpow_le_rpow h4 hb)
    _ = D₁ ^ ((1 - θ) * q / 2) * D₂ ^ (θ * q / 4) * A ^ (q / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb, hA2, hAb,
          ← hsum]
        ring

end GwExponent.Algebra
