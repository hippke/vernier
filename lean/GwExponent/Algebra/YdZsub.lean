-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdDefs

/-!
# Part Yd, package YdZsub: the substitution `h = H z` in the four-time kernel

Statements:
* `yd_K4_scale`: for `H > 0`, `ydK4 H Y Z (H z) = (√2/H²) · yeWint (yeS (H, Y, Z)) z` (pointwise, including the
  points where a factor vanishes: both sides are `0` there);
* `yd_zsub`: for `H > 0`, `H⁻¹ ∫ ydK4 H Y Z h dh = (√2/H²) · W(yeS (H, Y, Z))`.
Source: EXTENSION.md sect. C ("substituting `h = Hz`", "`[z³ + (1-z)³]/24 = 1/96 + (z-1/2)²/8`"); checked
numerically (`yd_check.py`, line "identities").

Proof plan:
* `yd_K4_scale`. Put `s = (Z - Y²/(2H))/H³` (`yeS (H, Y, Z)` unfolds to this: `simp only [yeS]`).
  1. `(H z)(H - H z)/(2H) = (H/2) · (z (1 - z))` (`field_simp; ring`), so
     `√|…| = √(H/2) * √|z(1-z)|` (`abs_mul`, `abs_of_pos`, `Real.sqrt_mul (by positivity)`).
  2. `Z - Y²/(2H) - ((Hz)³ + (H - Hz)³)/24 = H³ · (s - 1/96 - (z - 1/2)²/8)` (`field_simp; ring`), so
     `√|…| = √(H³) * √|s - 1/96 - (z-1/2)²/8|`.
  3. `√(H/2) * √(H³) = H² / √2` (`Real.sqrt_mul_self`, `Real.sqrt_div'`, or square both sides: both nonneg,
     `(√(H/2) √(H³))² = H⁴/2`). Then `1/((H²/√2) * A * B) = (√2/H²) * (1/(A * B))` by `field_simp` when `A B ≠ 0`
     and both sides `0` when `A * B = 0` (`by_cases`; `div_zero`, `mul_zero`; in Lean `1/0 = 0`).
     Write the left side as `1 / ((√(H/2) * √|z(1-z)|) * (√(H³) * √|…|))` and regroup with `mul_mul_mul_comm`.
* `yd_zsub`.
  1. Scaling: `∫⁻ h, k h = ofReal H * ∫⁻ z, k (H * z)` for `k h = ofReal (ydK4 H Y Z h)`: `lintegral_map` with
     `Real.map_volume_mul_left` (as `scale1`, `Footprint/TripleDensity.lean` line 329; here
     `∫⁻ z, k (H z) = ofReal H⁻¹ * ∫⁻ k`), measurability of `k` from `ENNReal.measurable_ofReal.comp (by unfold
     ydK4; fun_prop)`.
  2. `yd_K4_scale` under the integral, `ENNReal.ofReal_mul` (`√2/H² ≥ 0`), `lintegral_const_mul'`, and
     `yeW s = ∫⁻ z, ofReal (yeWint s z)` (`rfl`).
  3. Constants: `ofReal (1/H) * ofReal H = 1` (`← ENNReal.ofReal_mul`, `one_div_mul_cancel`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The product `√(H/2) √(H³)` is `H²/√2`. -/
private lemma yd_sqrt_prod (H : ℝ) (hH : 0 < H) :
    Real.sqrt (H / 2) * Real.sqrt (H ^ 3) = H ^ 2 / Real.sqrt 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have : H / 2 * H ^ 3 = (H ^ 2 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [this, Real.sqrt_sq (by positivity)]

/-- The kernel after `h = H z` is `√2 H⁻² yeWint s z`, `s = yeS (H, Y, Z)`. -/
theorem yd_K4_scale (H Y Z z : ℝ) (hH : 0 < H) :
    ydK4 H Y Z (H * z) = Real.sqrt 2 / H ^ 2 * yeWint (yeS (H, Y, Z)) z := by
  unfold ydK4 yeWint
  have hs : yeS (H, Y, Z) = (Z - Y ^ 2 / (2 * H)) / H ^ 3 := rfl
  rw [hs]
  have e1 : H * z * (H - H * z) / (2 * H) = H / 2 * (z * (1 - z)) := by
    field_simp
  have e2 : Z - Y ^ 2 / (2 * H) - ((H * z) ^ 3 + (H - H * z) ^ 3) / 24 =
      H ^ 3 * ((Z - Y ^ 2 / (2 * H)) / H ^ 3 - 1 / 96 - (z - 1 / 2) ^ 2 / 8) := by
    field_simp; ring
  rw [e1, e2, abs_mul (H / 2), abs_mul (H ^ 3), abs_of_pos (by positivity : 0 < H / 2),
    abs_of_pos (by positivity : 0 < H ^ 3),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have key : Real.sqrt (H / 2) * Real.sqrt |z * (1 - z)| *
      (Real.sqrt (H ^ 3) * Real.sqrt |(Z - Y ^ 2 / (2 * H)) / H ^ 3 - 1 / 96 - (z - 1 / 2) ^ 2 / 8|)
      = H ^ 2 / Real.sqrt 2 * (Real.sqrt |z * (1 - z)| *
        Real.sqrt |(Z - Y ^ 2 / (2 * H)) / H ^ 3 - 1 / 96 - (z - 1 / 2) ^ 2 / 8|) := by
    rw [← yd_sqrt_prod H hH]; ring
  rw [key]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  set P := Real.sqrt |z * (1 - z)| * Real.sqrt |(Z - Y ^ 2 / (2 * H)) / H ^ 3 - 1 / 96 - (z - 1 / 2) ^ 2 / 8|
  by_cases hP : P = 0
  · rw [hP]; simp
  · field_simp

/-- `H⁻¹ ∫ ydK4 H Y Z h dh = √2 H⁻² W(s)`. -/
theorem yd_zsub (H Y Z : ℝ) (hH : 0 < H) :
    ENNReal.ofReal (1 / H) * ∫⁻ h, ENNReal.ofReal (ydK4 H Y Z h) =
      ENNReal.ofReal (Real.sqrt 2 / H ^ 2) * yeW (yeS (H, Y, Z)) := by
  have hmeas : Measurable fun h : ℝ => ENNReal.ofReal (ydK4 H Y Z h) :=
    ENNReal.measurable_ofReal.comp (by unfold ydK4; fun_prop)
  -- scaling of Lebesgue measure: `∫ k (H z) dz = H⁻¹ ∫ k`
  have h := lintegral_map (μ := volume) (f := fun h : ℝ => ENNReal.ofReal (ydK4 H Y Z h))
    (g := fun m : ℝ => H * m) hmeas (measurable_const_mul H)
  rw [Real.map_volume_mul_left hH.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hH),
    smul_eq_mul] at h
  have h1 : ENNReal.ofReal (1 / H) * ∫⁻ h, ENNReal.ofReal (ydK4 H Y Z h) =
      ∫⁻ z, ENNReal.ofReal (ydK4 H Y Z (H * z)) := by
    rw [← h, one_div]
  rw [h1]
  simp_rw [yd_K4_scale H Y Z _ hH]
  have hc : 0 ≤ Real.sqrt 2 / H ^ 2 := by positivity
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end GwExponent.Algebra
