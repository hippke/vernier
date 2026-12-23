-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDefs

/-!
# Yh package: from the dual estimate on a level to an `L²` bound of the profile on that level

Pure `ℝ≥0∞` algebra (level-set replacement of the mixed-norm interpolation, EXTENSION.md sect. C). If `a ≤ u ≤ 4a` on `E`
and `(∫_E u)³ ≤ c · (4a) · |E|² · P` (the output of `yh_level_dual` with `Λ = 4a`), then `∫_E u² ≤ 64 c P`.

Plan (about 60 lines):
1. If `volume E = 0`: the left side is `0` (`Measure.restrict_eq_zero.mpr`, `lintegral_zero_measure`).
2. Lower bound: `a · |E| ≤ ∫_E u` (`setLIntegral_const` and `setLIntegral_mono` with `hlow`), hence
   `a³ |E|³ ≤ (∫_E u)³ ≤ 4 c a |E|² P` (`pow_le_pow_left`, `mul_pow`).
3. Cancel `a |E|²` (nonzero, finite: `ha0`, `ha`, `hE0`, `hEf`; `ENNReal.mul_le_mul_right`): `a² |E| ≤ 4 c P`.
4. Upper bound: `∫_E u² ≤ (4a)² |E| = 16 a² |E| ≤ 64 c P` (`setLIntegral_mono`, `hup`, `setLIntegral_const`, `pow_le_pow_left`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_level_bound (u : ℝ → ℝ≥0∞) (hu : Measurable u) (E : Set ℝ) (hE : MeasurableSet E)
    (hEf : volume E ≠ ⊤) (a : ℝ≥0∞) (ha0 : a ≠ 0) (ha : a ≠ ⊤) (hlow : ∀ s ∈ E, a ≤ u s)
    (hup : ∀ s ∈ E, u s ≤ 4 * a) (c P : ℝ≥0∞)
    (hdual : (∫⁻ s in E, u s) ^ 3 ≤ c * (4 * a) * volume E ^ 2 * P) :
    ∫⁻ s in E, u s ^ 2 ≤ 64 * c * P := by
  by_cases hE0 : volume E = 0
  · rw [Measure.restrict_eq_zero.mpr hE0, lintegral_zero_measure]
    exact zero_le
  -- lower bound: `a |E| ≤ ∫_E u`
  have hlow' : a * volume E ≤ ∫⁻ s in E, u s := by
    calc a * volume E = ∫⁻ _ in E, a := (setLIntegral_const E a).symm
      _ ≤ ∫⁻ s in E, u s := setLIntegral_mono' hE hlow
  -- cube of the lower bound, combined with the dual estimate
  have hcube : (a * volume E) ^ 3 ≤ c * (4 * a) * volume E ^ 2 * P :=
    le_trans (pow_le_pow_left₀ (by positivity) hlow' 3) hdual
  -- cancel `a |E|²` (nonzero and finite)
  have hK0 : a * volume E ^ 2 ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 2 hE0)
  have hKf : a * volume E ^ 2 ≠ ⊤ := ENNReal.mul_ne_top ha (ENNReal.pow_ne_top hEf)
  have key : a ^ 2 * volume E ≤ 4 * c * P := by
    have h1 : (a * volume E ^ 2) * (a ^ 2 * volume E) ≤ (a * volume E ^ 2) * (4 * c * P) := by
      calc (a * volume E ^ 2) * (a ^ 2 * volume E) = (a * volume E) ^ 3 := by ring
        _ ≤ c * (4 * a) * volume E ^ 2 * P := hcube
        _ = (a * volume E ^ 2) * (4 * c * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right hK0 hKf).mp h1
  -- upper bound: `∫_E u² ≤ (4a)² |E|`
  calc ∫⁻ s in E, u s ^ 2 ≤ ∫⁻ _ in E, (4 * a) ^ 2 :=
        setLIntegral_mono' hE (fun s hs => pow_le_pow_left₀ (by positivity) (hup s hs) 2)
    _ = (4 * a) ^ 2 * volume E := setLIntegral_const E _
    _ = 16 * (a ^ 2 * volume E) := by ring
    _ ≤ 16 * (4 * c * P) := by gcongr
    _ = 64 * c * P := by ring

end GwExponent.Algebra
