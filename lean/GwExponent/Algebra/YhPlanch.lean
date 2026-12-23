-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhCoords
import GwExponent.Algebra.YhDuality
import GwExponent.Algebra.YaMain

/-!
# Yh package: the `L²` bound of the extension operator in the coordinates `(s, H, v)`

Source: EXTENSION.md sect. C: "By Plancherel it takes `L²_s L²_{H,v}` to `L²`." Here: `‖yhExtD G‖₂² ≤ ‖G‖²_{L²(yhD)}`
(constant 1, since the Jacobian `H⁴ ≥ 1`).

Plan: `unfold yhExtD`; `ya_L2_of_density (volume.restrict yhD) yhMap yh_map_continuous.measurable 1 ENNReal.one_ne_top`
with `hdens φ hφ := by simpa [one_mul] using yh_coords_le φ hφ`; the right side `1 * ∫⁻ x, ‖G x‖ₑ ^ 2 ∂(volume.restrict yhD)`
is the set lintegral (`one_mul`). About 15 lines.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The coordinate map `yhMap` is continuous, hence measurable. -/
private lemma yhMap_meas : Measurable yhMap := yh_map_continuous.measurable

/-- Density bound for the pushforward of `volume.restrict yhD` under `yhMap`, with constant `1`:
the change of variables `yh_coords_le` (Jacobian `H⁴ ≥ 1`). -/
private lemma yh_dens_one (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (yhMap x) ∂(volume.restrict yhD) ≤ 1 * ∫⁻ y, φ y := by
  simpa [one_mul] using yh_coords_le φ hφ

/-- Plancherel-type `L²` bound for the extension operator along `yhMap` on `yhD`, constant `1`. -/
theorem yh_planch (G : ℝ × (ℝ × ℝ) → ℂ) (hG1 : Integrable G (volume.restrict yhD))
    (hG2 : MemLp G 2 (volume.restrict yhD)) :
    ∫⁻ lam, ‖yhExtD G lam‖ₑ ^ 2 ≤ ∫⁻ p in yhD, ‖G p‖ₑ ^ 2 := by
  have h := ya_L2_of_density (volume.restrict yhD) yhMap yhMap_meas 1 ENNReal.one_ne_top
    yh_dens_one G hG1 hG2
  unfold yhExtD
  simpa [one_mul] using h

end GwExponent.Algebra
