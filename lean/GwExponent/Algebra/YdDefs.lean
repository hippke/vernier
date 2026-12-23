-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Yd: shared definitions (no sorry)

Designer Yd (r54_arch, 2026-12-23).
Interface (frozen by the Ye architect): `YdMain.lean`. Shared group definitions: `YeDefs.lean`.

Surface part (copy of `Footprint/TripleDensity.lean`, whose helpers are private):
* `ydKap t = 1/√t` on `t > 0`, `0` otherwise (`kap` there); `ydIota` = indicator of `h > 0` (`iota` there).

Four-time part (`yd_four_density`):
* `ydPt h₁ v₁ h₂ v₂ = (v₁ + h₁/2, v₁ - h₁/2, v₂ + h₂/2, v₂ - h₂/2)` (pair coordinates, Jacobian 1);
* `ydK4 H Y Z h = 1/(√|a| √|Z - Y²/(2H) - c|)`, `a = h(H-h)/(2H)`, `c = (h³ + (H-h)³)/24`: the density in `Z` left
  after the `u`-integral at fixed `(H, h, Y)` (value `0` where a factor vanishes, by `1/0 = 0`).

Weight part (`yd_W_L2`), with `c = s - 1/96` and `a = 1/32`:
* `ydF v = 1/(√v √|v - 1/32|)`, `ydG w = 1/√|w|`, `ydWv c = ∫_{v>0} ydF(v) ydG(c - v) dv`; `yd_W_sub`:
  `yeW s = ydWv (s - 1/96)` (substitution `z = 1/2 + t`, `v = t²/8`; the constant is exactly `1`);
* `ydLoc c` (local pointwise bound, `|c| ≤ 2`) and `ydTail c` (tail pointwise bound, `|c| ≥ 2`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The kernel `t ↦ 1/√t` on `t > 0`, extended by zero (copy of `kap` in `Footprint/TripleDensity.lean`). -/
noncomputable def ydKap (t : ℝ) : ℝ≥0∞ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.sqrt t)⁻¹) t

/-- The indicator of `h > 0` (copy of `iota` in `Footprint/TripleDensity.lean`). -/
noncomputable def ydIota (h : ℝ) : ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator (fun _ => 1) h

/-- Pair coordinates `(h₁, v₁, h₂, v₂) ↦ (v₁ + h₁/2, v₁ - h₁/2, v₂ + h₂/2, v₂ - h₂/2)`. -/
noncomputable def ydPt (h1 v1 h2 v2 : ℝ) : Fin 4 → ℝ :=
  ![v1 + h1 / 2, v1 - h1 / 2, v2 + h2 / 2, v2 - h2 / 2]

/-- The kernel `1/(√|h(H-h)/(2H)| √|Z - Y²/(2H) - (h³ + (H-h)³)/24|)` of the four-time density. -/
noncomputable def ydK4 (H Y Z h : ℝ) : ℝ :=
  1 / (Real.sqrt |h * (H - h) / (2 * H)| *
    Real.sqrt |Z - Y ^ 2 / (2 * H) - (h ^ 3 + (H - h) ^ 3) / 24|)

/-- `F(v) = 1/(√v √|v - 1/32|)` (used for `v > 0`). -/
noncomputable def ydF (v : ℝ) : ℝ := 1 / (Real.sqrt v * Real.sqrt |v - 1 / 32|)

/-- `G(w) = 1/√|w|`. -/
noncomputable def ydG (w : ℝ) : ℝ := 1 / Real.sqrt |w|

/-- The weight in the variable `c = s - 1/96`: `∫_{v>0} F(v) G(c - v) dv`. -/
noncomputable def ydWv (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (ydF v) * ENNReal.ofReal (ydG (c - v))

/-- The local pointwise bound of `ydWv` (`|c| ≤ 2`, `c ≠ 0, 1/32`). -/
noncomputable def ydLoc (c : ℝ) : ℝ :=
  100 + 24 * Real.log (1 + 8 / |c|) + 24 * Real.log (1 + 8 / |c - 1 / 32|)

/-- The tail pointwise bound of `ydWv` (`|c| ≥ 2`). -/
noncomputable def ydTail (c : ℝ) : ℝ := 100 * (1 + Real.log |c|) / Real.sqrt |c|

end GwExponent.Algebra
