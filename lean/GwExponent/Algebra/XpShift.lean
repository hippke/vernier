-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: translating the product Gaussian (package `XpShift`)

* `xp_map_add_stdPi`: `N(0, I).map (· + m) = N(m, I)`.
  Plan: `y + m = fun k => y k + m k` (`Pi.add_apply`), so the map is coordinatewise:
  `Measure.pi_map_pi` (Constructions/Pi.lean, needs `AEMeasurable` of `(· + m k)`: `by fun_prop`) and
  `gaussianReal_map_add_const` (`(gaussianReal μ v).map (· + y) = gaussianReal (μ + y) v`), `zero_add`.
  Unfold `xpStdPi`, `xpShiftPi`.
* `xp_integral_add_stdPi`: `∫ G (y + m) dN(0, I) = ∫ G dN(m, I)`.
  Plan: `← xp_map_add_stdPi`, `integral_map` (the translation is measurable; `G` measurable gives
  `AEStronglyMeasurable`).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem xp_map_add_stdPi {K : Type*} [Fintype K] (m : K → ℝ) :
    (xpStdPi K).map (fun y => y + m) = xpShiftPi m := by
  have h : (fun y : K → ℝ => y + m) = fun y k => y k + m k := by
    funext y k; simp
  unfold xpStdPi xpShiftPi
  rw [h]
  have := Measure.pi_map_pi (μ := fun _ : K => gaussianReal 0 1) (f := fun k (x : ℝ) => x + m k)
    (fun k => by fun_prop)
  rw [this]
  congr 1
  funext k
  rw [gaussianReal_map_add_const, zero_add]

theorem xp_integral_add_stdPi {K : Type*} [Fintype K] (m : K → ℝ) (G : (K → ℝ) → ℝ)
    (hG : Measurable G) :
    ∫ y, G (y + m) ∂(xpStdPi K) = ∫ y, G y ∂(xpShiftPi m) := by
  rw [← xp_map_add_stdPi m, integral_map (by fun_prop) hG.aestronglyMeasurable]

end GwExponent.Algebra
