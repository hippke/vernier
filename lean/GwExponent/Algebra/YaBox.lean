-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs

/-!
# Part Ya, package YaBox: the source box `[-L, L]³`

Statements: `yeBox L` is measurable; `volume (yeBox L) = (2L)³` for `L ≥ 0`; a pointwise bound `u ≤ c` integrates
to `∫⁻_{yeBox L} u ≤ (2L)³ c`. Source: `EXTENSION.md` sect. B2 (trivial bound on the source box).

Proof plans.
* `ya_measurableSet_yeBox` (2 lines): `measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)`.
* `ya_volume_yeBox` (about 10 lines): `unfold yeBox`; `rw [Measure.volume_eq_prod, Measure.prod_prod,
  Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]`; `L - -L = 2 * L` (`ring_nf`);
  `← ENNReal.ofReal_mul (by positivity)` twice and `ring_nf` (or `ENNReal.ofReal_pow` after `pow_three`).
* `ya_setLIntegral_le_yeBox` (4 lines): `(setLIntegral_mono' (ya_measurableSet_yeBox L) fun l _ => hu l).trans`;
  `rw [setLIntegral_const, ya_volume_yeBox L hL, mul_comm]`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The source box `[-L, L]³` is measurable (a product of closed intervals). -/
theorem ya_measurableSet_yeBox (L : ℝ) : MeasurableSet (yeBox L) := by
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

/-- The volume of the source box `[-L, L]³` is `(2L)³` for `L ≥ 0`. -/
theorem ya_volume_yeBox (L : ℝ) (hL : 0 ≤ L) : volume (yeBox L) = ENNReal.ofReal ((2 * L) ^ 3) := by
  unfold yeBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  have h2 : L - -L = 2 * L := by ring
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- A pointwise bound `u ≤ c` integrates over the source box to at most `(2L)³ c`. -/
theorem ya_setLIntegral_le_yeBox (L : ℝ) (hL : 0 ≤ L) (u : ℝ × ℝ × ℝ → ℝ≥0∞) (c : ℝ≥0∞)
    (hu : ∀ lam, u lam ≤ c) : ∫⁻ lam in yeBox L, u lam ≤ ENNReal.ofReal ((2 * L) ^ 3) * c := by
  refine (setLIntegral_mono' (ya_measurableSet_yeBox L) fun l _ => hu l).trans ?_
  rw [setLIntegral_const, ya_volume_yeBox L hL, mul_comm]

end GwExponent.Algebra
