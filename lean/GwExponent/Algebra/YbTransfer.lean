-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbDefs

/-!
# Yb: coordinates `Fin 3 → ℝ` versus `ℝ × ℝ × ℝ` (`YbTransfer`)

Mathematics. `ybE v = (v 0, v 1, v 2)` is a measure-preserving measurable equivalence, and for `t : Fin 3 → ℝ`,
`yeF ε t = ybE (ybG3 ε t)` (both are `(∑ εᵢtᵢ, ∑ εᵢtᵢ²/2, ∑ εᵢtᵢ³/6)`).

Proof plan.
`yb_ybE_apply` (about 5 lines): `simp [ybE, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow,
Fin.insertNthEquiv]`; then `rfl`/`exact ⟨rfl, rfl⟩` (template: `coord3_measurePreserving`,
`GwExponent/Footprint/TripleDensity.lean:128`).
`yb_ybE_mp` (about 15 lines): `measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0`
composed with `(MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)` (`MeasurePreserving.comp`); the
measure `Measure.pi fun j => volume` on `Fin 2 → ℝ` is `volume` (`volume_pi`, rfl); `ybE` is definitionally the
composite (`MeasurableEquiv.coe_trans`).
`yb_yeF_three` (about 15 lines): `rw [yb_ybE_apply]`, `simp only [yeF, ybG3, Fin.sum_univ_three, cubicp, Prod.smul_mk,
Prod.mk_add_mk, smul_eq_mul]`, `Prod.ext` / `simp`; `ring_nf`.
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- `ybE v = (v 0, v 1, v 2)`. -/
theorem yb_ybE_apply (v : Fin 3 → ℝ) : ybE v = (v 0, v 1, v 2) := by
  simp [ybE, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  rfl

/-- `ybE` is measure preserving. -/
theorem yb_ybE_mp : MeasurePreserving ybE volume volume := by
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)
  exact h3.comp h2

/-- For three times, `yeF ε t = ybE (ybG3 ε t)`. -/
theorem yb_yeF_three (ε : Fin 3 → Bool) (t : Fin 3 → ℝ) : yeF ε t = ybE (ybG3 ε t) := by
  rw [yb_ybE_apply]
  simp only [yeF, ybG3, Fin.sum_univ_three, cubicp, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  simp

end GwExponent.Algebra
