-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): volume bound from the change of variables formula

Difficulty: medium.

Statement: if `s ⊆ ℝ³` is measurable, `f` has derivative `f' x` within `s` at every `x ∈ s`, `f` is
injective on `s`, `J0 ≤ |det f' x|` on `s` and `f '' s ⊆ K`, then `ofReal J0 · vol s ≤ vol K`.

Plan: `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hs hf' hinj` gives
`∫⁻ x in s, ofReal |det f' x| = vol (f '' s)`. Lower bound the integrand by the constant
`ofReal J0` (`MeasureTheory.setLIntegral_mono` or `lintegral_mono_ae` with
`ae_restrict_of_forall_mem hs`, `ENNReal.ofReal_le_ofReal`), `MeasureTheory.setLIntegral_const`
(`∫⁻ x in s, c = c * vol s`), and `measure_mono hK`. Here `volume` on `Fin 3 → ℝ` is an additive
Haar measure (instance `MeasureTheory.Measure.IsAddHaarMeasure` for `volume` on the pi type is
found automatically).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem volume_le_of_det_ge {s K : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {J0 : ℝ} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hinj : Set.InjOn f s)
    (hJ : ∀ x ∈ s, J0 ≤ |(f' x).det|) (hK : f '' s ⊆ K) :
    ENNReal.ofReal J0 * volume s ≤ volume K := by
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (Fin 3 → ℝ)) hs hf' hinj
  calc ENNReal.ofReal J0 * volume s
      = ∫⁻ _ in s, ENNReal.ofReal J0 ∂volume := (setLIntegral_const s _).symm
    _ ≤ ∫⁻ x in s, ENNReal.ofReal |(f' x).det| ∂volume :=
        setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (hJ x hx))
    _ = volume (f '' s) := h1
    _ ≤ volume K := measure_mono hK

end GwExponent.Algebra
