-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdArc

/-!
# Part Yd, package YdShell: coordinates on `ℝ³` and the planar shell integral (copy of `TripleDensity.lean`)

Statements: inner product and squared norm on `EuclideanSpace ℝ (Fin 3)` in coordinates, the coordinate map
`ℝ³ → ℝ × (ℝ × ℝ)` is measure preserving, and `∫_{ℝ²} K(|w|²/2) dw = 2π ∫_{s>0} K(s) ds`.
Source: `GwExponent/Footprint/TripleDensity.lean` lines 116-191 (private `inner3_coord`, `norm3_sq_coord`,
`coord3_measurePreserving`, `shell_integral`, all proved).

Proof plan: copy the proofs VERBATIM from lines 116-191, renaming `shell_image` to `yd_shell_image` (YdArc).
`yd_shell_integral` uses `lintegral_comp_polarCoord_symm`, `polarCoord_target`, `Measure.prod_restrict`,
`lintegral_prod`, `setLIntegral_const`, `Real.volume_Ioo` and `lintegral_image_eq_lintegral_abs_deriv_mul`
for `r ↦ r²/2` on `Ioi 0` (derivative `r`, injective on `Ioi 0`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- Coordinates of the inner product on `ℝ³` (Euclidean). -/
theorem yd_inner3_coord (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Squared norm on `ℝ³` in coordinates. -/
theorem yd_norm3_sq_coord (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The coordinate map `ℝ³ → ℝ × (ℝ × ℝ)` is measure preserving. -/
theorem yd_coord3_measurePreserving :
    MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) => (u.ofLp 0, (u.ofLp 1, u.ofLp 2)))
      volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) => u.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_finTwoArrow (volume : Measure ℝ))
  have h4 := h3.comp (h2.comp h1)
  convert h4 using 1
  funext u
  simp [Function.comp, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  exact ⟨rfl, rfl⟩

/-- The planar shell integral: `∫_{ℝ²} K(|w|²/2) dw = 2π ∫_{s>0} K(s) ds`. -/
theorem yd_shell_integral (K : ℝ → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ w : ℝ × ℝ, K ((w.1 ^ 2 + w.2 ^ 2) / 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi 0, K s := by
  have key := lintegral_comp_polarCoord_symm (fun w : ℝ × ℝ => K ((w.1 ^ 2 + w.2 ^ 2) / 2))
  have hsymm : ∀ p : ℝ × ℝ, ((p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2) / 2 = p.1 ^ 2 / 2 := by
    intro p
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        = p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one]
  have step : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
      K ((((polarCoord.symm p : ℝ × ℝ)).1 ^ 2 + ((polarCoord.symm p : ℝ × ℝ)).2 ^ 2) / 2) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * K (p.1 ^ 2 / 2) := by
    refine lintegral_congr fun p => ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [hsymm p]
  rw [← key, step, polarCoord_target, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * K (p.1 ^ 2 / 2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    apply Measurable.aemeasurable
    fun_prop
  rw [lintegral_prod _ hmeas]
  have inner : ∀ x : ℝ, ∫⁻ y in Ioo (-Real.pi) Real.pi, ENNReal.ofReal x * K (x ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal x * K (x ^ 2 / 2)) := by
    intro x
    rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    ring
  simp only [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hf' : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun r : ℝ => r ^ 2 / 2) x (Ioi 0) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).div_const 2).hasDerivWithinAt (s := Ioi 0)
    convert h using 1
    norm_num
  have hinj : Set.InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    simp only at hab
    have h2 : (a - b) * (a + b) = 0 := by linear_combination 2 * hab
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ))
    (f := fun r : ℝ => r ^ 2 / 2) (f' := fun r : ℝ => r) measurableSet_Ioi hf' hinj K
  rw [yd_shell_image] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [mem_Ioi] at hx
  rw [abs_of_pos hx]

end GwExponent.Algebra
