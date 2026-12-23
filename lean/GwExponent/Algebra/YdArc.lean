-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdDefs

/-!
# Part Yd, package YdArc: one-dimensional integrals (copy of `Footprint/TripleDensity.lean`)

Statements: the FTC for nonnegative derivatives as a lintegral, the arcsine integral `∫_0^L dt/√(t(L-t)) = π`,
`∫_0^H dt/√t = 2√H`, and the image of `r ↦ r²/2` on `(0, ∞)`.
Source: `GwExponent/Footprint/TripleDensity.lean` (private lemmas `nonneg_ftc_lintegral`, `arcsine_lintegral`,
`inv_sqrt_lintegral`, `shell_image`, lines 31-113, all proved there).

Proof plan: copy the proofs VERBATIM from `TripleDensity.lean` lines 31-113 (same toolchain, same Mathlib):
* `yd_nonneg_ftc_lintegral`: lines 36-44 (`intervalIntegral.integrableOn_deriv_of_nonneg`,
  `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `ofReal_integral_eq_lintegral_ofReal`).
* `yd_arcsine_lintegral`: lines 49-85 with `nonneg_ftc_lintegral` renamed `yd_nonneg_ftc_lintegral`
  (antiderivative `2 arcsin √(t/L)`, `Real.hasDerivAt_arcsin`).
* `yd_inv_sqrt_lintegral`: lines 90-99 (antiderivative `2√t`).
* `yd_shell_image`: lines 103-113.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- A monotone-derivative fundamental theorem: the lintegral of a nonnegative derivative. -/
theorem yd_nonneg_ftc_lintegral {a b : ℝ} (hab : a ≤ b) {F f' : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f' x) = ENNReal.ofReal (F b - F a) := by
  have hint : IntegrableOn f' (Ioc a b) := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  have hII : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hint
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hII
  have hIoo : IntegrableOn f' (Ioo a b) := hint.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] f' :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => hpos x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hIoo hnn, ← h1,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- The arcsine integral: `∫_0^L dt / √(t (L - t)) = π`. -/
theorem yd_arcsine_lintegral {L : ℝ} (hL : 0 < L) :
    ∫⁻ t in Ioo 0 L, ENNReal.ofReal (1 / Real.sqrt (t * (L - t))) = ENNReal.ofReal Real.pi := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * Real.arcsin (Real.sqrt (t / L))) (Icc 0 L) :=
    (Continuous.continuousOn (by fun_prop))
  have hderiv : ∀ x ∈ Ioo 0 L, HasDerivAt (fun t : ℝ => 2 * Real.arcsin (Real.sqrt (t / L)))
      (1 / Real.sqrt (x * (L - x))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxL : x < L := hx.2
    have ha_pos : 0 < Real.sqrt (x / L) := Real.sqrt_pos.2 (div_pos hx0 hL)
    have ha2 : Real.sqrt (x / L) ^ 2 = x / L := Real.sq_sqrt (div_nonneg hx0.le hL.le)
    have ha_lt : Real.sqrt (x / L) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hL]; exact hxL
    have hs_pos : 0 < Real.sqrt (1 - Real.sqrt (x / L) ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith)
    have hs2 : Real.sqrt (1 - Real.sqrt (x / L) ^ 2) ^ 2 = 1 - Real.sqrt (x / L) ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    have hd1 : HasDerivAt (fun t : ℝ => t / L) (1 / L) x := by
      simpa using (hasDerivAt_id x).div_const L
    have hd2 : HasDerivAt (fun t : ℝ => Real.sqrt (t / L))
        ((1 / L) / (2 * Real.sqrt (x / L))) x := hd1.sqrt (div_pos hx0 hL).ne'
    have hd3 := (Real.hasDerivAt_arcsin (x := Real.sqrt (x / L)) (by linarith) (by linarith)).comp x hd2
    have hd4 : HasDerivAt (fun t : ℝ => 2 * Real.arcsin (Real.sqrt (t / L)))
        (2 * (1 / Real.sqrt (1 - Real.sqrt (x / L) ^ 2) * ((1 / L) / (2 * Real.sqrt (x / L))))) x :=
      hd3.const_mul 2
    convert hd4 using 1
    have hprod : Real.sqrt (x * (L - x)) = L * Real.sqrt (x / L) * Real.sqrt (1 - Real.sqrt (x / L) ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hL.le ha_pos.le) (Real.sqrt_nonneg _))]
      congr 1
      rw [mul_pow, mul_pow, hs2, ha2]
      field_simp
    rw [hprod]
    field_simp
  have hpos : ∀ x ∈ Ioo 0 L, 0 ≤ 1 / Real.sqrt (x * (L - x)) := fun x _ => by positivity
  have h := yd_nonneg_ftc_lintegral hL.le hcont hderiv hpos
  rw [h]
  congr 1
  simp [div_self hL.ne', Real.arcsin_one]
  ring

/-- `∫_0^H dt / √t = 2 √H`. -/
theorem yd_inv_sqrt_lintegral {H : ℝ} (hH : 0 < H) :
    ∫⁻ t in Ioo 0 H, ENNReal.ofReal (1 / Real.sqrt t) = ENNReal.ofReal (2 * Real.sqrt H) := by
  have h := yd_nonneg_ftc_lintegral hH.le (F := fun t => 2 * Real.sqrt t)
    (f' := fun t => 1 / Real.sqrt t) (Real.continuous_sqrt.const_mul 2).continuousOn
    (fun x hx => by
      have := (Real.hasDerivAt_sqrt (ne_of_gt hx.1)).const_mul 2
      convert this using 1
      have : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
      field_simp)
    (fun x hx => by have : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1; positivity)
  rw [h]
  simp

/-- The image of `r ↦ r²/2` on `(0, ∞)` is `(0, ∞)`. -/
theorem yd_shell_image : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp only [mem_Ioi] at hr ⊢
    positivity
  · intro hy
    simp only [mem_Ioi] at hy
    refine ⟨Real.sqrt (2 * y), Real.sqrt_pos.2 (by linarith), ?_⟩
    simp only
    rw [Real.sq_sqrt (by linarith)]
    ring

end GwExponent.Algebra
