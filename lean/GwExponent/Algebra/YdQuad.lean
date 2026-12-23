-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdDefs

/-!
# Part Yd, package YdQuad: the image of `du` under `u ↦ a u² + c`

Statements:
* `yd_quad_pos`: for `a > 0`, `∫ ψ(a u² + c) du = ∫_{w>0} ψ(w + c) / (√a √w) dw` (equality);
* `yd_quad`: for `a ≠ 0`, `∫ ψ(a u² + c) du ≤ ∫ ψ(Z) / (√|a| √|Z - c|) dZ`.
Source: EXTENSION.md sect. C, "Integrating the square root singularity". Also used (with `a = 1/8`, `c = 0`) for
the substitution `v = t²/8` in YdWsub.

Proof plan:
* `yd_quad_pos`.
  1. Even split: `∫⁻ u, f u = ∫⁻ u in Ioi 0, f u + ∫⁻ u in Ioi 0, f (-u)` for `f u = ψ (a * u ^ 2 + c)`:
     `← lintegral_add_compl _ measurableSet_Ioi` (`Ioi 0` and its complement `Iic 0`), then for the `Iic 0` part
     `lintegral_neg_eq_self`-type reflection (`Measure.IsNegInvariant volume`; with the indicator of `Iic 0`,
     `(-u) ∈ Iic 0 ↔ u ∈ Ici 0`) and `Ioi_ae_eq_Ici` / `setLIntegral_congr` to pass from `Ici 0` to `Ioi 0`.
     Since `f (-u) = f u`, `∫⁻ u, f u = 2 * ∫⁻ u in Ioi 0, f u`.
  2. Substitution on `Ioi 0`: `lintegral_image_eq_lintegral_abs_deriv_mul` (`Mathlib/MeasureTheory/Function/
     JacobianOneDim.lean:47`) with `f u = a * u ^ 2`, `f' u = 2 * a * u` (`hasDerivAt_pow`, `.const_mul`),
     injective on `Ioi 0` (as `hinj` in `shell_integral`, `TripleDensity.lean` line 177), image `Ioi 0`
     (as `shell_image`: preimage point `√(w/a)`), and test function `K w = ψ (w + c) * ofReal (1 / (2 * √a * √w))`.
     For `u > 0`: `ofReal |2 a u| * ofReal (1 / (2 √a √(a u²))) = 1` since `√(a u²) = √a * u`
     (`Real.sqrt_mul`, `Real.sqrt_sq`, `Real.mul_self_sqrt`). Hence
     `∫⁻ u in Ioi 0, ψ (a u² + c) = ∫⁻ w in Ioi 0, ψ (w + c) * ofReal (1 / (2 √a √w))`.
  3. `2 * ofReal (x / 2) = ofReal x` (`ENNReal.ofReal_mul`, `two_mul`, `ENNReal.ofReal_add`); pull the `2` inside
     with `lintegral_const_mul'`.
* `yd_quad`.
  Case `0 < a`: `yd_quad_pos`, then `setLIntegral_le_lintegral` after rewriting `√w = √|w|` on `Ioi 0`
  (`setLIntegral_congr_fun`, `abs_of_pos`), `|a| = a`; finally the translation `Z = w + c`:
  `lintegral_add_right_eq_self (fun Z => ψ Z * ofReal (1/(√|a| * √|Z - c|))) c` (`w + c - c = w`).
  Case `a < 0`: `a * u ^ 2 + c = c - (|a| * u ^ 2 + 0)`; apply `yd_quad_pos |a| 0` to `ψ' w = ψ (c - w)`
  (`hψ.comp (measurable_const.sub measurable_id)`), bound the set integral by the full one as above, and use
  `lintegral_sub_left_eq_self (fun Z => ψ Z * ofReal (1/(√|a| * √|c - Z|))) c` (`c - (c - w) = w`) and
  `abs_sub_comm`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

namespace YdQuadAux

/-- Substitution `w = a u²` on `(0, ∞)`: `∫_{u>0} ψ(a u² + c) du = ∫_{w>0} ψ(w + c) / (2 √a √w) dw`. -/
theorem half_subst (a c : ℝ) (ha : 0 < a) (ψ : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi 0, ψ (a * u ^ 2 + c) =
      ∫⁻ w in Ioi 0, ψ (w + c) * ENNReal.ofReal (1 / (2 * (Real.sqrt a * Real.sqrt w))) := by
  have himg : (fun u : ℝ => a * u ^ 2) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      simp only [mem_Ioi] at hr ⊢
      positivity
    · intro hy
      simp only [mem_Ioi] at hy
      refine ⟨Real.sqrt (y / a), Real.sqrt_pos.2 (div_pos hy ha), ?_⟩
      simp only
      rw [Real.sq_sqrt (div_pos hy ha).le]
      field_simp
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun u : ℝ => a * u ^ 2) (2 * a * x) (Ioi 0) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).const_mul a).hasDerivWithinAt (s := Ioi 0)
    convert this using 1
    push_cast; ring
  have hinj : InjOn (fun u : ℝ => a * u ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    have h2 : x ^ 2 = y ^ 2 := mul_left_cancel₀ ha.ne' hxy
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun w => ψ (w + c) * ENNReal.ofReal (1 / (2 * (Real.sqrt a * Real.sqrt w))))
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  simp only [mem_Ioi] at hu
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hs : Real.sqrt (a * u ^ 2) = Real.sqrt a * u := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq hu.le]
  rw [hs, mul_left_comm, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have : |2 * a * u| * (1 / (2 * (Real.sqrt a * (Real.sqrt a * u)))) = 1 := by
    rw [abs_of_pos (by positivity)]
    have h1 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    field_simp
    nlinarith [h1]
  rw [this, ENNReal.ofReal_one, mul_one]


/-- Even split: for an even integrand, `∫ f = 2 ∫_{u>0} f`. -/
theorem even_split (f : ℝ → ℝ≥0∞) (heven : ∀ u, f (-u) = f u) :
    ∫⁻ u, f u = 2 * ∫⁻ u in Ioi 0, f u := by
  rw [← lintegral_add_compl f (measurableSet_Ioi (a := (0:ℝ)))]
  have hc : ∫⁻ u in (Ioi (0:ℝ))ᶜ, f u = ∫⁻ u in Ioi 0, f u := by
    rw [← lintegral_indicator measurableSet_Ioi.compl,
      ← lintegral_neg_eq_self, setLIntegral_congr Ioi_ae_eq_Ici,
      ← lintegral_indicator measurableSet_Ici]
    congr 1
    ext u
    by_cases hu : 0 ≤ u
    · rw [indicator_of_mem (by simpa using hu), indicator_of_mem (by simpa using hu), heven]
    · rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem (by simpa using hu)]
  rw [hc, two_mul]

end YdQuadAux

open YdQuadAux


/-- The image of `du` under `u ↦ a u² + c`, `a > 0`: density `1/(√a √(Z - c))` on `Z > c`. -/
theorem yd_quad_pos (a c : ℝ) (ha : 0 < a) (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ u, ψ (a * u ^ 2 + c) =
      ∫⁻ w in Ioi 0, ψ (w + c) * ENNReal.ofReal (1 / (Real.sqrt a * Real.sqrt w)) := by
  rw [even_split (fun u => ψ (a * u ^ 2 + c)) (fun u => by simp only [neg_sq]),
    half_subst a c ha ψ, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr (fun w => ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  have h2 : ∀ x : ℝ, 2 * (1 / (2 * x)) = 1 / x := fun x => by
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [h2]

/-- The image of `du` under `u ↦ a u² + c`, `a ≠ 0`, has density at most `1/(√|a| √|Z - c|)`. -/
theorem yd_quad (a c : ℝ) (ha : a ≠ 0) (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ u, ψ (a * u ^ 2 + c) ≤
      ∫⁻ Z, ψ Z * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |Z - c|)) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have key := yd_quad_pos |a| 0 (abs_pos.2 ha) (fun w => ψ (c - w))
      (hψ.comp (measurable_const.sub measurable_id))
    have heq : ∀ u : ℝ, a * u ^ 2 + c = c - (|a| * u ^ 2 + 0) := fun u => by
      rw [abs_of_neg hneg]; ring
    simp_rw [heq, key, add_zero]
    calc ∫⁻ w in Ioi 0, ψ (c - w) * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt w))
        = ∫⁻ w in Ioi 0, ψ (c - w) * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |c - w - c|)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
          rw [show c - w - c = -w by ring, abs_neg, abs_of_pos (mem_Ioi.1 hw)]
      _ ≤ ∫⁻ w, ψ (c - w) * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |c - w - c|)) :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_sub_left_eq_self
            (fun Z => ψ Z * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |Z - c|))) c
  · rw [yd_quad_pos a c hpos ψ hψ]
    calc ∫⁻ w in Ioi 0, ψ (w + c) * ENNReal.ofReal (1 / (Real.sqrt a * Real.sqrt w))
        = ∫⁻ w in Ioi 0, ψ (w + c) * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |w + c - c|)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
          rw [add_sub_cancel_right, abs_of_pos (mem_Ioi.1 hw), abs_of_pos hpos]
      _ ≤ ∫⁻ w, ψ (w + c) * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |w + c - c|)) :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_add_right_eq_self
            (fun Z => ψ Z * ENNReal.ofReal (1 / (Real.sqrt |a| * Real.sqrt |Z - c|))) c

end GwExponent.Algebra
