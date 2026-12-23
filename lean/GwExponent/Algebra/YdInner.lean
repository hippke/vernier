-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdShear
import GwExponent.Algebra.YdQuad

/-!
# Part Yd, package YdInner: the fixed-`(H, h)` bound of the four-time density

Statement (`yd_inner`): for `H > 0`, `h ≠ 0`, `h ≠ H` and `φ ≥ 0` measurable,
`∫∫ φ(cubicP (h, v₁) + cubicP (H - h, v₂)) dv₁ dv₂ ≤ H⁻¹ ∫∫ φ(H, Y, Z) ydK4 H Y Z h dY dZ`.
Source: EXTENSION.md sect. C (elimination of the weighted mean, Jacobian `|H|`, square-root singularity).

Proof plan. Put `a = h * (H - h) / (2 * H)` (nonzero: `h ≠ 0`, `H - h ≠ 0`, `H ≠ 0`; `div_ne_zero`, `mul_ne_zero`),
`c = (h ^ 3 + (H - h) ^ 3) / 24`, and `Ψ Y u = φ (H, Y, a * u ^ 2 + (Y ^ 2 / (2 * H) + c))`.
1. Pointwise, by `yd_pair_quad h (H - h) v1 v2` (with `h + (H - h) = H`, rewrite via `show h + (H - h) = H by ring`):
   `φ (cubicP (h, v1) + cubicP (H - h, v2)) = Ψ (h * v1 + (H - h) * v2) (v1 - v2)` (`lintegral_congr` twice).
2. `yd_shear h (H - h)` (`h + (H - h) = H ≠ 0`): `= ofReal (1 / |H|) * ∫⁻ Y, ∫⁻ u, Ψ Y u`, `|H| = H` (`abs_of_pos`).
   Measurability of `Ψ` uncurried: `hφ.comp (by fun_prop)`.
3. For each `Y`: `yd_quad a (Y ^ 2 / (2 * H) + c) ha (fun Z => φ (H, Y, Z)) (hφ.comp (by fun_prop))` gives
   `∫⁻ u, Ψ Y u ≤ ∫⁻ Z, φ (H, Y, Z) * ofReal (1 / (√|a| * √|Z - (Y ^ 2 / (2 * H) + c)|))`, and the last factor is
   `ofReal (ydK4 H Y Z h)` (`unfold ydK4`; `congr`; `ring_nf` inside the absolute value:
   `Z - (Y²/(2H) + c) = Z - Y²/(2H) - c`).
4. `lintegral_mono` and `mul_le_mul_left'` to combine.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- The four-time density at fixed `(H, h)`: after the `(Y, u)` change and the `u`-integral. -/
theorem yd_inner (H h : ℝ) (hH : 0 < H) (h0 : h ≠ 0) (hHh : h ≠ H)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v1, ∫⁻ v2, φ (cubicP (h, v1) + cubicP (H - h, v2)) ≤
      ENNReal.ofReal (1 / H) * ∫⁻ Y, ∫⁻ Z, φ (H, Y, Z) * ENNReal.ofReal (ydK4 H Y Z h) := by
  have hs : h + (H - h) = H := by ring
  have hne : h + (H - h) ≠ 0 := by rw [hs]; exact hH.ne'
  have ha : h * (H - h) / (2 * H) ≠ 0 :=
    div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr hHh.symm)) (by positivity)
  set Ψ : ℝ → ℝ → ℝ≥0∞ := fun Y u =>
    φ (H, Y, h * (H - h) / (2 * H) * u ^ 2 + (Y ^ 2 / (2 * H) + (h ^ 3 + (H - h) ^ 3) / 24)) with hΨ
  have hpt : ∀ v1 v2 : ℝ, φ (cubicP (h, v1) + cubicP (H - h, v2)) =
      Ψ (h * v1 + (H - h) * v2) (v1 - v2) := by
    intro v1 v2
    rw [yd_pair_quad h (H - h) v1 v2 hne, hs]
  have hΨm : Measurable (fun p : ℝ × ℝ => Ψ p.1 p.2) := hφ.comp (by fun_prop)
  have h1 : ∫⁻ v1, ∫⁻ v2, φ (cubicP (h, v1) + cubicP (H - h, v2)) =
      ∫⁻ v1, ∫⁻ v2, Ψ (h * v1 + (H - h) * v2) (v1 - v2) := by
    refine lintegral_congr fun v1 => lintegral_congr fun v2 => hpt v1 v2
  rw [h1, yd_shear h (H - h) hne Ψ hΨm, hs, abs_of_pos hH]
  refine mul_le_mul' le_rfl (lintegral_mono fun Y => ?_)
  refine (yd_quad _ _ ha (fun Z => φ (H, Y, Z)) (hφ.comp (by fun_prop))).trans (le_of_eq ?_)
  refine lintegral_congr fun Z => ?_
  unfold ydK4
  congr 3
  ring_nf

end GwExponent.Algebra
