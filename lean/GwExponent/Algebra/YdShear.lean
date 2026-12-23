-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdDefs

/-!
# Part Yd, package YdShear: the change `(v₁, v₂) ↦ (Y, u)` and the elimination identity

Statements:
* `yd_shear`: for `H = h₁ + h₂ ≠ 0`, `∫∫ Ψ(h₁v₁ + h₂v₂, v₁ - v₂) dv₁ dv₂ = |H|⁻¹ ∫∫ Ψ(Y, u) dY du`
  (Jacobian `|H|`);
* `yd_pair_quad`: for `H ≠ 0`, `cubicP (h₁, v₁) + cubicP (h₂, v₂) = (H, Y, a u² + (Y²/(2H) + c))` with
  `Y = h₁v₁ + h₂v₂`, `u = v₁ - v₂`, `a = h₁h₂/(2H)`, `c = (h₁³ + h₂³)/24`.
Source: EXTENSION.md sect. C, display `Z - Y²/(2H) = (h₁h₂/(2H))(v₁ - v₂)² + (h₁³ + h₂³)/24` and "The Jacobian from
`(v₁, v₂)` to `(Y, v₁ - v₂)` is `|H|`" (both correct; checked numerically in `yd_check.py`).

Proof plan:
* `yd_shear` (translations, one scaling, Tonelli; no linear-map Jacobian needed). Write `H = h₁ + h₂`.
  1. `lintegral_lintegral_swap` → `∫ dv₂ ∫ dv₁`.
  2. For fixed `v₂`: `lintegral_add_right_eq_self (fun v1 => Ψ (h1 * v1 + h2 * v2) (v1 - v2)) v2` gives
     `∫ du Ψ (h₁(u + v₂) + h₂v₂) (u + v₂ - v₂)`; rewrite the arguments to `Ψ (H * v2 + h1 * u) u` (`ring_nf`/`congr`).
  3. Swap → `∫ du ∫ dv₂ Ψ (H v₂ + h₁u) u`.
  4. For fixed `u`: scaling `v₂ ↦ H v₂`: `lintegral_map` with `Real.map_volume_mul_left hH`
     (`map (H * ·) volume = ofReal |H⁻¹| • volume`) and `lintegral_smul_measure` (as `scale1` in
     `Footprint/TripleDensity.lean` line 329, but `H` may be negative: keep `|H⁻¹|`), then translation
     `lintegral_add_right_eq_self _ (h1 * u)`: `∫ dv₂ Ψ (H v₂ + h₁u) u = ofReal |H|⁻¹ ∫ dY Ψ Y u`.
  5. `lintegral_const_mul`, swap back to `∫ dY ∫ du`; `|H⁻¹| = 1/|H|` (`abs_inv`, `one_div`).
* `yd_pair_quad`: `simp only [cubicP, Prod.mk_add_mk, Prod.mk.injEq]`; components 1, 2 by `ring`/`rfl`; the third
  by `field_simp` then `ring` (identity `(h₁+h₂)(h₁v₁² + h₂v₂²) - (h₁v₁ + h₂v₂)² = h₁h₂(v₁ - v₂)²`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- Scaling of a lower integral by a nonzero factor: `∫ G(H v) dv = |H|⁻¹ ∫ G`. -/
private lemma yd_shear_scale (H : ℝ) (hH : H ≠ 0) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ v, G (H * v) = ENNReal.ofReal (1 / |H|) * ∫⁻ t, G t := by
  have h := lintegral_map (μ := volume) (f := G) (g := fun v : ℝ => H * v) hG (measurable_const_mul H)
  rw [Real.map_volume_mul_left hH, lintegral_smul_measure, smul_eq_mul] at h
  have habs : |H⁻¹| = 1 / |H| := by rw [abs_inv, one_div]
  rw [habs] at h
  exact h.symm

/-- The shear `(v₁, v₂) ↦ (h₁v₁ + h₂v₂, v₁ - v₂)` has Jacobian `|h₁ + h₂|`. -/
theorem yd_shear (h1 h2 : ℝ) (hH : h1 + h2 ≠ 0) (Ψ : ℝ → ℝ → ℝ≥0∞)
    (hΨ : Measurable (fun p : ℝ × ℝ => Ψ p.1 p.2)) :
    ∫⁻ v1, ∫⁻ v2, Ψ (h1 * v1 + h2 * v2) (v1 - v2) =
      ENNReal.ofReal (1 / |h1 + h2|) * ∫⁻ Y, ∫⁻ u, Ψ Y u := by
  have hsq : Measurable (fun q : ℝ × ℝ => (h1 * q.1 + h2 * q.2, q.1 - q.2)) := by fun_prop
  have hA : AEMeasurable (Function.uncurry fun v1 v2 : ℝ => Ψ (h1 * v1 + h2 * v2) (v1 - v2))
      (volume.prod volume) :=
    (hΨ.comp hsq).aemeasurable
  have hA2 : AEMeasurable (Function.uncurry fun v2 u : ℝ => Ψ ((h1 + h2) * v2 + h1 * u) u)
      (volume.prod volume) :=
    (hΨ.comp (show Measurable fun q : ℝ × ℝ => ((h1 + h2) * q.1 + h1 * q.2, q.2) by fun_prop)).aemeasurable
  have hB : AEMeasurable (Function.uncurry fun u Y : ℝ => Ψ Y u) (volume.prod volume) :=
    (hΨ.comp measurable_swap).aemeasurable
  -- fixed `v₂`: translate `v₁ = u + v₂`
  have step2 : ∀ v2 : ℝ, ∫⁻ v1, Ψ (h1 * v1 + h2 * v2) (v1 - v2) =
      ∫⁻ u, Ψ ((h1 + h2) * v2 + h1 * u) u := by
    intro v2
    refine (lintegral_add_right_eq_self (fun v1 => Ψ (h1 * v1 + h2 * v2) (v1 - v2)) v2).symm.trans ?_
    refine lintegral_congr fun u => ?_
    show Ψ (h1 * (u + v2) + h2 * v2) (u + v2 - v2) = Ψ ((h1 + h2) * v2 + h1 * u) u
    rw [show h1 * (u + v2) + h2 * v2 = (h1 + h2) * v2 + h1 * u by ring,
      show u + v2 - v2 = u by ring]
  -- fixed `u`: scale `v₂ ↦ H v₂`, then translate
  have step3 : ∀ u : ℝ, ∫⁻ v2, Ψ ((h1 + h2) * v2 + h1 * u) u =
      ENNReal.ofReal (1 / |h1 + h2|) * ∫⁻ Y, Ψ Y u := by
    intro u
    have hG : Measurable fun t : ℝ => Ψ (t + h1 * u) u :=
      hΨ.comp (show Measurable fun t : ℝ => (t + h1 * u, u) by fun_prop)
    have hs : ∫⁻ v2, Ψ ((h1 + h2) * v2 + h1 * u) u =
        ENNReal.ofReal (1 / |h1 + h2|) * ∫⁻ t, Ψ (t + h1 * u) u :=
      yd_shear_scale (h1 + h2) hH (fun t => Ψ (t + h1 * u) u) hG
    have ht : ∫⁻ t, Ψ (t + h1 * u) u = ∫⁻ Y, Ψ Y u :=
      lintegral_add_right_eq_self (fun Y => Ψ Y u) (h1 * u)
    rw [hs, ht]
  calc ∫⁻ v1, ∫⁻ v2, Ψ (h1 * v1 + h2 * v2) (v1 - v2)
      = ∫⁻ v2, ∫⁻ v1, Ψ (h1 * v1 + h2 * v2) (v1 - v2) := lintegral_lintegral_swap hA
    _ = ∫⁻ v2, ∫⁻ u, Ψ ((h1 + h2) * v2 + h1 * u) u := lintegral_congr fun v2 => step2 v2
    _ = ∫⁻ u, ∫⁻ v2, Ψ ((h1 + h2) * v2 + h1 * u) u := lintegral_lintegral_swap hA2
    _ = ∫⁻ u, ENNReal.ofReal (1 / |h1 + h2|) * ∫⁻ Y, Ψ Y u := lintegral_congr fun u => step3 u
    _ = ENNReal.ofReal (1 / |h1 + h2|) * ∫⁻ u, ∫⁻ Y, Ψ Y u :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / |h1 + h2|) * ∫⁻ Y, ∫⁻ u, Ψ Y u := by
        congr 1
        exact lintegral_lintegral_swap hB

/-- Eliminating the weighted mean: the third coordinate is `a u² + Y²/(2H) + c`. -/
theorem yd_pair_quad (h1 h2 v1 v2 : ℝ) (hH : h1 + h2 ≠ 0) :
    cubicP (h1, v1) + cubicP (h2, v2) =
      (h1 + h2, h1 * v1 + h2 * v2,
        h1 * h2 / (2 * (h1 + h2)) * (v1 - v2) ^ 2 +
          ((h1 * v1 + h2 * v2) ^ 2 / (2 * (h1 + h2)) + (h1 ^ 3 + h2 ^ 3) / 24)) := by
  have h2H : 2 * (h1 + h2) ≠ 0 := mul_ne_zero two_ne_zero hH
  simp only [cubicP, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
  field_simp
  ring

end GwExponent.Algebra
