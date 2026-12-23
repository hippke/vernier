-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdRot
import GwExponent.Algebra.YdDirichlet

/-!
# Part Yd, package YdStep1: the fixed-`h` bound for an arbitrary surface `(h, hv, hv²/2 + g h)`

Statements:
* `yd_scale3`: `∫∫∫ Φ(a₀m₀, a₁m₁, a₂m₂) = (a₀a₁a₂)⁻¹ ∫∫∫ Φ` (copy of `scale3`, `TripleDensity.lean` 446-486);
* `yd_surf_sum_eq`: `∑ yeSurf g (hᵢ, mᵢ) = (H, ∑ √hᵢ (√hᵢ mᵢ), |√h m|²/2 + ∑ g hᵢ)` (adapted `cubic_sum_eq`);
* `yd_step1_bound`: for `h₀, h₁, h₂ > 0`,
  `∫∫∫ f(∑ yeSurf g (hᵢ, mᵢ)) dm ≤ (∏ ydKap hᵢ) (2π/√H) ∫∫ f(H, y, z) dy dz`, `H = h₀ + h₁ + h₂`.
Source: EXTENSION.md sect. A ("any surface"); `TripleDensity.lean` lines 446-551. The ONLY change from
`TripleDensity.lean` is the constant of the third coordinate: `∑ g(hᵢ)` instead of `∑ hᵢ³/24`; `yd_rot_bound`
takes any constant `c`. No measurability of `g` is needed here (the `hᵢ` are fixed).

Proof plan:
* `yd_scale3`: copy lines 452-486 verbatim (`scale1 ↦ yd_scale1`).
* `yd_surf_sum_eq`: as `cubic_sum_eq` (lines 494-500): `have e0 := Real.mul_self_sqrt p0` (etc.);
  `simp only [yeSurf, Prod.mk_add_mk, Prod.mk.injEq, true_and]`; `refine ⟨?_, ?_⟩`;
  `linear_combination (-m0) * e0 + (-m1) * e1 + (-m2) * e2` and
  `linear_combination (-(m0 ^ 2) / 2) * e0 + (-(m1 ^ 2) / 2) * e1 + (-(m2 ^ 2) / 2) * e2` (the `g` terms cancel).
* `yd_step1_bound`: copy lines 510-551 with `cubicP (hᵢ, mᵢ) ↦ yeSurf g (hᵢ, mᵢ)`, `cubic_sum_eq ↦ yd_surf_sum_eq g`,
  the constant `(h0 ^ 3 + h1 ^ 3 + h2 ^ 3) / 24 ↦ (g h0 + g h1 + g h2)` in `Φ` and in the call of `yd_rot_bound`,
  `scale3 ↦ yd_scale3`, `kap_of_pos ↦ ydKap_of_pos`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- Scaling of the three one-dimensional integrals `mᵢ ↦ aᵢ mᵢ`. -/
theorem yd_scale3 {a0 a1 a2 : ℝ} (p0 : 0 < a0) (p1 : 0 < a1) (p2 : 0 < a2)
    (Φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a0⁻¹ * (ENNReal.ofReal a1⁻¹ * ENNReal.ofReal a2⁻¹) *
        ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) := by
  have s2 : ∀ m0 m1 : ℝ, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a2⁻¹ * ∫⁻ v2, Φ (a0 * m0, a1 * m1, v2) := fun m0 m1 =>
    yd_scale1 p2 (fun v2 => Φ (a0 * m0, a1 * m1, v2)) (hΦ.comp (by fun_prop))
  have s1 : ∀ m0 : ℝ, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
    intro m0
    calc ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2)
        = ∫⁻ m1, ENNReal.ofReal a2⁻¹ * ∫⁻ v2, Φ (a0 * m0, a1 * m1, v2) :=
          lintegral_congr fun m1 => s2 m0 m1
      _ = ENNReal.ofReal a2⁻¹ * ∫⁻ m1, ∫⁻ v2, Φ (a0 * m0, a1 * m1, v2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
          congr 1
          exact yd_scale1 p1 (fun v1 => ∫⁻ v2, Φ (a0 * m0, v1, v2))
            (by have := hΦ.comp (show Measurable fun q : ℝ × ℝ => (a0 * m0, q.1, q.2) by fun_prop)
                exact this.lintegral_prod_right')
  have s0 : ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2) =
      ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ m0, ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
    calc ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (a0 * m0, a1 * m1, a2 * m2)
        = ∫⁻ m0, ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) :=
          lintegral_congr fun m0 => s1 m0
      _ = ENNReal.ofReal a2⁻¹ * (ENNReal.ofReal a1⁻¹ * ∫⁻ m0, ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [s0]
  have hMeas : Measurable (fun v0 : ℝ => ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2)) := by
    have h2 : Measurable (fun q : ℝ × ℝ => ∫⁻ v2, Φ (q.1, q.2, v2)) := by
      have := hΦ.comp (show Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.2, w.2) by fun_prop)
      exact this.lintegral_prod_right'
    exact h2.lintegral_prod_right'
  have hL : ∫⁻ m0, ∫⁻ v1, ∫⁻ v2, Φ (a0 * m0, v1, v2) =
      ENNReal.ofReal a0⁻¹ * ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) :=
    yd_scale1 p0 (fun v0 => ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2)) hMeas
  rw [hL]
  ring

/-- The sum of three surface points in the scaled coordinates `vᵢ = √hᵢ mᵢ`. -/
theorem yd_surf_sum_eq (g : ℝ → ℝ) (h0 h1 h2 m0 m1 m2 : ℝ) (p0 : 0 ≤ h0) (p1 : 0 ≤ h1)
    (p2 : 0 ≤ h2) :
    yeSurf g (h0, m0) + yeSurf g (h1, m1) + yeSurf g (h2, m2) =
      (h0 + h1 + h2, √h0 * (√h0 * m0) + √h1 * (√h1 * m1) + √h2 * (√h2 * m2),
        ((√h0 * m0) ^ 2 + (√h1 * m1) ^ 2 + (√h2 * m2) ^ 2) / 2 + (g h0 + g h1 + g h2)) := by
  have e0 := Real.mul_self_sqrt p0
  have e1 := Real.mul_self_sqrt p1
  have e2 := Real.mul_self_sqrt p2
  simp only [yeSurf, Prod.mk_add_mk, Prod.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (-m0) * e0 + (-m1) * e1 + (-m2) * e2
  · linear_combination (-(m0 ^ 2) / 2) * e0 + (-(m1 ^ 2) / 2) * e1 + (-(m2 ^ 2) / 2) * e2

/-- Step 1: for fixed positive `h₀, h₁, h₂` the inner three `m`-integrals are at most
`(∏ 1/√hᵢ) · (2π/√H) · ∫∫ f(H, y, z)`. -/
theorem yd_step1_bound (g : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (h0 h1 h2 : ℝ)
    (p0 : 0 < h0) (p1 : 0 < h1) (p2 : 0 < h2) :
    ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, f (yeSurf g (h0, m0) + yeSurf g (h1, m1) + yeSurf g (h2, m2)) ≤
      ydKap h0 * ydKap h1 * ydKap h2 *
        (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
          ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z)) := by
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × ℝ × ℝ → ℝ≥0∞, ∀ v : ℝ × ℝ × ℝ, Φ v =
      f (h0 + h1 + h2, √h0 * v.1 + √h1 * v.2.1 + √h2 * v.2.2,
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 2 + (g h0 + g h1 + g h2)) :=
    ⟨fun v => f (h0 + h1 + h2, √h0 * v.1 + √h1 * v.2.1 + √h2 * v.2.2,
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 2 + (g h0 + g h1 + g h2)), fun v => rfl⟩
  have hΦ : Measurable Φ := by
    have : Φ = fun v : ℝ × ℝ × ℝ => f (h0 + h1 + h2, √h0 * v.1 + √h1 * v.2.1 + √h2 * v.2.2,
        (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) / 2 + (g h0 + g h1 + g h2)) :=
      funext hΦdef
    rw [this]
    exact hf.comp (by fun_prop)
  have hpt : ∀ m0 m1 m2 : ℝ, f (yeSurf g (h0, m0) + yeSurf g (h1, m1) + yeSurf g (h2, m2)) =
      Φ (√h0 * m0, √h1 * m1, √h2 * m2) := by
    intro m0 m1 m2
    rw [hΦdef]
    dsimp only
    rw [yd_surf_sum_eq g h0 h1 h2 m0 m1 m2 p0.le p1.le p2.le]
  have hsq : (√h0) ^ 2 + (√h1) ^ 2 + (√h2) ^ 2 = h0 + h1 + h2 := by
    rw [Real.sq_sqrt p0.le, Real.sq_sqrt p1.le, Real.sq_sqrt p2.le]
  have hrot := yd_rot_bound (√h0) (√h1) (√h2) ((g h0 + g h1 + g h2))
    (by rw [hsq]; linarith) (fun p : ℝ × ℝ => f (h0 + h1 + h2, p.1, p.2)) (hf.comp (by fun_prop))
  rw [hsq] at hrot
  have hsum : ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) ≤
      ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
        ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z) := by
    simp only [hΦdef]
    exact hrot
  calc ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, f (yeSurf g (h0, m0) + yeSurf g (h1, m1) + yeSurf g (h2, m2))
      = ∫⁻ m0, ∫⁻ m1, ∫⁻ m2, Φ (√h0 * m0, √h1 * m1, √h2 * m2) :=
        lintegral_congr fun m0 => lintegral_congr fun m1 => lintegral_congr fun m2 => hpt m0 m1 m2
    _ = ENNReal.ofReal (√h0)⁻¹ * (ENNReal.ofReal (√h1)⁻¹ * ENNReal.ofReal (√h2)⁻¹) *
        ∫⁻ v0, ∫⁻ v1, ∫⁻ v2, Φ (v0, v1, v2) :=
        yd_scale3 (Real.sqrt_pos.2 p0) (Real.sqrt_pos.2 p1) (Real.sqrt_pos.2 p2) Φ hΦ
    _ ≤ ENNReal.ofReal (√h0)⁻¹ * (ENNReal.ofReal (√h1)⁻¹ * ENNReal.ofReal (√h2)⁻¹) *
        (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
          ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ydKap h0 * ydKap h1 * ydKap h2 *
        (ENNReal.ofReal (2 * Real.pi / Real.sqrt (h0 + h1 + h2)) *
          ∫⁻ y, ∫⁻ z, f (h0 + h1 + h2, y, z)) := by
        rw [ydKap_of_pos p0, ydKap_of_pos p1, ydKap_of_pos p2]
        ring

end GwExponent.Algebra
