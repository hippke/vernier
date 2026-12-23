-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaPhase

/-!
# Part Ya, package YaDual: the duality identity (Fubini)

Statement: for `ν` σ-finite, `F` and `g` measurable, `g ∈ L¹(ν)`, `φ` measurable in `L¹(ℝ³)`:
`∫ E_F g(λ) conj φ(λ) dλ = ∫ g(x) conj(φ̂(F x)) dν(x)` with `φ̂ = OneSided.kerFT φ` (`φ̂(y) = ∫ e^{-2πi l·y} φ(l) dl`).
Source: `EXTENSION.md` sect. A ("elementary convolution test"); template: the private `OneSided.duality`
(OneSided.lean lines 247-291), with the triple product `G x.1 G x.2.1 G x.2.2` replaced by `g x` and
`cubicP x.1 + cubicP x.2.1 + cubicP x.2.2` by `F x`, and the triple half-plane measure by `ν`.

Proof plans.
* `ya_dual_integrable` (about 20 lines): the integrand `(λ, x) ↦ g x * yePhase λ (F x) * conj (φ λ)` on
  `volume.prod ν`. `refine Integrable.mono' (hφ1.norm.mul_prod hg1.norm) ?_ ?_` (`Integrable.mul_prod`:
  `(λ, x) ↦ ‖φ λ‖ * ‖g x‖`). Measurability: `(hgm.comp measurable_snd).mul
  (ya_continuous_yePhase.measurable.comp (measurable_fst.prodMk (hF.comp measurable_snd)))).mul
  (Complex.continuous_conj.measurable.comp (hφm.comp measurable_fst))`, then `.aestronglyMeasurable`.
  Bound: `ae_of_all _ fun p => by simp only [Function.uncurry, norm_mul, ya_norm_yePhase, Complex.norm_conj, mul_one]; exact le_of_eq (by ring)`
  (`Complex.norm_conj` may be `RCLike.norm_conj`).
* `ya_dual_identity` (about 20 lines): `simp only [yeExtG, ← integral_mul_const]`
  (now the left side is `∫ λ, ∫ x, g x * yePhase λ (F x) * conj (φ λ) ∂ν`); `rw [integral_integral_swap (ya_dual_integrable ...)]`;
  `congr 1; funext x`; reassociate `g x * P * c = g x * (P * c)` (`mul_assoc`, via `simp_rw`);
  `rw [integral_const_mul, ya_integral_yePhase_conj]`. `integral_integral_swap` needs `SFinite` on both measures
  (`SigmaFinite ν` gives it; `volume` on `ℝ³` is σ-finite).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Integrability of the duality integrand on `ℝ³ × X`. -/
theorem ya_dual_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (g : X → ℂ) (hgm : Measurable g) (hg1 : Integrable g ν)
    (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) :
    Integrable (Function.uncurry fun (lam : ℝ × ℝ × ℝ) (x : X) =>
      g x * yePhase lam (F x) * starRingEnd ℂ (φ lam)) (volume.prod ν) := by
  refine Integrable.mono' (hφ1.norm.mul_prod hg1.norm) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact ((hgm.comp measurable_snd).mul
      (ya_continuous_yePhase.measurable.comp (measurable_fst.prodMk (hF.comp measurable_snd)))).mul
      (Complex.continuous_conj.measurable.comp (hφm.comp measurable_fst))
  · refine ae_of_all _ fun p => ?_
    simp only [Function.uncurry, norm_mul, ya_norm_yePhase, Complex.norm_conj, mul_one]
    exact le_of_eq (by ring)

/-- The duality identity `∫ E_F g · conj φ = ∫ g · conj (φ̂ ∘ F) dν`. -/
theorem ya_dual_identity {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (g : X → ℂ) (hgm : Measurable g) (hg1 : Integrable g ν)
    (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) :
    ∫ lam, yeExtG ν F g lam * starRingEnd ℂ (φ lam) =
      ∫ x, g x * starRingEnd ℂ (OneSided.kerFT φ (F x)) ∂ν := by
  simp only [yeExtG, ← integral_mul_const]
  rw [integral_integral_swap (ya_dual_integrable ν F hF g hgm hg1 φ hφm hφ1)]
  congr 1
  funext x
  have hx : ∀ lam : ℝ × ℝ × ℝ, g x * yePhase lam (F x) * starRingEnd ℂ (φ lam) =
      g x * (yePhase lam (F x) * starRingEnd ℂ (φ lam)) := fun lam => mul_assoc _ _ _
  simp_rw [hx]
  rw [integral_const_mul, ya_integral_yePhase_conj]

end GwExponent.Algebra
