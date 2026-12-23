-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaDual
import GwExponent.Algebra.YaCS

/-!
# Part Ya, package YaDualBound: the dual bound (Cauchy-Schwarz + density hypothesis + Plancherel)

Statements, under the density hypothesis `hdens : ∀ ψ ≥ 0 measurable, ∫⁻ ψ(F x) dν ≤ C ∫⁻ ψ`:
1. `ya_lintegral_kerFT_comp_le`: `∫⁻ |φ̂(F x)|² dν ≤ C ∫⁻ |φ|²` for `φ` measurable in `L¹ ∩ L²(ℝ³)`.
2. `ya_dual_bound`: `‖∫ E_F g · conj φ‖ₑ ≤ (∫⁻ |g|² dν)^{1/2} (C ∫⁻ |φ|²)^{1/2}`.
Source: `EXTENSION.md` sect. A (fibre Cauchy-Schwarz, then Plancherel). Template: the private `OneSided.dual_bound`
(OneSided.lean lines 396-445), but with Cauchy-Schwarz instead of the AM-GM/absorption trick (the constant `C` is
general here, possibly `0` or `⊤`, so the AM-GM weights of OneSided cannot be fixed in advance).

Proof plans.
* `ya_lintegral_kerFT_comp_le` (6 lines): `have h := hdens (fun y => ‖OneSided.kerFT φ y‖ₑ ^ 2)
  ((ya_measurable_kerFT φ hφm).eNorm.pow_const 2)` (spelling `.eNorm` as in OneSided.lean if `.eNorm` is absent);
  `rwa [OneSided.plancherel_kernel φ hφm hφ1 hφ2] at h`.
* `ya_dual_bound` (about 30 lines): `rw [ya_dual_identity ν F hF g hgm hg1 φ hφm hφ1]`; then
  `calc ‖∫ x, g x * conj (φ̂ (F x)) ∂ν‖ₑ ≤ ∫⁻ x, ‖g x‖ₑ * ‖φ̂ (F x)‖ₑ ∂ν`
  (`eNorm_integral_le_lintegral_eNorm`, then `lintegral_congr` with `eNorm_mul` and `‖conj z‖ₑ = ‖z‖ₑ`:
  `simp [eNorm_mul]` as in OneSided line 423, or `enorm_eq_nnnorm` + `RCLike.nnNorm_conj`)
  `_ ≤ (∫⁻ ‖g‖ₑ²)^{1/2} * (∫⁻ ‖φ̂ ∘ F‖ₑ²)^{1/2}` (`ya_lintegral_mul_le_sq ν _ _ hgm.eNorm.aemeasurable
  ((ya_measurable_kerFT φ hφm).comp hF).eNorm.aemeasurable`)
  `_ ≤ (∫⁻ ‖g‖ₑ²)^{1/2} * (C * ∫⁻ ‖φ‖ₑ²)^{1/2}` (`gcongr` or `mul_le_mul_left'` +
  `ENNReal.rpow_le_rpow (ya_lintegral_kerFT_comp_le ...) (by norm_num)`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Density hypothesis + Plancherel: `∫⁻ |φ̂ ∘ F|² dν ≤ C ∫⁻ |φ|²`. -/
theorem ya_lintegral_kerFT_comp_le {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (F : X → ℝ × ℝ × ℝ) (C : ℝ≥0∞)
    (hdens : ∀ ψ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (F x) ∂ν ≤ C * ∫⁻ y, ψ y)
    (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (hφ2 : MemLp φ 2 volume) :
    ∫⁻ x, ‖OneSided.kerFT φ (F x)‖ₑ ^ 2 ∂ν ≤ C * ∫⁻ l, ‖φ l‖ₑ ^ 2 := by
  have h := hdens (fun y => ‖OneSided.kerFT φ y‖ₑ ^ 2)
    ((ya_measurable_kerFT φ hφm).eNorm.pow_const 2)
  rwa [OneSided.plancherel_kernel φ hφm hφ1 hφ2] at h

/-- The dual bound `|∫ E_F g · conj φ| ≤ ‖g‖₂ (C ‖φ‖₂²)^{1/2}`. -/
theorem ya_dual_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (C : ℝ≥0∞)
    (hdens : ∀ ψ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (F x) ∂ν ≤ C * ∫⁻ y, ψ y)
    (g : X → ℂ) (hgm : Measurable g) (hg1 : Integrable g ν)
    (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (hφ1 : Integrable φ) (hφ2 : MemLp φ 2 volume) :
    ‖∫ lam, yeExtG ν F g lam * starRingEnd ℂ (φ lam)‖ₑ ≤
      (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (C * ∫⁻ l, ‖φ l‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hK : Measurable fun x => OneSided.kerFT φ (F x) :=
    (ya_measurable_kerFT φ hφm).comp hF
  rw [ya_dual_identity ν F hF g hgm hg1 φ hφm hφ1]
  calc ‖∫ x, g x * starRingEnd ℂ (OneSided.kerFT φ (F x)) ∂ν‖ₑ
      ≤ ∫⁻ x, ‖g x * starRingEnd ℂ (OneSided.kerFT φ (F x))‖ₑ ∂ν :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x, ‖g x‖ₑ * ‖OneSided.kerFT φ (F x)‖ₑ ∂ν :=
        lintegral_congr fun x => by simp [eNorm_mul]
    _ ≤ (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖OneSided.kerFT φ (F x)‖ₑ ^ 2 ∂ν) ^ (1 / 2 : ℝ) :=
        ya_lintegral_mul_le_sq ν _ _ hgm.eNorm.aemeasurable hK.eNorm.aemeasurable
    _ ≤ _ := by
        gcongr
        exact ya_lintegral_kerFT_comp_le ν F C hdens φ hφm hφ1 hφ2

end GwExponent.Algebra
