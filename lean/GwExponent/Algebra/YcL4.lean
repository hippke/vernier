-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaMain

/-!
# Yc package `YcL4`: the `L⁴` density test for a general extension operator

Statement `yc_L4_of_density`: let `ν` be σ-finite on `X`, `F : X → ℝ³` measurable, and suppose the push-forward of
`ν ⊗ ν` under `(x, x') ↦ F x + F x'` has density `≤ D₂ < ∞` (tested on measurable `φ ≥ 0`). Then for
`g ∈ L¹(ν) ∩ L²(ν)`: `∫ |E_F g|⁴ ≤ D₂ (∫ |g|² dν)²`.

Source: architect plan step 2 (`‖E f_Q‖₄⁴ = ‖E_{F⊕F}(f_Q ⊗ f_Q)‖₂² ≤ sup(ρ_Q * ρ_Q) ‖f_Q‖₂⁴`); EXTENSION.md sect. A,
first paragraph, with `j = 2`.

Proof plan:
1. Pointwise: `‖E_F g λ‖ₑ ^ (4:ℝ) = ‖E_F g λ * E_F g λ‖ₑ ^ 2` (`ENNReal.rpow_natCast`-style: `(4:ℝ) = ((2:ℕ) * 2 : ℕ)`,
   `ENNReal.rpow_mul`, `eNorm_mul`, `sq`), and `E_F g λ * E_F g λ = yeExtG (ν.prod ν) (fun p => F p.1 + F p.2)
   (fun p => g p.1 * g p.2) λ` by `ya_ext_mul ν ν F F hF hF g g hg1 hg1 λ`. `lintegral_congr`.
2. Apply `ya_L2_of_density (ν.prod ν) _ (hF.comp measurable_fst |>.add (hF.comp measurable_snd)) D₂ hD hdens2`
   to `G p = g p.1 * g p.2`:
   * `Integrable G (ν.prod ν)`: `hg1.mul_prod hg1` (`MeasureTheory.Integrable.mul_prod`).
   * `MemLp G 2 (ν.prod ν)`: `(memLp_two_iff_integrable_sq_norm hG_meas).2`, with
     `‖g p.1 * g p.2‖ ^ 2 = ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2` (`norm_mul`, `mul_pow`) and
     `Integrable.mul_prod` of `(memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2` with itself;
     `hG_meas = hg1.aestronglyMeasurable.fst.mul hg1.aestronglyMeasurable.snd`
     (`AEStronglyMeasurable.comp_fst`, `.comp_snd` / `.fst`, `.snd`).
3. `∫⁻ ‖g p.1 * g p.2‖ₑ ^ 2 ∂(ν.prod ν) = (∫⁻ ‖g x‖ₑ ^ 2 ∂ν) ^ 2`: `eNorm_mul`, `mul_pow`,
   `lintegral_prod_mul` (AEMeasurable: `hg1.aemeasurable.eNorm.pow_const 2`), `sq`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_L4_of_density {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (D₂ : ℝ≥0∞) (hD : D₂ ≠ ⊤)
    (hdens2 : ∀ φ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ p, φ (F p.1 + F p.2) ∂(ν.prod ν) ≤ D₂ * ∫⁻ y, φ y)
    (g : X → ℂ) (hg1 : Integrable g ν) (hg2 : MemLp g 2 ν) :
    ∫⁻ lam, ‖yeExtG ν F g lam‖ₑ ^ (4 : ℝ) ≤ D₂ * (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) ^ 2 := by
  have hG1 : Integrable (fun p : X × X => g p.1 * g p.2) (ν.prod ν) := hg1.mul_prod hg1
  have hsq : Integrable (fun x => ‖g x‖ ^ 2) ν := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  have hG2 : MemLp (fun p : X × X => g p.1 * g p.2) 2 (ν.prod ν) := by
    have hm : AEStronglyMeasurable (fun p : X × X => g p.1 * g p.2) (ν.prod ν) :=
      hG1.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    have h := hsq.mul_prod hsq
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp [mul_pow]
  have hpt : ∀ lam, ‖yeExtG ν F g lam‖ₑ ^ (4 : ℝ) =
      ‖yeExtG (ν.prod ν) (fun p => F p.1 + F p.2) (fun p => g p.1 * g p.2) lam‖ₑ ^ 2 := by
    intro lam
    rw [← ya_ext_mul ν ν F F hF hF g g hg1 hg1 lam, eNorm_mul]
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, ENNReal.rpow_mul]
    rw [show ((‖yeExtG ν F g lam‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)) = (‖yeExtG ν F g lam‖ₑ * ‖yeExtG ν F g lam‖ₑ) ^ 2 by
      rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow, sq, sq]]
  simp_rw [hpt]
  refine (ya_L2_of_density (ν.prod ν) (fun p => F p.1 + F p.2)
    ((hF.comp measurable_fst).add (hF.comp measurable_snd)) D₂ hD hdens2
    (fun p => g p.1 * g p.2) hG1 hG2).trans ?_
  refine le_of_eq ?_
  congr 1
  simp_rw [eNorm_mul, mul_pow]
  rw [lintegral_prod_mul (hg1.aemeasurable.eNorm.pow_const 2) (hg1.aemeasurable.eNorm.pow_const 2), sq]

end GwExponent.Algebra
