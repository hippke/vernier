-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaPhase

/-!
# Part Ya, package YaCont: trivial bounds and continuity of `yeExtG`

Statements: `‖E_F f(λ)‖ₑ ≤ ∫⁻ ‖f‖ₑ dν` and `‖E_F f(λ)‖ ≤ ∫ ‖f‖ dν` (no hypotheses: if `f` is not integrable the
Bochner integral is `0`), and `λ ↦ E_F f(λ)` is continuous for measurable `F` and integrable `f`.
Source: `EXTENSION.md` sect. A (the test function `φ = E_F f · 1_{ball}` must be in `L¹ ∩ L²`); sect. B2 (trivial bound).
Templates: `OneSided.norm_halfResponse_le`, `OneSided.continuous_halfResponse` (private, lines 152-174).

Proof plans.
* `ya_enorm_extG_le` (5 lines): `unfold yeExtG; refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)`;
  `congr 1; funext x; rw [eNorm_mul, ya_enorm_yePhase, mul_one]`.
* `ya_norm_extG_le` (5 lines): the same with `norm_integral_le_integral_norm`, `norm_mul`, `ya_norm_yePhase`.
* `ya_continuous_extG` (12 lines): `unfold yeExtG` (as a function of `lam`);
  `refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun lam => ?_) (fun lam => ?_) hf1.norm ?_`;
  (i) `hf1.1.mul ((ya_continuous_yePhase_right lam).measurable.comp hF).aestronglyMeasurable`;
  (ii) `ae_of_all _ fun x => by rw [norm_mul, ya_norm_yePhase, mul_one]`;
  (iii) `ae_of_all _ fun x => continuous_const.mul (ya_continuous_yePhase_left (F x))`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem ya_enorm_extG_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ) (f : X → ℂ)
    (lam : ℝ × ℝ × ℝ) : ‖yeExtG ν F f lam‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂ν := by
  unfold yeExtG
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  congr 1
  funext x
  rw [eNorm_mul, ya_enorm_yePhase, mul_one]

theorem ya_norm_extG_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ) (f : X → ℂ)
    (lam : ℝ × ℝ × ℝ) : ‖yeExtG ν F f lam‖ ≤ ∫ x, ‖f x‖ ∂ν := by
  unfold yeExtG
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext x
  rw [norm_mul, ya_norm_yePhase, mul_one]

theorem ya_continuous_extG {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ)
    (hF : Measurable F) (f : X → ℂ) (hf1 : Integrable f ν) : Continuous (yeExtG ν F f) := by
  have hfun : yeExtG ν F f = fun lam => ∫ x, f x * yePhase lam (F x) ∂ν := rfl
  rw [hfun]
  refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun lam => ?_) (fun lam => ?_) hf1.norm ?_
  · exact hf1.1.mul ((ya_continuous_yePhase_right lam).measurable.comp hF).aestronglyMeasurable
  · exact ae_of_all _ fun x => by rw [norm_mul, ya_norm_yePhase, mul_one]
  · exact ae_of_all _ fun x => continuous_const.mul (ya_continuous_yePhase_left (F x))

end GwExponent.Algebra
