-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBasic
import GwExponent.Algebra.YfPhase

/-!
# Part Yf, package `YfKerInt`: regularity of the synthesised k-kernel and of its restriction to the cube

Source: EXTENSION.md sect. D (the continuous estimate is applied to the synthesised kernel; it needs an integrable,
square integrable kernel supported in a cube).

Statements (`B > 0`, any times `t`, any tensor `A`; the volume on `Fin k → ℝ` is `Measure.pi fun _ => volume`):
* `norm_yePhase`: `‖yePhase λ y‖ = 1`; `continuous_yePhase_yeF`: `x ↦ yePhase λ (yeF ε x)` is continuous.
* `yfKer_continuous`, `yfKer_integrable`.
* `yfKerC_integrable`, `yfKerC_aestronglyMeasurable`, `yfKerC_support` (zero off `yeCube k (T+1)`).
* `yfKer_phase_integrable`, `yfKerC_phase_integrable`: `x ↦ f x · yePhase λ (yeF ε x)` integrable.

Plan.
* `norm_yePhase`: unfold; `2π I x = ↑(2π x) * I`, `Complex.norm_exp_ofReal_mul_I` (as `norm_ytPhase` in Yt).
* `continuous_yePhase_yeF`: `yePhase_yeF` and `continuous_finsetProd _ (fun i _ => (continuous_yfPh _ _).comp
  (continuous_apply i))`; or unfold `yePhase`, `yeF`, `dot3`, `cubicp` and `fun_prop`.
* `yfKer_continuous`: unfold; `continuous_finsetSum _ (fun J _ => continuous_const.mul (continuous_finsetProd _
  (fun i _ => (yfPsi_continuous _ _ _).comp (continuous_apply i))))`.
* `yfKer_integrable`: `integrable_finsetSum _ (fun J _ => (Integrable.fintype_prod (fun i => yfPsi_integrable (ε i) hB
  (t (J i)))).const_mul (A J))` (`MeasureTheory.Integrable.fintype_prod`, `Mathlib/MeasureTheory/Integral/Pi.lean`;
  the volume on `Fin k → ℝ` is `Measure.pi`, `MeasureTheory.volume_pi`).
* `yfKerC_integrable`: `(yfKer_integrable ..).indicator (measurableSet_yeCube k (T + 1))`.
* `yfKerC_aestronglyMeasurable`: `(yfKer_continuous ..).aestronglyMeasurable.indicator (measurableSet_yeCube _ _)`.
* `yfKerC_support`: `Set.indicator_of_notMem hx _`.
* phase integrability: `Integrable.mono (yfKer_integrable ..) (aestronglyMeasurable of the product: continuous for
  `yfKer`, `.indicator`-measurable times continuous for `yfKerC`) (ae_of_all _ fun x => by rw [norm_mul, norm_yePhase,
  mul_one])`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The phase factor `e^{2πi λ·y}` is unimodular. -/
theorem norm_yePhase (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ = 1 := by
  unfold yePhase
  rw [show (2 * Real.pi * Complex.I * (dot3 lam y : ℂ))
      = ((2 * Real.pi * dot3 lam y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_yePhase_yeF {k : ℕ} (ε : Fin k → Bool) (lam : ℝ × ℝ × ℝ) :
    Continuous (fun x : Fin k → ℝ => yePhase lam (yeF ε x)) := by
  have h : (fun x : Fin k → ℝ => yePhase lam (yeF ε x)) = fun x => ∏ i, yfPh (ε i) lam (x i) :=
    funext fun x => yePhase_yeF ε lam x
  rw [h]
  exact continuous_finsetProd _ (fun i _ => (continuous_yfPh _ _).comp (continuous_apply i))

theorem yfKer_continuous {k n : ℕ} (ε : Fin k → Bool) (B : ℝ) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ) :
    Continuous (yfKer ε B t A) := by
  unfold yfKer
  exact continuous_finsetSum _ (fun J _ => continuous_const.mul (continuous_finsetProd _
    (fun i _ => (yfPsi_continuous _ _ _).comp (continuous_apply i))))

theorem yfKer_integrable {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) : Integrable (yfKer ε B t A) := by
  unfold yfKer
  exact integrable_finsetSum _ (fun J _ =>
    (Integrable.fintype_prod (fun i => yfPsi_integrable (ε i) hB (t (J i)))).const_mul (A J))

theorem yfKerC_integrable {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (T : ℝ) : Integrable (yfKerC ε B t A T) := by
  exact (yfKer_integrable ε hB t A).indicator (measurableSet_yeCube k (T + 1))

theorem yfKerC_aestronglyMeasurable {k n : ℕ} (ε : Fin k → Bool) (B : ℝ) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (T : ℝ) : AEStronglyMeasurable (yfKerC ε B t A T) := by
  exact (yfKer_continuous ε B t A).aestronglyMeasurable.indicator (measurableSet_yeCube _ _)

theorem yfKerC_support {k n : ℕ} (ε : Fin k → Bool) (B : ℝ) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ)
    (T : ℝ) : ∀ x, x ∉ yeCube k (T + 1) → yfKerC ε B t A T x = 0 := by
  intro x hx
  exact Set.indicator_of_notMem hx _

theorem yfKer_phase_integrable {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (lam : ℝ × ℝ × ℝ) :
    Integrable (fun x => yfKer ε B t A x * yePhase lam (yeF ε x)) := by
  exact (yfKer_integrable ε hB t A).mono
    (((yfKer_continuous ε B t A).mul (continuous_yePhase_yeF ε lam)).aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_mul, norm_yePhase, mul_one])

theorem yfKerC_phase_integrable {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (T : ℝ) (lam : ℝ × ℝ × ℝ) :
    Integrable (fun x => yfKerC ε B t A T x * yePhase lam (yeF ε x)) := by
  exact (yfKerC_integrable ε hB t A T).mono
    ((yfKerC_aestronglyMeasurable ε B t A T).mul
      (continuous_yePhase_yeF ε lam).aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_mul, norm_yePhase, mul_one])

end GwExponent.Algebra
