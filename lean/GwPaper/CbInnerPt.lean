-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbRadialPt
import GwPaper.CbPointLaw

/-!
# Cb: the noise average of `Λ₄` at one template of an M_IQ field

For an M_IQ field (`X θ ~ eta4` under `P`):
`∫⁻ ω', ofReal Λ₄(λ; |a z + b X_θ(ω')|²) dP = ofReal Λ₄(a²λ; |z|²)`.

## Proof plan
`haveI := hX.isProb`. `∫⁻ ω', f (X θ ω') ∂P = ∫⁻ w, f w ∂(P.map (X θ))` (`lintegral_map`, `f` measurable by
`cbLam4_continuous` and continuity of `w ↦ twoF (a • z + b • w)`; `hX.meas θ`), `= ∫⁻ w, f w ∂eta4`
(`cb_pointLaw hX θ`), `= ofReal (∫ w, Lam4 .. ∂eta4)` (`(ofReal_integral_eq_lintegral_ofReal
(cbRadial_integrable hlam z) (ae_of_all _ fun w => cbLam4_nonneg hlam (twoF_nonneg))).symm`),
`= ofReal (Lam4 (a²λ) (twoF z))` (`cbRadialPt hab hb hlam z`). `0 ≤ twoF v`: `Finset.sum_nonneg` +
`sq_nonneg` (or `cbTwoF_nonneg`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbInnerPt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
    (hX : IsMIQField P X) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hb : b ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : Θ) (z : V4) :
    ∫⁻ ω', ENNReal.ofReal (Lam4 lam (twoF (a • z + b • X θ ω'))) ∂P =
      ENNReal.ofReal (Lam4 (a ^ 2 * lam) (twoF z)) := by
  have := hX.isProb
  have h1 : Continuous fun w : V4 => Lam4 lam (twoF (a • z + b • w)) := by
    have h := cbLam4_continuous.comp
      ((continuous_const (y := lam)).prodMk (cbTwoF_continuous.comp
        (show Continuous fun w : V4 => a • z + b • w by fun_prop)))
    exact h
  have hc : Continuous fun w : V4 => ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) :=
    ENNReal.continuous_ofReal.comp h1
  calc ∫⁻ ω', ENNReal.ofReal (Lam4 lam (twoF (a • z + b • X θ ω'))) ∂P
      = ∫⁻ w, ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) ∂(P.map (X θ)) :=
        (lintegral_map hc.measurable (hX.meas θ)).symm
    _ = ∫⁻ w, ENNReal.ofReal (Lam4 lam (twoF (a • z + b • w))) ∂eta4 := by
        rw [cb_pointLaw hX θ]
    _ = ENNReal.ofReal (∫ w, Lam4 lam (twoF (a • z + b • w)) ∂eta4) :=
        (ofReal_integral_eq_lintegral_ofReal (cbRadial_integrable hlam z)
          (Filter.Eventually.of_forall fun w => cbLam4_nonneg hlam (cbTwoF_nonneg _))).symm
    _ = ENNReal.ofReal (Lam4 (a ^ 2 * lam) (twoF z)) := by
        rw [cbRadialPt hab hb hlam z]

end GwPaper.Cr
