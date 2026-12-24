-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnMix
import GwPaper.PnMoment
import GwPaper.PnCosh
import GwPaper.PnCS

/-!
# PnCore: power bound for every sign-flip-invariant test

Statement. `pn_flipInv_power_le`: let `E` be a measurable flip-invariant rejection region with false-alarm probability
`gaussPi(E) ≤ α` (`α ≥ 0`). Then for every signal `a` the detection probability satisfies
`gaussPi{x | x + a ∈ E} ≤ α + √((exp(Σ_j a_j⁴ / 2) - 1) · α)`.

Proof plan.
1. `PnMix.pn_shift_flipInv`: LHS `= ∫⁻_E ofReal (flipDens a)`; this is `ofReal (∫_E flipDens a)`
   (`(ofReal_integral_eq_lintegral_ofReal (pn_integrable_flipDens a).integrableOn (ae_of_all _ (pn_flipDens_nonneg a))).symm`,
   with `Measure.restrict`).
2. `PnCS.pn_setIntegral_le_sqrt (gaussPi k) (flipDens a)` with `PnMoment` (nonneg, integrable, square integrable, `∫ = 1`) and
   `∫ flipDens² = Π cosh(a_j²)` (`PnMoment.pn_integral_flipDens_sq`): `∫_E flipDens ≤ p + √((Π cosh(a_j²) - 1) p)`, `p = (gaussPi E).toReal`.
3. `p ≤ α` (`ENNReal.toReal_le_of_le_ofReal hα hlev`), `Π cosh(a_j²) - 1 ≤ exp(Σ a_j⁴/2) - 1` (`PnCosh.pn_prod_cosh_le`) and
   `0 ≤ Π cosh(a_j²) - 1` (`PnCosh.pn_one_le_prod_cosh`): monotonicity `add_le_add`, `Real.sqrt_le_sqrt`, `mul_le_mul`.
4. `ENNReal.ofReal_le_ofReal`.

Helper lemmas: `private` or prefix `pnCore_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_flipInv_power_le {k : ℕ} (a : Fin k → ℝ) (E : Set (Fin k → ℝ)) (hE : MeasurableSet E)
    (hinv : IsFlipInv E) (α : ℝ) (hα : 0 ≤ α) (hlev : gaussPi k E ≤ ENNReal.ofReal α) :
    gaussPi k {x | x + a ∈ E} ≤
      ENNReal.ofReal (α + √((Real.exp ((∑ j, a j ^ 4) / 2) - 1) * α)) := by
  have : IsProbabilityMeasure (gaussPi k) := by unfold gaussPi; infer_instance
  rw [pn_shift_flipInv a E hE hinv]
  have h1 : ∫⁻ y in E, ENNReal.ofReal (flipDens a y) ∂(gaussPi k) =
      ENNReal.ofReal (∫ y in E, flipDens a y ∂(gaussPi k)) :=
    (ofReal_integral_eq_lintegral_ofReal (pn_integrable_flipDens a).integrableOn
      (ae_of_all _ (pn_flipDens_nonneg a))).symm
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have h2 := pn_setIntegral_le_sqrt (gaussPi k) (flipDens a) (pn_flipDens_nonneg a)
    (pn_integrable_flipDens a) (pn_integrable_flipDens_sq a) (pn_integral_flipDens a) E hE
  rw [pn_integral_flipDens_sq] at h2
  have hp : (gaussPi k E).toReal ≤ α := ENNReal.toReal_le_of_le_ofReal hα hlev
  have hp0 : 0 ≤ (gaussPi k E).toReal := ENNReal.toReal_nonneg
  have hc1 := pn_one_le_prod_cosh a
  have hc2 := pn_prod_cosh_le a
  refine h2.trans (add_le_add hp (Real.sqrt_le_sqrt ?_))
  exact mul_le_mul (by linarith) hp (hp0) (by linarith [Real.exp_pos ((∑ j, a j ^ 4) / 2)])

end GwPaper.Pm
