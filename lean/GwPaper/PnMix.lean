-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnFlip
import GwPaper.PnShiftPi
import GwPaper.PnMixAlg

/-!
# PnMix: flip-invariant events under the signal have probability `∫_E flipDens d gaussPi`

Statement. `pn_shift_flipInv`: for measurable flip-invariant `E` and any signal `a`,
`gaussPi{x | x + a ∈ E} = ∫⁻_E ofReal (flipDens a y) d gaussPi(y)`.

Proof plan. Write `P := gaussPi k {x | x + a ∈ E}` and `F ε y := Π_j e^{(ε_j a_j) y_j - (ε_j a_j)²/2}`.
1. For `ε ∈ signPats k` (`PnMixAlg.pn_mem_signPats`): `P = gaussPi{x | x + (fun j => ε j * a j) ∈ E}`
   (`(PnFlip.pn_shift_flip_eq ε hε a E hE hinv).symm`) `= ∫⁻_E ofReal (F ε y)` (`PnShiftPi.pn_gaussPi_shift (fun j => ε j * a j)`).
2. Sum over `ε`: `(2^k : ℝ≥0∞) * P = Σ_{ε} P` (`Finset.sum_const`, `PnMixAlg.pn_card_signPats`, `nsmul_eq_mul`, cast)
   `= Σ_ε ∫⁻_E ofReal (F ε)` (`Finset.sum_congr rfl` with step 1) `= ∫⁻_E Σ_ε ofReal (F ε)` (`(lintegral_finset_sum _ _).symm`,
   measurability: `ENNReal.measurable_ofReal.comp (by fun_prop)` or `Measurable.ennreal_ofReal`)
   `= ∫⁻_E ofReal (Σ_ε F ε)` (`ENNReal.ofReal_sum_of_nonneg`, `F ε ≥ 0` by `Finset.prod_nonneg` + `Real.exp_nonneg`)
   `= ∫⁻_E ofReal (2^k · flipDens a)` (`PnMixAlg.pn_sum_signPats_prod`)
   `= (2^k) * ∫⁻_E ofReal (flipDens a)` (`ENNReal.ofReal_mul (by positivity)`, `lintegral_const_mul'` or `lintegral_const_mul`,
   `ENNReal.ofReal_pow`, `ENNReal.ofReal_ofNat`).
3. Cancel `2^k`: `(ENNReal.mul_right_inj (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1`.

Helper lemmas: `private` or prefix `pnMix_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_shift_flipInv {k : ℕ} (a : Fin k → ℝ) (E : Set (Fin k → ℝ)) (hE : MeasurableSet E)
    (hinv : IsFlipInv E) :
    gaussPi k {x | x + a ∈ E} = ∫⁻ y in E, ENNReal.ofReal (flipDens a y) ∂(gaussPi k) := by
  have step1 : ∀ ε ∈ signPats k, gaussPi k {x | x + a ∈ E} =
      ∫⁻ y in E, ENNReal.ofReal (∏ j, Real.exp (ε j * a j * y j - (ε j * a j) ^ 2 / 2)) ∂(gaussPi k) := by
    intro ε hε
    rw [← pn_shift_flip_eq ε ((pn_mem_signPats ε).1 hε) a E hE hinv]
    exact pn_gaussPi_shift (fun j => ε j * a j) E hE
  have hmeas : ∀ ε : Fin k → ℝ, Measurable fun y : Fin k → ℝ =>
      ENNReal.ofReal (∏ j, Real.exp (ε j * a j * y j - (ε j * a j) ^ 2 / 2)) := by
    intro ε
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hsum : (2 ^ k : ENNReal) * gaussPi k {x | x + a ∈ E} =
      (2 ^ k : ENNReal) * ∫⁻ y in E, ENNReal.ofReal (flipDens a y) ∂(gaussPi k) := by
    have e1 : (2 ^ k : ENNReal) * gaussPi k {x | x + a ∈ E} =
        ∑ ε ∈ signPats k, gaussPi k {x | x + a ∈ E} := by
      rw [Finset.sum_const, pn_card_signPats, nsmul_eq_mul]
      push_cast
      rfl
    rw [e1, Finset.sum_congr rfl step1, ← lintegral_finsetSum _ (fun ε _ => hmeas ε)]
    have e2 : ∀ y : Fin k → ℝ, ∑ ε ∈ signPats k,
        ENNReal.ofReal (∏ j, Real.exp (ε j * a j * y j - (ε j * a j) ^ 2 / 2))
        = (2 ^ k : ENNReal) * ENNReal.ofReal (flipDens a y) := by
      intro y
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ε _ => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le),
        pn_sum_signPats_prod, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    simp_rw [e2]
    rw [lintegral_const_mul']
    exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  exact (ENNReal.mul_right_inj (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 hsum

end GwPaper.Pm
