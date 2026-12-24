-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaMain
import GwPaper.CiGam
import GwPaper.CiSupTest
import GwPaper.CiJointMeas

/-!
# CiPowerMap: the power of the supremum test dominates the probability of detection at the signal template
(package of part Ci)

`ci_power_ge_event`: with `μ = unifC ⊗ unifK ⊗ eta4 ⊗ P` (the measure that `popLaw` pushes forward),
`μ {q | θ₀ ∈ K ∧ x ≤ |X_{θ₀}(ω) + ampOf D c z|²} ≤ ofReal (power P X D (supTest x))`.

Zero-mismatch argument (U5 Theorem R): if the planted 2F at the true template exceeds `x`, so does the supremum of the
(continuous) observed 2F field over `K`.

## Proof plan
Notation: `F q = obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2`, so `popLaw P X D = μ.map F`; `E` the event.
1. Instances: `haveI := hX.isProb; haveI := ci_unifK_isProb; haveI := ci_unifC_isProb; haveI := ci_eta4_isProb`
   (then `μ` is a probability measure, `Measure.prod.instIsProbabilityMeasure`).
2. `hF : Measurable F := ci_obs1_measurable hX D` (do NOT try to derive it from `ca_popLaw_isProb`: in current
   Mathlib the map of a non-measurable function is a Dirac mass, a probability measure).
3. `power P X D (supTest x) = ∫ q, supTest x (F q) ∂μ`: `integral_map hF.aemeasurable` with
   `(ci_supTest_isTest x).1.aestronglyMeasurable`.
4. `ofReal (∫ q, supTest x (F q) ∂μ) = ∫⁻ q, ofReal (supTest x (F q)) ∂μ`:
   `ofReal_integral_eq_lintegral_ofReal` with integrability (`Integrable.of_bound`-type lemma on a finite measure,
   bound `1`, `ci_supTest_nonneg`, `ci_supTest_le_one`; measurability `((ci_supTest_isTest x).1.comp hF).aestronglyMeasurable`)
   and `0 ≤ᵐ` from `ci_supTest_nonneg`.
5. `μ E = ∫⁻ q, E.indicator 1 q ∂μ ≤ ∫⁻ q, ofReal (supTest x (F q)) ∂μ` (`lintegral_indicator_one`
   with `ci_event_measurable hX D x`; `lintegral_mono`): for `q ∈ E`, `F q = K.indicator f` with
   `f θ = twoF (X θ ω + sigMean θ₀ A θ)` (`obs1` unfolds to this by `rfl`), `f` continuous
   (`ci_twoF_continuous.comp ((hX.smooth ω).continuous.add (ci_sigMean_continuous θ₀ A))`),
   `f θ₀ = twoF (X θ₀ ω + A)` (`ci_sigMean_self`), so `supTest x (F q) = 1` by `ci_supTest_eq_one` and
   `ofReal 1 = 1`. Off `E` the indicator is `0`.

-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ci_power_ge_event (hX : IsMIQField P X) (D : ℝ) {x : ℝ} :
    (unifC.prod (unifK.prod (eta4.prod P)))
        {q : ℝ × Θ × V4 × Ω | q.2.1 ∈ Kbox ∧ x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)} ≤
      ENNReal.ofReal (power P X D (supTest x)) := by
  have := hX.isProb
  have := ci_unifK_isProb
  have := ci_unifC_isProb
  have := ci_eta4_isProb
  set μ : Measure (ℝ × Θ × V4 × Ω) := unifC.prod (unifK.prod (eta4.prod P)) with hμ
  set F : ℝ × Θ × V4 × Ω → Obs :=
    fun q => obs1 X q.2.1 (ampOf D q.1 q.2.2.1) q.2.2.2 with hFdef
  have hF : Measurable F := ci_obs1_measurable hX D
  have hψ : Measurable (supTest x) := (ci_supTest_isTest x).1
  have hpow : power P X D (supTest x) = ∫ q, supTest x (F q) ∂μ := by
    unfold power popLaw
    exact integral_map hF.aemeasurable hψ.aestronglyMeasurable
  have hmeas : Measurable fun q => supTest x (F q) := hψ.comp hF
  have hint : Integrable (fun q => supTest x (F q)) μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ci_supTest_nonneg x _)]
    exact ci_supTest_le_one x _
  rw [hpow, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun q => ci_supTest_nonneg x _)]
  have hE := ci_event_measurable hX D x
  set E := {q : ℝ × Θ × V4 × Ω | q.2.1 ∈ Kbox ∧ x ≤ twoF (X q.2.1 q.2.2.2 + ampOf D q.1 q.2.2.1)}
    with hEdef
  calc μ E = ∫⁻ q, E.indicator 1 q ∂μ := (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ q, ENNReal.ofReal (supTest x (F q)) ∂μ := by
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ E
      · rw [Set.indicator_of_mem hq]
        have hf : Continuous fun θ => twoF (X θ q.2.2.2 + sigMean q.2.1 (ampOf D q.1 q.2.2.1) θ) :=
          ci_twoF_continuous.comp ((hX.smooth q.2.2.2).continuous.add
            (ci_sigMean_continuous _ _))
        have h1 : supTest x (F q) = 1 := by
          have := ci_supTest_eq_one (x := x) hf hq.1 (by
            rw [ci_sigMean_self]; exact hq.2)
          exact this
        rw [h1]; simp
      · rw [Set.indicator_of_notMem hq]; exact zero_le

end GwPaper.Cr
