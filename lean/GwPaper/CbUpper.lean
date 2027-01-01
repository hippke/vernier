-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbSubDens
import GwPaper.CbVarPair
import GwPaper.CbVarTable
import GwPaper.CaMain
import GWCeiling.TruncatedSecondMoment

/-!
# Cb: assembly of `cb_upper_of_bounds` (capped second moment on the correlated field)

Statement identical to the frozen `cb_upper_of_bounds` (CbMain closes it by `exact`).
Source: the U5 correlated-field notes, Lemma I1 (L-A), I2-I4; U9 Sect. 1.1-1.2 (population mixture, indicator truncation).

## Proof plan
`haveI := hX.isProb`; `haveI := ca_nullLaw_isProb hX`; `μ := nullLaw P X`.
1. `obtain ⟨f, hfm, hf0, hfae, hpop⟩ := ca_density hX hD`.
2. `∫ f dμ = 1` and `Integrable f μ`: `haveI := ca_popLaw_isProb hX D`; `popLaw P X D univ = 1`, rewrite
   with `hpop`, `withDensity_apply _ MeasurableSet.univ`, `setLIntegral_univ`: `∫⁻ ofReal f dμ = 1`;
   then `integrable_of ... (hasFiniteIntegral)` and `integral_eq_lintegral_of_nonneg_ae`
   (`ENNReal.toReal_one`).
3. `obtain ⟨g, hgm, hg0, hgf, hg2, hgmean, hgsq⟩ := cbSubDens hX hfm hf0 hfae hw0 hw`.
4. `have hLA := GWCeiling.integral_test_le_truncated_cov hfm hf0 hfint hf1 hgm hg0 hgf hg2 hψ
   (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (1:ℝ)/100 ≤ 1/2) hsize` (`size` unfolds to `∫ ψ dμ`).
   Its LHS is `power P X D ψ` after `rw [power, hpop]`.
5. Variance: `∫ g² - (∫ g)² ≤ ∫ G² dP - radMean² ≤ Σ c_m ovMom m + t · ovMom (M1+1)` (`hgsq`, `hgmean`,
   `cbGbar_var_le hX hw0 M1`) `≤ varBound h M1 μhat` (`cbVar_table (htail) hμ`, where
   `htail : 0 ≤ t` is `cc_bessel cbHtr_measurable cbHtr_sq_integrableOn M1` rearranged by `sub_nonneg`).
6. `Real.sqrt_le_sqrt` on step 5, `mul_le_mul_of_nonneg_left` with `0 ≤ √(α(1-α))`; rewrite `∫ g = radMean`;
   unfold `capBound`; `linarith`.
The hypothesis `hμmono` is not used (see CbVarTable).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem cbUpper_main (hX : IsMIQField P X) {D : ℝ} (hD : 0 < D)
    {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ} (hw0 : ∀ j, 0 ≤ what j) (hw : ∀ j < J, what j ≤ popWeight D j)
    {M1 : ℕ} {μhat : ℕ → ℝ} (hμ : ∀ m ∈ Finset.Icc 1 (M1 + 1), ovMom m ≤ μhat m)
    (hμmono : ∀ m ∈ Finset.Icc 1 M1, μhat (M1 + 1) ≤ μhat m)
    {ψ : Obs → ℝ} (hψ : TauCeti.IsStatisticalTest ψ) (hsize : size P X ψ ≤ 1 / 100) :
    power P X D ψ ≤ capBound (1 / 100) (radMean (htr ystar what J)) (varBound (htr ystar what J) M1 μhat) := by
  haveI := hX.isProb
  haveI := ca_nullLaw_isProb hX
  haveI := ca_popLaw_isProb hX D
  obtain ⟨f, hfm, hf0, hfae, hpop⟩ := ca_density hX hD
  have h1 : ∫⁻ y, ENNReal.ofReal (f y) ∂(nullLaw P X) = 1 := by
    have h := measure_univ (μ := popLaw P X D)
    rw [hpop, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have hfint : Integrable f (nullLaw P X) :=
    ⟨hfm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2 (by rw [h1]; exact ENNReal.one_lt_top)⟩
  have hf1 : ∫ y, f y ∂(nullLaw P X) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfm.aestronglyMeasurable, h1,
      ENNReal.toReal_one]
  obtain ⟨g, hgm, hg0, hgf, hg2, hgmean, hgsq⟩ := cbSubDens hX hfm hf0 hfae hw0 hw
  have hLA := GWCeiling.integral_test_le_truncated_cov hfm hf0 hfint hf1 hgm hg0 hgf hg2 hψ
    (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (1:ℝ)/100 ≤ 1/2) hsize
  have hpow : power P X D ψ = ∫ y, ψ y ∂((nullLaw P X).withDensity fun y => ENNReal.ofReal (f y)) := by
    unfold power; rw [hpop]
  have htail : 0 ≤ radSecond (htr ystar what J) - radMean (htr ystar what J) ^ 2 -
      ∑ m ∈ Finset.Icc 1 M1, chaosCoef (htr ystar what J) m := by
    have := cc_bessel (cbHtr_measurable (ystar := ystar) (what := what) (J := J))
      (cbHtr_sq_integrableOn (ystar := ystar) (what := what) (J := J)) M1
    linarith
  have hvar := cbGbar_var_le (ystar := ystar) (J := J) hX hw0 M1
  have htab := cbVar_table (h := htr ystar what J) (μhat := μhat) (ov := ovMom) htail hμ
  have hV : ∫ y, g y ^ 2 ∂(nullLaw P X) - (∫ y, g y ∂(nullLaw P X)) ^ 2 ≤
      varBound (htr ystar what J) M1 μhat := by
    rw [hgmean]; linarith
  have hsq := Real.sqrt_le_sqrt hV
  have hα : 0 ≤ Real.sqrt (1 / 100 * (1 - 1 / 100) : ℝ) := Real.sqrt_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsq hα
  rw [hpow]
  unfold capBound
  rw [hgmean] at hLA hmul
  linarith

end GwPaper.Cr
