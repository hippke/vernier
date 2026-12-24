-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbObsMeas
import GwPaper.CbHtr
import GwPaper.CbFieldBasic
import GwPaper.CbLamPopMix
import GwPaper.CcMain

/-!
# Cb: the K-average `G = vol⁻¹ ∫_K h(2F_θ) dθ` of the truncation: bounds, domination by `lrPop`, mean

`h = htr ystar what J` with `0 ≤ ŵ_j ≤ w_j(D)`. On the sample space:
* `G` is measurable, `0 ≤ G ≤ cbHtrBound`;
* `G(ω) ≤ lrPop D (obs0 X ω)` for every `ω` (termwise `h ≤ Λ_pop`, integrated over `K`);
* `E_P G = radMean h` (Fubini + `cc_radial_moments` at each `θ`; U5 Lemma I1 "E₀ g = E₀ h").

## Proof plan
Notation `H θ ω := htr ystar what J (twoF (X θ ω))`, `V := (volume Kbox).toReal > 0` (`cbKbox_toReal_pos`).
* `cbGbar_measurable`: `cbAvg_measurable (cbField_meas_uncurry hX) cbHtr_measurable`.
* integrability of `θ ↦ H θ ω` on `K` (for every `ω`): measurable (`cbHtr_measurable.comp`, continuity of the
  path), bounded by `cbHtrBound` (`cbHtr_le_bound hw0 (cbTwoF_nonneg _)`) and `cbHtr_nonneg`, finite measure
  (`cbKbox_volume_ne_top`, `IsFiniteMeasure (volume.restrict Kbox)` via `isFiniteMeasure_restrict`):
  `Integrable.of_bound`-style lemma (`MeasureTheory.Integrable.of_bound` or `integrable_of_le_of_le`).
* `cbGbar_nonneg`: `mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (setIntegral_nonneg cbKbox_measurable ..)`.
* `cbGbar_le_bound`: `setIntegral_mono_on` against the constant, `setIntegral_const`
  (`(volume Kbox).toReal • B`), `V⁻¹ * (V * B) = B` (`field_simp` with `V ≠ 0`).
* `cbGbar_le_lrPop`: `cbLrPop_obs0` rewrites the RHS as `cbAvg (LamPop D) X ω`; `mul_le_mul_of_nonneg_left`;
  `setIntegral_mono_on` with `cbHtr_le_LamPop hw0 hw (cbTwoF_nonneg _)`; integrability of
  `θ ↦ LamPop D (twoF (X θ ω))` on `K`: continuous (`cbLamPop_continuous`, `cbTwoF_continuous`,
  `cbField_continuous`) on the compact `K` (`cbKbox_compact`): `ContinuousOn.integrableOn_compact`.
* `cbGbar_mean`: `have := hX.isProb`. `∫ ω, V⁻¹ * ∫_K H θ ω dθ ∂P = V⁻¹ * ∫_K ∫ H θ ω ∂P dθ`
  (`integral_mul_left`, `integral_integral_swap` on `P × volume.restrict K`; integrability: `H` jointly measurable
  (`cbField_meas_uncurry`), `0 ≤ H ≤ cbHtrBound` since `twoF ≥ 0`, finite product measure: `Integrable.of_bound`).
  For each `θ`:
  `∫ H θ ω ∂P = radMean (htr ..)` by `(cc_radial_moments (cbField_gauss hX θ) (hX.mean_zero θ)
  (cbField_cov_self hX θ) cbHtr_measurable cbHtr_sq_integrableOn).1`. Then `setIntegral_const`, `V⁻¹ * (V * r) = r`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
  {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ}

theorem cbGbar_measurable (hX : IsMIQField P X) : Measurable (cbAvg (htr ystar what J) X) := by
  exact cbAvg_measurable (cbField_meas_uncurry hX) cbHtr_measurable

theorem cbGbar_integrableOn (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) (ω : Ω) :
    IntegrableOn (fun θ => htr ystar what J (twoF (X θ ω))) Kbox := by
  have : IsFiniteMeasure (volume.restrict Kbox) :=
    isFiniteMeasure_restrict.2 cbKbox_volume_ne_top
  have hm : Measurable fun θ => htr ystar what J (twoF (X θ ω)) :=
    cbHtr_measurable.comp (cbTwoF_continuous.comp (cbField_continuous hX ω)).measurable
  refine Integrable.of_bound (C := cbHtrBound ystar what J) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cbHtr_nonneg hw0 (cbTwoF_nonneg _))]
  exact cbHtr_le_bound hw0 (cbTwoF_nonneg _)

theorem cbGbar_nonneg (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) (ω : Ω) :
    0 ≤ cbAvg (htr ystar what J) X ω := by
  unfold cbAvg
  exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (setIntegral_nonneg cbKbox_measurable fun θ _ => cbHtr_nonneg hw0 (cbTwoF_nonneg _))

theorem cbGbar_le_bound (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) (ω : Ω) :
    cbAvg (htr ystar what J) X ω ≤ cbHtrBound ystar what J := by
  have hV := cbKbox_toReal_pos
  have hfin : IntegrableOn (fun _ : Θ => cbHtrBound ystar what J) Kbox :=
    integrableOn_const cbKbox_volume_ne_top
  have h1 : ∫ θ in Kbox, htr ystar what J (twoF (X θ ω)) ≤
      ∫ θ in Kbox, cbHtrBound ystar what J :=
    setIntegral_mono_on (cbGbar_integrableOn hX hw0 ω) hfin cbKbox_measurable
      fun θ _ => cbHtr_le_bound hw0 (cbTwoF_nonneg _)
  rw [setIntegral_const, smul_eq_mul] at h1
  unfold cbAvg
  calc ((volume Kbox).toReal)⁻¹ * ∫ θ in Kbox, htr ystar what J (twoF (X θ ω))
      ≤ ((volume Kbox).toReal)⁻¹ * ((volume Kbox).toReal * cbHtrBound ystar what J) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hV.le)
    _ = cbHtrBound ystar what J := by field_simp

theorem cbGbar_le_lrPop (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) {D : ℝ}
    (hw : ∀ j < J, what j ≤ popWeight D j) (ω : Ω) :
    cbAvg (htr ystar what J) X ω ≤ lrPop D (obs0 X ω) := by
  rw [cbLrPop_obs0]
  unfold cbAvg
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hc : Continuous fun θ => LamPop D (twoF (X θ ω)) :=
    (cbLamPop_continuous D).comp (cbTwoF_continuous.comp (cbField_continuous hX ω))
  exact setIntegral_mono_on (cbGbar_integrableOn hX hw0 ω)
    (hc.continuousOn.integrableOn_compact cbKbox_compact) cbKbox_measurable
    fun θ _ => cbHtr_le_LamPop hw0 hw (cbTwoF_nonneg _)

theorem cbGbar_mean (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) :
    ∫ ω, cbAvg (htr ystar what J) X ω ∂P = radMean (htr ystar what J) := by
  have := hX.isProb
  have : IsFiniteMeasure (volume.restrict Kbox) :=
    isFiniteMeasure_restrict.2 cbKbox_volume_ne_top
  have hV := cbKbox_toReal_pos
  have hjm : Measurable (fun p : Ω × Θ => htr ystar what J (twoF (X p.2 p.1))) :=
    cbHtr_measurable.comp (cbTwoF_measurable.comp ((cbField_meas_uncurry hX).comp measurable_swap))
  have hint : Integrable (fun p : Ω × Θ => htr ystar what J (twoF (X p.2 p.1)))
      (P.prod (volume.restrict Kbox)) := by
    refine Integrable.of_bound (C := cbHtrBound ystar what J) hjm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cbHtr_nonneg hw0 (cbTwoF_nonneg _))]
    exact cbHtr_le_bound hw0 (cbTwoF_nonneg _)
  unfold cbAvg
  rw [integral_const_mul]
  have hswap := integral_integral_swap (μ := P) (ν := volume.restrict Kbox)
    (f := fun ω θ => htr ystar what J (twoF (X θ ω))) hint
  have hθ : ∀ θ, ∫ ω, htr ystar what J (twoF (X θ ω)) ∂P = radMean (htr ystar what J) := fun θ =>
    (cc_radial_moments (cbField_gauss hX θ) (hX.mean_zero θ) (cbField_cov_self hX θ)
      cbHtr_measurable cbHtr_sq_integrableOn).1
  rw [hswap]
  simp_rw [hθ]
  rw [setIntegral_const, smul_eq_mul]
  field_simp
  rfl

end GwPaper.Cr
