-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbGbar

/-!
# Cb: second moment of the K-average as a double integral of pair moments

`E_P[G²] = vol⁻² ∫_K ∫_K E_P[h(2F_θ) h(2F_θ')] dθ' dθ` (Fubini; `h` bounded on `[0,∞)`), and the integrand
`(θ, θ') ↦ E_P[h(2F_θ) h(2F_θ')]` is integrable on `K × K` (for the next package).

## Proof plan
Notation `H θ ω := htr ystar what J (twoF (X θ ω))`, `V := (volume Kbox).toReal`, `μK := volume.restrict Kbox`
(finite: `cbKbox_volume_ne_top`), `B := cbHtrBound ystar what J`, `0 ≤ H ≤ B` (`cbHtr_nonneg`, `cbHtr_le_bound`,
`cbTwoF_nonneg`). `haveI := hX.isProb`.
* `(∫_K H θ ω dθ)² = ∫_K ∫_K H θ ω * H θ' ω dθ' dθ`: `sq`, `← integral_mul_left`/`integral_mul_right` twice
  (`MeasureTheory.integral_mul_const`, `integral_const_mul`), integrability from `cbGbar_integrableOn`.
* `G ω ^ 2 = V⁻¹ ^ 2 * (∫_K H)²` (`mul_pow`).
* Swap `∫_Ω ∫_K ∫_K = ∫_K ∫_K ∫_Ω`: write the double K-integral as an integral over `μK.prod μK`
  (`integral_prod`), then `integral_integral_swap` for `(μK.prod μK) × P` (the integrand
  `((θ, θ'), ω) ↦ H θ ω * H θ' ω` is measurable by `cbField_meas_uncurry` and bounded by `B²` on a finite measure),
  then back to iterated form with `integral_prod`.
* `cbPairMom_integrable`: measurability of `(θ, θ') ↦ ∫ H θ ω * H θ' ω ∂P` by
  `StronglyMeasurable.integral_prod_right'` and boundedness by `B²` (`norm_integral_le_of_norm_le_const`).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}
  {ystar : ℝ} {what : ℕ → ℝ} {J : ℕ}

/-- Joint integrability of the pair product on `(K × K) × Ω`. -/
private lemma cbvs_joint (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) :
    Integrable (fun q : (Θ × Θ) × Ω => htr ystar what J (twoF (X q.1.1 q.2)) *
      htr ystar what J (twoF (X q.1.2 q.2)))
      (((volume.restrict Kbox).prod (volume.restrict Kbox)).prod P) := by
  haveI := hX.isProb
  haveI : IsFiniteMeasure (volume.restrict Kbox) :=
    isFiniteMeasure_restrict.2 cbKbox_volume_ne_top
  have hu := cbField_meas_uncurry hX
  have hm1 : Measurable fun q : (Θ × Θ) × Ω => htr ystar what J (twoF (X q.1.1 q.2)) :=
    cbHtr_measurable.comp (cbTwoF_measurable.comp
      (hu.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)))
  have hm2 : Measurable fun q : (Θ × Θ) × Ω => htr ystar what J (twoF (X q.1.2 q.2)) :=
    cbHtr_measurable.comp (cbTwoF_measurable.comp
      (hu.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  refine Integrable.of_bound (C := cbHtrBound ystar what J * cbHtrBound ystar what J)
    (hm1.mul hm2).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have h1 := cbHtr_nonneg (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X q.1.1 q.2))
  have h2 := cbHtr_nonneg (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X q.1.2 q.2))
  have b1 := cbHtr_le_bound (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X q.1.1 q.2))
  have b2 := cbHtr_le_bound (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X q.1.2 q.2))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul b1 b2 h2 (h1.trans b1)

private lemma cbvs_bound (hw0 : ∀ j, 0 ≤ what j) (θ θ' : Θ) (ω : Ω) :
    ‖htr ystar what J (twoF (X θ ω)) * htr ystar what J (twoF (X θ' ω))‖ ≤
      cbHtrBound ystar what J * cbHtrBound ystar what J := by
  have h1 := cbHtr_nonneg (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X θ ω))
  have h2 := cbHtr_nonneg (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X θ' ω))
  have b1 := cbHtr_le_bound (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X θ ω))
  have b2 := cbHtr_le_bound (ystar := ystar) (J := J) hw0 (cbTwoF_nonneg (X θ' ω))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul b1 b2 h2 (h1.trans b1)

theorem cbPairMom_integrable (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) :
    Integrable (fun p : Θ × Θ => ∫ ω, htr ystar what J (twoF (X p.1 ω)) *
      htr ystar what J (twoF (X p.2 ω)) ∂P) ((volume.restrict Kbox).prod (volume.restrict Kbox)) := by
  haveI := hX.isProb
  exact (cbvs_joint hX hw0).integral_prod_left

theorem cbGbar_sq_mean (hX : IsMIQField P X) (hw0 : ∀ j, 0 ≤ what j) :
    ∫ ω, cbAvg (htr ystar what J) X ω ^ 2 ∂P =
      ((volume Kbox).toReal)⁻¹ ^ 2 * ∫ θ in Kbox, ∫ θ' in Kbox,
        ∫ ω, htr ystar what J (twoF (X θ ω)) * htr ystar what J (twoF (X θ' ω)) ∂P := by
  haveI := hX.isProb
  haveI : IsFiniteMeasure (volume.restrict Kbox) :=
    isFiniteMeasure_restrict.2 cbKbox_volume_ne_top
  set μK : Measure Θ := volume.restrict Kbox with hμK
  have hu := cbField_meas_uncurry hX
  -- pointwise integrability of the pair product
  have hint2 : ∀ ω, Integrable (fun p : Θ × Θ => htr ystar what J (twoF (X p.1 ω)) *
      htr ystar what J (twoF (X p.2 ω))) (μK.prod μK) := by
    intro ω
    have hm1 : Measurable fun p : Θ × Θ => htr ystar what J (twoF (X p.1 ω)) :=
      cbHtr_measurable.comp (cbTwoF_measurable.comp (hu.comp (measurable_fst.prodMk measurable_const)))
    have hm2 : Measurable fun p : Θ × Θ => htr ystar what J (twoF (X p.2 ω)) :=
      cbHtr_measurable.comp (cbTwoF_measurable.comp (hu.comp (measurable_snd.prodMk measurable_const)))
    exact Integrable.of_bound (C := cbHtrBound ystar what J * cbHtrBound ystar what J)
      (hm1.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => cbvs_bound hw0 p.1 p.2 ω)
  -- pointwise: square of the integral is the double integral
  have hsq : ∀ ω, cbAvg (htr ystar what J) X ω ^ 2 = ((volume Kbox).toReal)⁻¹ ^ 2 *
      ∫ p : Θ × Θ, htr ystar what J (twoF (X p.1 ω)) * htr ystar what J (twoF (X p.2 ω))
        ∂(μK.prod μK) := by
    intro ω
    rw [integral_prod _ (hint2 ω)]
    unfold cbAvg
    rw [mul_pow]
    congr 1
    rw [sq, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    rw [← integral_const_mul]
  have hjoint : Integrable (fun q : Ω × (Θ × Θ) => htr ystar what J (twoF (X q.2.1 q.1)) *
      htr ystar what J (twoF (X q.2.2 q.1))) (P.prod (μK.prod μK)) := by
    have := cbvs_joint hX hw0 (ystar := ystar) (J := J)
    exact Integrable.swap this
  simp_rw [hsq]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap (f := fun ω (p : Θ × Θ) => htr ystar what J (twoF (X p.1 ω)) *
    htr ystar what J (twoF (X p.2 ω))) hjoint, integral_prod _ (cbPairMom_integrable hX hw0)]

end GwPaper.Cr
