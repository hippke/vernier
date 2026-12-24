-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CbDefs
import GwPaper.CbVolK

/-!
# Cb: measurability of the observation maps and of K-averages

* `cbObsMap` is measurable for the product σ-algebra on `Θ → V4` and on `Obs = Θ → ℝ`;
  `obs0 X = cbObsMap ∘ cbPath X`, hence `obs0 X` is measurable when every `X θ` is.
* For a field `Y` with jointly measurable `(θ, ω) ↦ Y θ ω` and measurable `h`, the K-average
  `cbAvg h Y` is measurable (Fubini measurability), and `lrPop D (obs0 Y ω) = cbAvg (LamPop D) Y ω`.

## Proof plan
* `cbObsMap_measurable`: `measurable_pi_iff.2 fun θ => ?_`; unfold `cbObsMap`, `Set.indicator`;
  `by_cases hθ : θ ∈ Kbox` and `simp [hθ]`: either `measurable_const` or
  `(cbTwoF_measurable).comp (measurable_pi_apply θ)` where `twoF` is continuous (`fun_prop` on
  `∑ i, y i ^ 2`).
* `cbObs0_eq`: `rfl` (unfold `obs0`, `cbObsMap`, `cbPath`; `funext`).
* `cbPath_measurable`: `measurable_pi_lambda _ hmeas`.
* `cbObs0_measurable`: composition.
* `cbAvg_measurable`: `Measurable.const_mul` of `ω ↦ ∫ θ in Kbox, h (twoF (Y θ ω))`; the integrand
  `(ω, θ) ↦ h (twoF (Y θ ω))` is measurable on `Ω × Θ` (`hh.comp (cont_twoF.measurable.comp (hY.comp measurable_swap))`);
  then `(this.stronglyMeasurable).integral_prod_right'` (Mathlib `MeasureTheory.StronglyMeasurable.integral_prod_right'`
  with the s-finite measure `volume.restrict Kbox`) and `.measurable`.
* `cbLrPop_obs0`: unfold `lrPop`, `obs0`, `cbAvg`; `congr 1`; `setIntegral_congr_fun cbKbox_measurable`
  with `Set.indicator_of_mem`.
-/

open MeasureTheory ProbabilityTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cbTwoF_measurable : Measurable twoF := by
  have hc : Continuous twoF := by
    unfold twoF
    fun_prop
  exact hc.measurable

theorem cbObsMap_measurable : Measurable cbObsMap := by
  refine measurable_pi_iff.2 fun θ => ?_
  by_cases hθ : θ ∈ Kbox
  · have hfun : (fun x : Θ → V4 => cbObsMap x θ) = fun x => twoF (x θ) :=
      funext fun x => by simp [cbObsMap, hθ]
    rw [hfun]
    exact cbTwoF_measurable.comp (measurable_pi_apply θ)
  · have hfun : (fun x : Θ → V4 => cbObsMap x θ) = fun _ => (0 : ℝ) :=
      funext fun x => by simp [cbObsMap, hθ]
    rw [hfun]
    exact measurable_const

theorem cbObs0_eq {Ω : Type*} (X : Θ → Ω → V4) : obs0 X = fun ω => cbObsMap (cbPath X ω) := by
  rfl

theorem cbPath_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}
    (hmeas : ∀ θ, Measurable (X θ)) : Measurable (cbPath X) := by
  exact Measurable.of_eval fun θ => hmeas θ

theorem cbObs0_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Θ → Ω → V4}
    (hmeas : ∀ θ, Measurable (X θ)) : Measurable (obs0 X) := by
  rw [cbObs0_eq]
  exact cbObsMap_measurable.comp (cbPath_measurable hmeas)

theorem cbAvg_measurable {Ω : Type*} [MeasurableSpace Ω] {Y : Θ → Ω → V4}
    (hY : Measurable (Function.uncurry Y)) {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (cbAvg h Y) := by
  have hF : Measurable (fun p : Ω × Θ => h (twoF (Y p.2 p.1))) :=
    hh.comp (cbTwoF_measurable.comp (hY.comp measurable_swap))
  have hint : Measurable fun ω => ∫ θ in Kbox, h (twoF (Y θ ω)) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Kbox)).measurable
  unfold cbAvg
  exact hint.const_mul _

theorem cbLrPop_obs0 {Ω : Type*} (Y : Θ → Ω → V4) (D : ℝ) (ω : Ω) :
    lrPop D (obs0 Y ω) = cbAvg (LamPop D) Y ω := by
  unfold lrPop cbAvg
  congr 1
  refine setIntegral_congr_fun cbKbox_measurable fun θ hθ => ?_
  simp [obs0, Set.indicator_of_mem hθ]

end GwPaper.Cr
