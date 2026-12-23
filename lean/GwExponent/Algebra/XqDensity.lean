-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs
import GwExponent.Algebra.GaussEquiv

/-!
# Part Xq: the likelihood ratio of a shifted standard Gaussian (package `XqDensity`)

Source: `CROSSCORR.md` Thm CC Step 2 (`dP_θ/dP_0 = ∏ e^{mᵢ yᵢ - mᵢ²/2}`):
for every measurable `f ≥ 0` on `β → ℝ`,
  `∫⁻ f(z + m) dgNull = ∫⁻ f(w) ∏ᵢ e^{mᵢ wᵢ - mᵢ²/2} dgNull(w)`.

Proof plan.
* 1-d: `xq_gauss_shift_density`: `gaussianReal m 1 = (gaussianReal 0 1).withDensity (fun w => ofReal (exp (m w - m²/2)))`.
  Both sides are `volume.withDensity` of a density (`gaussianReal_of_var_ne_zero`, `withDensity_mul` /
  `withDensity_withDensity` style: `(volume.withDensity f).withDensity g = volume.withDensity (f * g)` for measurable
  `f g`); pointwise `gaussianPDF 0 1 w * ofReal (exp (m w - m²/2)) = gaussianPDF m 1 w` (`gaussianPDF`,
  `gaussianPDFReal`, `ENNReal.ofReal_mul`, `Real.exp_add`, `ring_nf` on the exponent `-(w-m)²/2 = -w²/2 + m w - m²/2`).
* d-dim: `gShift m = Measure.pi (fun i => gaussianReal (m i) 1)` (`gShift_eq_pi`, GaussEquiv) and
  `Measure.pi (fun i => gaussianReal (m i) 1) = (gNull β).withDensity (fun w => ofReal (∏ᵢ exp (mᵢ wᵢ - mᵢ²/2)))`:
  `Measure.pi_eq` (equality on boxes `Set.pi univ s`): `withDensity_apply _ (MeasurableSet.univ_pi hs)`,
  `ofReal_prod_of_nonneg`, the set integral of `∏ᵢ gᵢ(wᵢ)` over a box is `∫⁻ ∏ᵢ (sᵢ.indicator gᵢ)(wᵢ)`
  (`Set.indicator` of a box = product of indicators, `Finset.prod_indicator`-style or `Set.pi` membership), and
  `lintegral_prod_eq_prod_lintegral_of_indepFun univ (fun i w => (s i).indicator gᵢ (w i))` with
  `ProbabilityTheory.iIndepFun_pi` (coordinates are independent under `Measure.pi`); then the 1-d density per factor
  (`withDensity_apply`).
* `xq_shift_lintegral`: `∫⁻ f(z+m) dgNull = ∫⁻ f d(gShift m)` (`lintegral_map hf (measurable_add_const m)`, the
  definition of `gShift`), the d-dim identity, `lintegral_withDensity_eq_lintegral_mul₀`/`lintegral_withDensity_eq_lintegral_mul`
  and `mul_comm`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem xq_gauss_shift_density (m : ℝ) :
    gaussianReal m 1 =
      (gaussianReal 0 1).withDensity (fun w => ENNReal.ofReal (Real.exp (m * w - m ^ 2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext w
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc (√(2 * Real.pi))⁻¹, ← Real.exp_add]
  congr 2
  ring

/-- The product of shifted Gaussians has density `∏ᵢ e^{mᵢ wᵢ - mᵢ²/2}` w.r.t. `gNull` (checked on boxes). -/
private lemma pi_shift_density {β : Type*} [Fintype β] (m : β → ℝ) :
    Measure.pi (fun i => gaussianReal (m i) 1) =
      (gNull β).withDensity (fun w => ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ w : β → ℝ, (Set.univ.pi s).indicator
      (fun w => ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2))) w =
      ∏ i, (s i).indicator (fun x => ENNReal.ofReal (Real.exp (m i * x - m i ^ 2 / 2))) (w i) := by
    intro w
    by_cases hw : w ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hw, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hw i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hw]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hw
      obtain ⟨i, hi⟩ := hw
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  unfold gNull
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (w : β → ℝ) => (s i).indicator (fun x => ENNReal.ofReal (Real.exp (m i * x - m i ^ 2 / 2))) (w i))
    (iIndepFun_pi (X := fun i x => (s i).indicator
      (fun x => ENNReal.ofReal (Real.exp (m i * x - m i ^ 2 / 2))) x)
      fun i => ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (m i * x - m i ^ 2 / 2))).indicator (hs i)).aemeasurable)
    fun i => (((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (m i * x - m i ^ 2 / 2))).indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [xq_gauss_shift_density (m i), withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval _ i).lintegral_comp
    ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (m i * x - m i ^ 2 / 2))).indicator (hs i))

theorem xq_shift_lintegral {β : Type*} [Fintype β] (m : β → ℝ) (f : (β → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (z + m) ∂(gNull β) =
      ∫⁻ w, f w * ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2)) ∂(gNull β) := by
  have hmap : ∫⁻ z, f (z + m) ∂(gNull β) = ∫⁻ w, f w ∂(gShift m) := by
    unfold gShift
    rw [lintegral_map hf (by fun_prop)]
  rw [hmap, gShift_eq_pi, pi_shift_density,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply, mul_comm]

end GwExponent.Algebra
