-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcCompleteMgf
import GwPaper.CcMgfDet

/-!
# CcComplete: completeness of the Laguerre system `{L_m^{(1)}}` in `L²(x e^{-x} dx)` (package)

Statement `cc_laguerre_complete`: if `f` is a.e.-strongly measurable on `(0, ∞)`, `∫ f² w < ∞` and
`∫ f L_m w = 0` for every `m`, then `f = 0` a.e. on `(0, ∞)`.

Source: design notes "Completeness" (mgf route); classical (e.g. Szegő, Orthogonal Polynomials, Thm 5.7.1).

## Proof plan
1. `CcCompleteMgf.cc_moments_vanish` then `cc_mgf_vanish`: `∫ f e^{tx} w = 0` for `|t| < 1/2`.
2. Define `μ± := (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (f± x * (x * exp (-x))))` with
   `f⁺ = max f 0`, `f⁻ = max (-f) 0` (or `posPart`/`negPart`). Both finite: `lintegral` of `ofReal` of an integrable
   function (`|f| w ≤ (f² w + w)/2`, CcLagBasic `cc_integrableOn_mul_of_sq` with `G = 1`) is finite
   (`Integrable.lintegral_lt_top` / `ofReal_integral_eq_lintegral_ofReal`); `isFiniteMeasure_withDensity_ofReal`.
3. For `t ∈ Ioo (-1/4) (1/4)`: `e^{t x}` is integrable under `μ±` (`integrable_withDensity_iff_integrable_smul₀`
   / `integrable_withDensity_iff`, bound `f± e^{tx} w ≤ |f| e^{|t| x} w`, `cc_integrableOn_abs_exp`), and
   `∫ e^{tx} dμ± = ∫_{Ioi 0} f± e^{tx} w` (`integral_withDensity_eq_integral_toReal_smul₀`, `ENNReal.toReal_ofReal`).
   Their difference is `∫ f e^{tx} w = 0` (`f = f⁺ - f⁻`, `integral_sub`).
4. `CcMgfDet.cc_measure_eq_of_mgf` (`δ = 1/4`) gives `μ⁺ = μ⁻`.
5. `withDensity_eq_iff_of_sigmaFinite` (densities AEMeasurable) gives `ofReal (f⁺ w) = ofReal (f⁻ w)` a.e. on `Ioi 0`,
   hence `f⁺ w = f⁻ w` (both `≥ 0`), hence `f⁺ = f⁻` where `w > 0` (all of `Ioi 0`), and since `min (f⁺, f⁻) = 0`
   both vanish: `f = f⁺ - f⁻ = 0` a.e. (`Filter.Eventually.mono`, `ae_restrict_mem measurableSet_Ioi`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma ccc_integrable_iff {ν : Measure ℝ} {u : ℝ → ℝ} (hm : AEMeasurable u ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ u x)
    (φ : ℝ → ℝ) :
    Integrable φ (ν.withDensity (fun x => ENNReal.ofReal (u x))) ↔ Integrable (fun x => u x * φ x) ν := by
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  refine integrable_congr (hnn.mono (fun x hx => ?_))
  simp [ENNReal.toReal_ofReal hx]

private lemma ccc_integral_eq {ν : Measure ℝ} {u : ℝ → ℝ} (hm : AEMeasurable u ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ u x)
    (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(ν.withDensity (fun x => ENNReal.ofReal (u x))) = ∫ x, u x * φ x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (hnn.mono (fun x hx => ?_))
  simp [ENNReal.toReal_ofReal hx]

theorem cc_laguerre_complete {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf2 : IntegrableOn (fun x => f x ^ 2 * x * Real.exp (-x)) (Ioi 0))
    (horth : ∀ m : ℕ, ∫ x in Ioi (0 : ℝ), f x * lagL m x * x * Real.exp (-x) = 0) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), f x = 0 := by
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hν
  have hmom := cc_moments_vanish hf hf2 horth
  set up : ℝ → ℝ := fun x => max (f x) 0 * (x * Real.exp (-x)) with hup
  set um : ℝ → ℝ := fun x => max (-f x) 0 * (x * Real.exp (-x)) with hum
  have hwpos : ∀ᵐ x ∂ν, 0 < x * Real.exp (-x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_pos hx (Real.exp_pos _)
  have hnnp : ∀ᵐ x ∂ν, 0 ≤ up x := by
    filter_upwards [hwpos] with x hx
    exact mul_nonneg (le_max_right _ _) hx.le
  have hnnm : ∀ᵐ x ∂ν, 0 ≤ um x := by
    filter_upwards [hwpos] with x hx
    exact mul_nonneg (le_max_right _ _) hx.le
  have hfm : AEMeasurable f ν := hf.aemeasurable
  have hwm : Measurable fun x : ℝ => x * Real.exp (-x) := by fun_prop
  have hmp : AEMeasurable up ν := (hfm.max aemeasurable_const).mul hwm.aemeasurable
  have hmm : AEMeasurable um ν := (hfm.neg.max aemeasurable_const).mul hwm.aemeasurable
  -- integrability of `u± e^{tx}`
  have hI : ∀ t : ℝ, |t| < 1 / 2 → Integrable (fun x => up x * Real.exp (t * x)) ν ∧
      Integrable (fun x => um x * Real.exp (t * x)) ν := by
    intro t ht
    have hint := cc_integrableOn_abs_exp hf hf2 ht
    have hmeasE : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) ν :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x)).aestronglyMeasurable
    have key : ∀ (u : ℝ → ℝ), AEMeasurable u ν → (∀ᵐ x ∂ν, |u x| ≤ |f x| * (x * Real.exp (-x))) →
        Integrable (fun x => u x * Real.exp (t * x)) ν := by
      intro u hu hb
      refine Integrable.mono' hint ?_ ?_
      · exact hu.aestronglyMeasurable.mul hmeasE
      · filter_upwards [hb, hwpos, ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 hx3
        have hx0 : (0 : ℝ) < x := hx3
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hE : Real.exp (t * x) ≤ Real.exp (|t| * x) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self t) hx0.le)
        calc |u x| * Real.exp (t * x) ≤ (|f x| * (x * Real.exp (-x))) * Real.exp (|t| * x) :=
              mul_le_mul hx1 hE (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
    refine ⟨key up hmp ?_, key um hmm ?_⟩
    · filter_upwards [hwpos] with x hx
      rw [hup]; simp only
      rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) hx.le)]
      exact mul_le_mul_of_nonneg_right (by rcases le_total (f x) 0 with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]) hx.le
    · filter_upwards [hwpos] with x hx
      rw [hum]; simp only
      rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) hx.le)]
      exact mul_le_mul_of_nonneg_right (by rcases le_total (f x) 0 with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]) hx.le
  have hup0 : Integrable up ν := by
    simpa using (hI 0 (by norm_num)).1
  have hum0 : Integrable um ν := by
    simpa using (hI 0 (by norm_num)).2
  haveI : IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (up x))) :=
    isFiniteMeasure_withDensity_ofReal hup0.2
  haveI : IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (um x))) :=
    isFiniteMeasure_withDensity_ofReal hum0.2
  have hmeq : ν.withDensity (fun x => ENNReal.ofReal (up x)) =
      ν.withDensity (fun x => ENNReal.ofReal (um x)) := by
    refine cc_measure_eq_of_mgf (δ := 1 / 4) (by norm_num) ?_ ?_ ?_
    · intro t ht
      have ht' : |t| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rw [ccc_integrable_iff hmp hnnp]
      exact (hI t ht').1
    · intro t ht
      have ht' : |t| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rw [ccc_integrable_iff hmm hnnm]
      exact (hI t ht').2
    · intro t ht
      have ht' : |t| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rw [ccc_integral_eq hmp hnnp, ccc_integral_eq hmm hnnm, ← sub_eq_zero, ← integral_sub (hI t ht').1 (hI t ht').2]
      have := cc_mgf_vanish hf hf2 hmom ht'
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
      simp only [hup, hum]
      rcases le_total (f x) 0 with h | h
      · simp [h, max_eq_right, max_eq_left]; ring
      · have : max (-f x) 0 = 0 := max_eq_right (by linarith)
        simp [h, this]; ring
  rw [withDensity_eq_iff_of_sigmaFinite hmp.ennreal_ofReal hmm.ennreal_ofReal] at hmeq
  filter_upwards [hmeq, hnnp, hnnm, hwpos] with x h1 h2 h3 h4
  rw [ENNReal.ofReal_eq_ofReal_iff h2 h3] at h1
  simp only [hup, hum] at h1
  have h5 : max (f x) 0 = max (-f x) 0 := mul_right_cancel₀ h4.ne' h1
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)] at h5; linarith
  · rw [max_eq_left h, max_eq_right (by linarith)] at h5; linarith

end GwPaper.Cr
