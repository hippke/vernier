-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoClip
import GwExponent.Algebra.YoGaussDens

/-!
# The clipped kernel is a Markov kernel with the stated density (package `YoClipKer`, part Yo)

Statements (`γ = N(0,1)`, `L > 0`):
* `∫ clip(y,-L,L) dγ = 0` (odd function, symmetric law);
* `∫ kerDens L b dγ = 1`; `clipKer L b` is a probability measure (ONE_BIT.md: "This is a probability kernel by
  symmetry");
* `clipKer L b = volume.withDensity (φ(y)(1 + sgn b · clip(y,-L,L)/L))` with `φ = gaussianPDFReal 0 1` (the density
  written in ONE_BIT.md);
* `simKer L x` is a probability measure; `kerDens`, the clip function and `1 + a clip` are `γ`-integrable.

Proof plan.
* `yo_integral_clipL`: `I := ∫ c dγ`. By `gaussianReal_map_neg` (`(gaussianReal 0 1).map (-·) = gaussianReal (-0) 1`,
  `neg_zero`) and `integral_map` (`measurable_neg.aemeasurable`, `(measurable_clipL L).aestronglyMeasurable`):
  `I = ∫ c(-y) dγ = -I` (`clipL_neg`, `integral_neg`), so `I = 0` (`linarith`).
* integrability: bounded measurable functions on a probability space: `Integrable.of_bound`-pattern
  (`Integrable.mono' (integrable_const C)` with `ae_of_all`, `clipL_abs_le`, `kerDens_le_two`).
* `yo_integral_kerDens`: `integral_add`, `integral_const`, `integral_mul_left`/`integral_div`, `yo_integral_clipL`.
* `yo_clipKer_isProb`: `isProbabilityMeasure_withDensity`-free route: `⟨by rw [withDensity_apply _ MeasurableSet.univ,
  Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ (kerDens_nonneg hL b)),
  yo_integral_kerDens hL b, ENNReal.ofReal_one]⟩`.
* `yo_clipKer_density`: `clipKer`, `gaussianReal_of_var_ne_zero 0 one_ne_zero`, `← withDensity_mul`, pointwise
  `ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)` (as in `yo_gaussianReal_eq_withDensity`).
* `yo_simKer_isProb`: `Measure.pi` of probability measures is a probability measure (`unfold simKer; infer_instance`
  after `have := fun j => yo_clipKer_isProb hL (x j)`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming

namespace GwExponent.Algebra

/-- A bounded measurable function is integrable for a probability measure. -/
private lemma yo_integrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Integrable f (gaussianReal 0 1) :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hC y)

theorem yo_integrable_clipL (L : ℝ) (hL : 0 ≤ L) : Integrable (clipL L) (gaussianReal 0 1) := by
  exact yo_integrable_of_bdd (measurable_clipL L) (clipL_abs_le hL)

theorem yo_integral_clipL {L : ℝ} (hL : 0 ≤ L) : ∫ y, clipL L y ∂(gaussianReal 0 1) = 0 := by
  have h : ∫ y, clipL L y ∂(gaussianReal 0 1) = ∫ y, clipL L y ∂((gaussianReal 0 1).map (fun y => -y)) := by
    rw [gaussianReal_map_neg, neg_zero]
  rw [integral_map measurable_neg.aemeasurable (measurable_clipL L).aestronglyMeasurable] at h
  simp only [clipL_neg hL, integral_neg] at h
  linarith

theorem yo_integrable_kerDens {L : ℝ} (hL : 0 < L) (b : Bool) :
    Integrable (kerDens L b) (gaussianReal 0 1) := by
  refine yo_integrable_of_bdd (measurable_kerDens L b) (C := 2) fun y => ?_
  rw [abs_of_nonneg (kerDens_nonneg hL b y)]; exact kerDens_le_two hL b y

theorem yo_integral_kerDens {L : ℝ} (hL : 0 < L) (b : Bool) :
    ∫ y, kerDens L b y ∂(gaussianReal 0 1) = 1 := by
  have hc := yo_integrable_clipL L hL.le
  unfold kerDens
  rw [integral_add (integrable_const _) ((hc.const_mul (sgn b)).div_const L)]
  simp [integral_div, integral_const_mul, yo_integral_clipL hL.le]

theorem yo_integrable_one_add_clip (L a : ℝ) (hL : 0 ≤ L) :
    Integrable (fun y => 1 + a * clipL L y) (gaussianReal 0 1) := by
  exact (integrable_const _).add ((yo_integrable_clipL L hL).const_mul a)

theorem yo_integral_one_add_clip (L a : ℝ) (hL : 0 ≤ L) :
    ∫ y, (1 + a * clipL L y) ∂(gaussianReal 0 1) = 1 := by
  rw [integral_add (integrable_const _) ((yo_integrable_clipL L hL).const_mul a)]
  simp [integral_const_mul, yo_integral_clipL hL]

theorem yo_clipKer_isProb {L : ℝ} (hL : 0 < L) (b : Bool) : IsProbabilityMeasure (clipKer L b) := by
  refine ⟨?_⟩
  unfold clipKer
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (yo_integrable_kerDens hL b)
      (ae_of_all _ (kerDens_nonneg hL b)),
    yo_integral_kerDens hL b, ENNReal.ofReal_one]

theorem yo_clipKer_density {L : ℝ} (hL : 0 < L) (b : Bool) :
    clipKer L b = volume.withDensity
      (fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y * (1 + sgn b * clipL L y / L))) := by
  clear hL
  unfold clipKer
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hm : Measurable fun y => ENNReal.ofReal (kerDens L b y) :=
    ENNReal.measurable_ofReal.comp (measurable_kerDens L b)
  rw [← withDensity_mul _ (measurable_gaussianPDF 0 1) hm]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF, kerDens]
  rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

theorem yo_simKer_isProb {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) (x : ι → Bool) :
    IsProbabilityMeasure (simKer L x) := by
  have := fun j => yo_clipKer_isProb hL (x j)
  unfold simKer
  infer_instance

end GwExponent.Algebra
