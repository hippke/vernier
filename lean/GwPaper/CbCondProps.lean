-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Cb: mean, second moment and domination of the conditional expectation

Context: finite measure `Q` on `Ω₀`, measurable `S : Ω₀ → Y`, measurable `T` with `0 ≤ T ≤ B`, and a measurable
`φ : Y → [0, B]` with the defining identity
`hφ : ∀ χ measurable ≥ 0, ∫⁻ ofReal(φ) χ d(Q.map S) = ∫⁻ ofReal(T) (χ ∘ S) dQ` (from `cb_condExp_obs`).
Then: `∫ φ d(Q.map S) = ∫ T dQ`; `∫ φ² d(Q.map S) ≤ ∫ T² dQ` (Jensen / Cauchy-Schwarz); and if
`T ≤ F ∘ S` `Q`-a.e. for a measurable `F ≥ 0`, then `φ ≤ F` `(Q.map S)`-a.e.

## Proof plan
* `cb_condExp_integral`: `χ = 1` in `hφ`; both integrals are of non-negative bounded functions, so
  `integral_eq_lintegral_of_nonneg_ae` on both sides (`Q.map S` finite: `Measure.map` of a finite measure,
  `isFiniteMeasure_map`), then `congrArg ENNReal.toReal`.
* `cb_condExp_sq_le`: `χ = ofReal ∘ φ` in `hφ`: `∫ φ² dμ = ∫ T · (φ ∘ S) dQ` (after `ENNReal.ofReal_mul`,
  `toReal`). Cauchy-Schwarz (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`, or the elementary
  `GWCeiling.cauchy_schwarz_integral` pattern): `∫ T (φ∘S) ≤ √(∫ T²) √(∫ (φ∘S)²) = √(∫T²) √(∫ φ² dμ)`
  (`integral_map`). With `A = ∫ φ² dμ ≥ 0`: `A ≤ √(∫T²) √A` gives `A ≤ ∫ T²` (case `A = 0` trivial; else divide
  by `√A`; or square: `A² ≤ (∫T²) A`). All functions bounded on a finite measure space: integrable
  (`Integrable.of_bound`/`integrable_of_forall_fin_meas_le`... use `MeasureTheory.Integrable.mono'` with constants).
* `cb_condExp_le`: `s := {y | F y < φ y}` measurable; `χ = s.indicator 1`:
  `∫⁻_s ofReal φ dμ = ∫⁻ ofReal T · 1_s(S) dQ ≤ ∫⁻ ofReal (F ∘ S) · 1_s(S) dQ = ∫⁻_s ofReal F dμ`
  (`lintegral_map`, `hTF`). On `s` we have `F < φ ≤ B`, so both sides are finite; hence
  `∫⁻_s (ofReal φ - ofReal F) dμ ≤ 0` (`lintegral_sub`), so `ofReal φ = ofReal F` a.e. on `s`, i.e. `μ s = 0`
  (on `s`, `ofReal F < ofReal φ` strictly because `0 ≤ F`). Conclude with `ae_iff`/`measure_zero_iff_ae_nmem`.
-/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

variable {Ω₀ Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Y]
  {Q : Measure Ω₀} [IsFiniteMeasure Q] {S : Ω₀ → Y} {T : Ω₀ → ℝ} {B : ℝ} {φ : Y → ℝ}

private lemma cbcp_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (h0 x)]; exact hC x))

private lemma cbcp_lint {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ENNReal.ofReal (∫ x, f x ∂ν) :=
  (ofReal_integral_eq_lintegral_ofReal (cbcp_integrable hf h0 hC)
    (Filter.Eventually.of_forall h0)).symm

theorem cb_condExp_integral (hS : Measurable S) (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) (hTB : ∀ ω, T ω ≤ B)
    (hφm : Measurable φ) (hφB : ∀ y, 0 ≤ φ y ∧ φ y ≤ B)
    (hφ : ∀ χ : Y → ℝ≥0∞, Measurable χ →
      ∫⁻ y, ENNReal.ofReal (φ y) * χ y ∂(Q.map S) = ∫⁻ ω, ENNReal.ofReal (T ω) * χ (S ω) ∂Q) :
    ∫ y, φ y ∂(Q.map S) = ∫ ω, T ω ∂Q := by
  haveI : IsFiniteMeasure (Q.map S) := Measure.isFiniteMeasure_map Q S
  have h := hφ (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [cbcp_lint hφm (fun y => (hφB y).1) (fun y => (hφB y).2),
    cbcp_lint hT hT0 hTB] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y => (hφB y).1)
    (integral_nonneg hT0)).mp h

theorem cb_condExp_sq_le (hS : Measurable S) (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) (hTB : ∀ ω, T ω ≤ B)
    (hφm : Measurable φ) (hφB : ∀ y, 0 ≤ φ y ∧ φ y ≤ B)
    (hφ : ∀ χ : Y → ℝ≥0∞, Measurable χ →
      ∫⁻ y, ENNReal.ofReal (φ y) * χ y ∂(Q.map S) = ∫⁻ ω, ENNReal.ofReal (T ω) * χ (S ω) ∂Q) :
    ∫ y, φ y ^ 2 ∂(Q.map S) ≤ ∫ ω, T ω ^ 2 ∂Q := by
  haveI : IsFiniteMeasure (Q.map S) := Measure.isFiniteMeasure_map Q S
  have h := hφ (fun y => ENNReal.ofReal (φ y)) hφm.ennreal_ofReal
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => (hφB y).1
  have hφS : Measurable (fun ω => φ (S ω)) := hφm.comp hS
  have e1 : ∀ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (φ y) = ENNReal.ofReal (φ y * φ y) :=
    fun y => (ENNReal.ofReal_mul (hφ0 y)).symm
  have e2 : ∀ ω, ENNReal.ofReal (T ω) * ENNReal.ofReal (φ (S ω))
      = ENNReal.ofReal (T ω * φ (S ω)) := fun ω => (ENNReal.ofReal_mul (hT0 ω)).symm
  simp only [e1, e2] at h
  have hsq : ∀ y, φ y * φ y ≤ B * B := fun y =>
    mul_self_le_mul_self (hφ0 y) (hφB y).2
  have hTφ : ∀ ω, T ω * φ (S ω) ≤ B * B := fun ω =>
    mul_le_mul (hTB ω) (hφB _).2 (hφ0 _) (le_trans (hT0 ω) (hTB ω))
  have hm1 : Measurable (fun y => φ y * φ y) := hφm.mul hφm
  have hm2 : Measurable (fun ω => T ω * φ (S ω)) := hT.mul hφS
  rw [cbcp_lint hm1 (fun y => mul_nonneg (hφ0 y) (hφ0 y)) hsq,
    cbcp_lint hm2 (fun ω => mul_nonneg (hT0 ω) (hφ0 _)) hTφ] at h
  have h' : ∫ y, φ y * φ y ∂(Q.map S) = ∫ ω, T ω * φ (S ω) ∂Q :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y => mul_nonneg (hφ0 y) (hφ0 y))
      (integral_nonneg fun ω => mul_nonneg (hT0 ω) (hφ0 _))).mp h
  have hmap : ∫ y, φ y * φ y ∂(Q.map S) = ∫ ω, φ (S ω) * φ (S ω) ∂Q :=
    integral_map hS.aemeasurable hm1.aestronglyMeasurable
  have iT2 : Integrable (fun ω => T ω ^ 2) Q :=
    cbcp_integrable (hT.pow_const 2) (fun ω => sq_nonneg _)
      (C := B ^ 2) (fun ω => by
        rw [sq, sq]; exact mul_self_le_mul_self (hT0 ω) (hTB ω))
  have iφ2 : Integrable (fun ω => φ (S ω) * φ (S ω)) Q :=
    cbcp_integrable (hφS.mul hφS) (fun ω => mul_nonneg (hφ0 _) (hφ0 _))
      (fun ω => hsq (S ω))
  have iTφ : Integrable (fun ω => T ω * φ (S ω)) Q :=
    cbcp_integrable hm2 (fun ω => mul_nonneg (hT0 ω) (hφ0 _)) hTφ
  have hineq : ∫ ω, 2 * (T ω * φ (S ω)) ∂Q ≤ ∫ ω, (T ω ^ 2 + φ (S ω) * φ (S ω)) ∂Q :=
    integral_mono (iTφ.const_mul 2) (iT2.add iφ2) (fun ω => by
      nlinarith [sq_nonneg (T ω - φ (S ω))])
  rw [integral_const_mul, integral_add iT2 iφ2] at hineq
  have hA : ∫ y, φ y ^ 2 ∂(Q.map S) = ∫ y, φ y * φ y ∂(Q.map S) := by
    simp only [sq]
  rw [hA]
  linarith

theorem cb_condExp_le (hS : Measurable S) (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) (hTB : ∀ ω, T ω ≤ B)
    (hφm : Measurable φ) (hφB : ∀ y, 0 ≤ φ y ∧ φ y ≤ B)
    (hφ : ∀ χ : Y → ℝ≥0∞, Measurable χ →
      ∫⁻ y, ENNReal.ofReal (φ y) * χ y ∂(Q.map S) = ∫⁻ ω, ENNReal.ofReal (T ω) * χ (S ω) ∂Q)
    {F : Y → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (hTF : ∀ᵐ ω ∂Q, T ω ≤ F (S ω)) :
    ∀ᵐ y ∂(Q.map S), φ y ≤ F y := by
  classical
  haveI : IsFiniteMeasure (Q.map S) := Measure.isFiniteMeasure_map Q S
  set μ : Measure Y := Q.map S with hμ
  set s : Set Y := {y | F y < φ y} with hsdef
  have hs : MeasurableSet s := measurableSet_lt hF hφm
  have h := hφ (s.indicator 1) (measurable_one.indicator hs)
  have hind : ∀ (f : Y → ℝ≥0∞) y, f y * s.indicator 1 y = s.indicator f y := by
    intro f y
    by_cases hy : y ∈ s <;> simp [hy]
  have hindS : ∀ (f : Y → ℝ≥0∞) ω, f (S ω) * s.indicator 1 (S ω) = s.indicator f (S ω) := by
    intro f ω; exact hind f (S ω)
  have hL : ∫⁻ y, ENNReal.ofReal (φ y) * s.indicator 1 y ∂μ
      = ∫⁻ y in s, ENNReal.ofReal (φ y) ∂μ := by
    have : (fun y => ENNReal.ofReal (φ y) * s.indicator 1 y)
        = s.indicator (fun y => ENNReal.ofReal (φ y)) := funext (hind _)
    rw [this]
    exact lintegral_indicator hs _
  have hR : ∫⁻ ω, ENNReal.ofReal (T ω) * s.indicator 1 (S ω) ∂Q
      ≤ ∫⁻ y in s, ENNReal.ofReal (F y) ∂μ := by
    have e : ∫⁻ y in s, ENNReal.ofReal (F y) ∂μ
        = ∫⁻ ω, ENNReal.ofReal (F (S ω)) * s.indicator 1 (S ω) ∂Q := by
      rw [← lintegral_indicator hs, hμ,
        lintegral_map (hF.ennreal_ofReal.indicator hs) hS]
      refine lintegral_congr (fun ω => ?_)
      exact (hindS (fun y => ENNReal.ofReal (F y)) ω).symm
    rw [e]
    refine lintegral_mono_ae ?_
    filter_upwards [hTF] with ω hω
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hω) _
  rw [hL] at h
  have hle : ∫⁻ y in s, ENNReal.ofReal (φ y) ∂μ ≤ ∫⁻ y in s, ENNReal.ofReal (F y) ∂μ :=
    h.le.trans hR
  have hfin : ∫⁻ y in s, ENNReal.ofReal (F y) ∂μ ≠ ∞ := by
    have : ∫⁻ y in s, ENNReal.ofReal (F y) ∂μ ≤ ∫⁻ y in s, ENNReal.ofReal B ∂μ :=
      setLIntegral_mono measurable_const (fun y hy =>
        ENNReal.ofReal_le_ofReal (le_trans (le_of_lt hy) (hφB y).2))
    rw [setLIntegral_const] at this
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) this
  have hsplit : ∫⁻ y in s, ENNReal.ofReal (φ y) ∂μ
      = ∫⁻ y in s, ENNReal.ofReal (F y) ∂μ
        + ∫⁻ y in s, (ENNReal.ofReal (φ y) - ENNReal.ofReal (F y)) ∂μ := by
    rw [← lintegral_add_left hF.ennreal_ofReal]
    refine setLIntegral_congr_fun hs (fun y hy => ?_)
    exact (add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal (le_of_lt hy))).symm
  rw [hsplit] at hle
  have h0 : ∫⁻ y in s, (ENNReal.ofReal (φ y) - ENNReal.ofReal (F y)) ∂μ = 0 := by
    have := ENNReal.le_of_add_le_add_left hfin (hle.trans (add_zero _).symm.le)
    exact nonpos_iff_eq_zero.mp this
  have h1 := (setLIntegral_eq_zero_iff hs
    (hφm.ennreal_ofReal.sub hF.ennreal_ofReal)).mp h0
  filter_upwards [h1] with y hy
  by_contra hcon
  have hys : y ∈ s := not_le.mp hcon
  have := hy hys
  have hlt : ENNReal.ofReal (F y) < ENNReal.ofReal (φ y) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hF0 y) hys)).mpr hys
  exact absurd this (ne_of_gt (tsub_pos_of_lt hlt))

end GwPaper.Cr
