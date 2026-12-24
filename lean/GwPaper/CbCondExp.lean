-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Cb: conditional expectation given an observation, as a bounded function on the observation space

Generic tool used twice:
* upper bound: the K-average `G(ω) = vol⁻¹ ∫_K h(2F_θ(ω)) dθ` is a measurable function of `ω` but NOT a
  measurable function of the observed 2F field (product σ-algebra on `Θ → ℝ`); its conditional expectation
  `φ = E[G | obs0 X]`, realised on the observation space, is a measurable sub-density with the same mean and
  no larger second moment;
* monotonicity in `D`: the conditional expectation of `ψ(obs0 Z)` given the garbled observation is a test.

Statement: for a finite measure `Q`, a measurable `S : Ω₀ → Y` and a measurable `T` with `0 ≤ T ≤ B`, there is a
measurable `φ : Y → [0, B]` with `∫⁻ ofReal(φ) χ d(Q.map S) = ∫⁻ ofReal(T) (χ ∘ S) dQ` for every measurable
`χ ≥ 0`.

## Proof plan
* `ν := (Q.withDensity (fun ω => ENNReal.ofReal (T ω))).map S`, `μ := Q.map S` (both finite).
* `ν ≤ ENNReal.ofReal B • μ` on measurable sets (`Measure.map_apply`, `withDensity_apply`,
  `setLIntegral_mono` with `ofReal T ≤ ofReal B`, `setLIntegral_const`), hence `ν ≪ μ`
  (`Measure.AbsolutelyContinuous.mk` or `Measure.absolutelyContinuous_of_le_smul`).
* `ρ := ν.rnDeriv μ`; `Measure.withDensity_rnDeriv_eq ν μ hνμ : μ.withDensity ρ = ν`.
* `ρ ≤ ofReal B` `μ`-a.e.: for `s = {ρ > ofReal B}` (measurable, `Measure.measurable_rnDeriv`), if `μ s > 0` then
  `ν s = ∫⁻_s ρ dμ > ofReal B · μ s ≥ ν s` (strict because `μ s < ∞`; use `setLIntegral_lt_...` or
  `ae_le_of_forall_setLIntegral_le_of_sigmaFinite` with `∫⁻_s ρ dμ = ν s ≤ ∫⁻_s ofReal B dμ`).
* `φ y := min B (ρ y).toReal`: measurable; `0 ≤ φ ≤ B` (needs `hB`); `ENNReal.ofReal (φ y) = ρ y` `μ`-a.e.
  (on `ρ ≤ ofReal B < ⊤`: `ENNReal.ofReal_toReal`).
* Identity: `∫⁻ ofReal φ · χ dμ = ∫⁻ ρ · χ dμ` (`lintegral_congr_ae`) `= ∫⁻ χ dν`
  (`Measure.lintegral_rnDeriv_mul hνμ hχ.aemeasurable`, or `← lintegral_withDensity_eq_lintegral_mul₀`
  with `withDensity_rnDeriv_eq`) `= ∫⁻ χ ∘ S d(Q.withDensity ..)` (`lintegral_map hχ hS`)
  `= ∫⁻ ofReal T · χ ∘ S dQ` (`lintegral_withDensity_eq_lintegral_mul _ hT.ennreal_ofReal (hχ.comp hS)`).
-/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

theorem cb_condExp_obs {Ω₀ Y : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Y]
    (Q : Measure Ω₀) [IsFiniteMeasure Q] {S : Ω₀ → Y} (hS : Measurable S)
    {T : Ω₀ → ℝ} (hT : Measurable T) {B : ℝ} (hB : 0 ≤ B)
    (hT0 : ∀ ω, 0 ≤ T ω) (hTB : ∀ ω, T ω ≤ B) :
    ∃ φ : Y → ℝ, Measurable φ ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ B) ∧
      ∀ χ : Y → ℝ≥0∞, Measurable χ →
        ∫⁻ y, ENNReal.ofReal (φ y) * χ y ∂(Q.map S) = ∫⁻ ω, ENNReal.ofReal (T ω) * χ (S ω) ∂Q := by
  classical
  set μ : Measure Y := Q.map S with hμ
  set Qd : Measure Ω₀ := Q.withDensity (fun ω => ENNReal.ofReal (T ω)) with hQd
  set ν : Measure Y := Qd.map S with hν
  have hTe : Measurable (fun ω => ENNReal.ofReal (T ω)) := hT.ennreal_ofReal
  have hle : ∀ s, MeasurableSet s → ν s ≤ ENNReal.ofReal B * μ s := by
    intro s hs
    rw [hν, hμ, Measure.map_apply hS hs, Measure.map_apply hS hs, hQd,
      withDensity_apply _ (hS hs)]
    calc ∫⁻ ω in S ⁻¹' s, ENNReal.ofReal (T ω) ∂Q
        ≤ ∫⁻ ω in S ⁻¹' s, ENNReal.ofReal B ∂Q :=
          setLIntegral_mono measurable_const (fun ω _ => ENNReal.ofReal_le_ofReal (hTB ω))
      _ = ENNReal.ofReal B * Q (S ⁻¹' s) := by
          rw [setLIntegral_const, mul_comm]
  have hνμ : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk (fun s hs h0 => ?_)
    have := hle s hs
    rw [h0, mul_zero] at this
    exact nonpos_iff_eq_zero.mp this
  have hνfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have := hle Set.univ MeasurableSet.univ
    exact lt_of_le_of_lt this (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  set ρ : Y → ℝ≥0∞ := ν.rnDeriv μ with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv ν μ
  have hwd : μ.withDensity ρ = ν := Measure.withDensity_rnDeriv_eq ν μ hνμ
  have hae : ρ ≤ᵐ[μ] fun _ => ENNReal.ofReal B := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρm (fun s hs _ => ?_)
    rw [← withDensity_apply _ hs, hwd, setLIntegral_const]
    exact hle s hs
  refine ⟨fun y => min B (ρ y).toReal, ?_, ?_, ?_⟩
  · exact measurable_const.min hρm.ennreal_toReal
  · intro y
    exact ⟨le_min hB ENNReal.toReal_nonneg, min_le_left _ _⟩
  · intro χ hχ
    have h1 : ∀ᵐ y ∂μ, ENNReal.ofReal (min B (ρ y).toReal) = ρ y := by
      filter_upwards [hae] with y hy
      have hlt : ρ y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
      have : (ρ y).toReal ≤ B := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
        rwa [ENNReal.toReal_ofReal hB] at this
      rw [min_eq_right this, ENNReal.ofReal_toReal hlt]
    calc ∫⁻ y, ENNReal.ofReal (min B (ρ y).toReal) * χ y ∂μ
        = ∫⁻ y, ρ y * χ y ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [h1] with y hy
          rw [hy]
      _ = ∫⁻ y, χ y ∂(μ.withDensity ρ) :=
          (lintegral_withDensity_eq_lintegral_mul₀ hρm.aemeasurable hχ.aemeasurable).symm
      _ = ∫⁻ y, χ y ∂ν := by rw [hwd]
      _ = ∫⁻ ω, χ (S ω) ∂Qd := lintegral_map hχ hS
      _ = ∫⁻ ω, ENNReal.ofReal (T ω) * χ (S ω) ∂Q := by
          rw [hQd]
          exact lintegral_withDensity_eq_lintegral_mul _ hTe (hχ.comp hS)

end GwPaper.Cr
