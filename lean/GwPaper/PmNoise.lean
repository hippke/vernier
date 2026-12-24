-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmNoise: independent noise adds in energy; the coherent merge gains `√2` in amplitude SNR

Source: paper Sect. 3.1 ("noise grows by √2") and Fig. 2a caption. For independent, square-integrable complex noise
amplitudes with `E X = 0`: `E|X+Y|² = E|X|² + E|Y|²`; with equal energies `σ²` and equal signal amplitudes `S` on the two halves,
the merged amplitude SNR is `|2S|/√(2σ²) = √2 |S|/σ`.

Proof plan:
* `noise_energy_add`: pointwise `‖X+Y‖² = ‖X‖² + ‖Y‖² + 2 Re(X conj Y)` (`Complex.sq_norm`, `Complex.normSq_add`,
  `Complex.mul_conj`); integrate (integrability: `MemLp.integrable_norm_rpow`/`MemLp.integrable_sq` for `‖X‖²`, and
  `X conj Y` integrable by Hölder `MemLp.integrable_mul` with `p = q = 2`); `∫ Re(X conj Y) = Re ∫ X conj Y`
  (`integral_re`); independence: `IndepFun.comp` with `starRingEnd ℂ` (measurable: `Complex.continuous_conj.measurable`)
  then `IndepFun.integral_fun_mul_eq_mul_integral` (works for `ℂ`), `= (∫ X)(∫ conj Y) = 0` by `hX0`.
* `merge_snr_sqrt2`: `noise_energy_add` gives `∫‖X+Y‖² = 2σ²`; `‖S+S‖ = 2‖S‖`; `√(2σ²) = √2 σ` (`Real.sqrt_mul`, `Real.sqrt_sq`);
  `field_simp`, `Real.sq_sqrt` (`√2 · √2 = 2`), `ring`.

Helper lemmas: `private` or prefix `pmNoise_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem noise_energy_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : IndepFun X Y P) (hX0 : ∫ ω, X ω ∂P = 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P = ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have hXi : Integrable (fun ω => ‖X ω‖ ^ 2) P := by
    simpa using hX.integrable_norm_pow'
  have hYi : Integrable (fun ω => ‖Y ω‖ ^ 2) P := by
    simpa using hY.integrable_norm_pow'
  have hYc : MemLp (fun ω => starRingEnd ℂ (Y ω)) 2 P :=
    hY.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ω => by simp))
  have hZ : Integrable (fun ω => X ω * starRingEnd ℂ (Y ω)) P := hX.integrable_mul hYc
  have hpt : ∀ ω, ‖X ω + Y ω‖ ^ 2 = ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2 + 2 * (X ω * starRingEnd ℂ (Y ω)).re := by
    intro ω
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have hre : Integrable (fun ω => (X ω * starRingEnd ℂ (Y ω)).re) P := hZ.re
  have hind : IndepFun X (fun ω => starRingEnd ℂ (Y ω)) P :=
    hXY.comp measurable_id Complex.continuous_conj.measurable
  have hmul : ∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hYc.aestronglyMeasurable]
    simp [hX0]
  have hreint : ∫ ω, (X ω * starRingEnd ℂ (Y ω)).re ∂P = 0 := by
    have h := integral_re hZ
    simp only [RCLike.re_to_complex] at h
    rw [h, hmul]; simp
  simp_rw [hpt]
  have hsum : Integrable (fun ω => ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) P := hXi.add hYi
  rw [integral_add hsum (hre.const_mul 2), integral_add hXi hYi, integral_const_mul, hreint]
  ring

theorem merge_snr_sqrt2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : IndepFun X Y P) (hX0 : ∫ ω, X ω ∂P = 0) (σ : ℝ) (hσ : 0 < σ)
    (hXσ : ∫ ω, ‖X ω‖ ^ 2 ∂P = σ ^ 2) (hYσ : ∫ ω, ‖Y ω‖ ^ 2 ∂P = σ ^ 2) (S : ℂ) :
    ‖S + S‖ / √(∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P) = √2 * (‖S‖ / σ) := by
  rw [noise_energy_add hX hY hXY hX0, hXσ, hYσ]
  have h2 : σ ^ 2 + σ ^ 2 = 2 * σ ^ 2 := by ring
  rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
  have hS : ‖S + S‖ = 2 * ‖S‖ := by
    rw [← two_mul, norm_mul]; simp
  rw [hS]
  have hs2 : (0:ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

end GwPaper.Pm
