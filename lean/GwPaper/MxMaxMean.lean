-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs
import GwPaper.MxChi4Moments

/-!
# MxMaxMean — the maximum of two independent χ²₄: mean ≥ maxMeanLB, second moment ≤ 96

**Statements.** For independent `X, X'` with law `χ²₄`:
* `max(X, X')` is integrable and `E max(X, X') ≥ maxMeanLB = 4 + 3 (1 - (5/2)e^{-3/2}) (4 e^{-3})`
  (≈ 4.264; the exact value is 11/2);
* `max(X, X')` is in `L²` and `E max(X, X')² ≤ 96`.

**Proof plan.**
* A.s. `X, X' ≥ 0` (`mx_chi4_nonneg` transported by `ae_map_iff`/`ae_of_ae_map`, `hX.aemeasurable`).
* Pointwise (where `X ≥ 0`): `max(X, X') ≥ X + 3 · 1{X ≤ 3} · 1{X' > 6}` (`Set.indicator`; case split: if both
  indicators are 1 then `max ≥ X' > 6 ≥ X + 3`; otherwise `max ≥ X`).
* `E[1{X ≤ 3} 1{X' > 6}] = P(X ∈ Iic 3 ∩ …) = P(X ≤ 3) P(X' > 6)` (`IndepFun.measure_inter_preimage_eq_mul`,
  `integral_indicator_one`/`integral_indicator`, `measureReal_def`), each from `mx_chi4_cdf`, `mx_chi4_tail` via
  `Measure.map_apply`. `E X = 4` from `integral_map` and `mx_chi4_mean`.
* `integral_mono_ae` with integrability of the lower bound (`Integrable.add`, bounded indicator) and of `max`
  (`|max(X,X')| ≤ |X| + |X'|`, `Integrable.mono'`). Unfold `maxMeanLB`; `norm_num` for `exp(-6/2) (1 + 6/2) = 4 e^{-3}`.
* Second moment: a.s. `0 ≤ max ≤ X + X'`, so `max² ≤ (X + X')² ≤ 2X² + 2X'²`; `E X² = 24` (`integral_map`,
  `mx_chi4_second`), giving `≤ 96`. `MemLp _ 2`: `memLp_two_iff_integrable_sq` with `Integrable.mono'`.


-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma mxm_moments {X : Ω → ℝ} (hX : Measurable X) (hl : P.map X = GwQ1.chi2 1) :
    Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ∂P = 4 ∧ ∫ ω, X ω ^ 2 ∂P = 24 := by
  have h1 : Integrable (fun x : ℝ => x) (P.map X) := by rw [hl]; exact mx_chi4_integrable
  have h2 : Integrable (fun x : ℝ => x ^ 2) (P.map X) := by rw [hl]; exact mx_chi4_integrable_sq
  refine ⟨(integrable_map_measure (g := fun x : ℝ => x) aestronglyMeasurable_id
      hX.aemeasurable).1 h1,
    (integrable_map_measure (g := fun x : ℝ => x ^ 2) (by fun_prop) hX.aemeasurable).1 h2, ?_, ?_⟩
  · rw [← integral_map (φ := X) (f := fun x : ℝ => x) hX.aemeasurable aestronglyMeasurable_id, hl]
    exact mx_chi4_mean
  · rw [← integral_map (φ := X) (f := fun x : ℝ => x ^ 2) hX.aemeasurable (by fun_prop), hl]
    exact mx_chi4_second

private lemma mxm_nonneg {X : Ω → ℝ} (hX : Measurable X) (hl : P.map X = GwQ1.chi2 1) :
    ∀ᵐ ω ∂P, 0 ≤ X ω := by
  have := mx_chi4_nonneg
  rw [← hl] at this
  exact ae_of_ae_map hX.aemeasurable this

private lemma mxm_real {X : Ω → ℝ} (hX : Measurable X) (hl : P.map X = GwQ1.chi2 1) {s : Set ℝ}
    (hs : MeasurableSet s) : P.real (X ⁻¹' s) = (GwQ1.chi2 1).real s := by
  rw [measureReal_def, measureReal_def, ← hl, Measure.map_apply hX hs]

theorem mx_max_mean_lb {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X')
    (hind : IndepFun X X' P) (hl : P.map X = GwQ1.chi2 1) (hl' : P.map X' = GwQ1.chi2 1) :
    Integrable (fun ω => max (X ω) (X' ω)) P ∧ maxMeanLB ≤ ∫ ω, max (X ω) (X' ω) ∂P := by
  obtain ⟨hi, -, hm, -⟩ := mxm_moments hX hl
  obtain ⟨hi', -, -, -⟩ := mxm_moments hX' hl'
  have hmax : Integrable (fun ω => max (X ω) (X' ω)) P := by
    refine (hi.norm.add hi'.norm).mono' (hX.max hX').aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rcases max_choice (X ω) (X' ω) with h | h <;> rw [h]
    · have := abs_nonneg (X' ω); linarith
    · have := abs_nonneg (X ω); linarith
  refine ⟨hmax, ?_⟩
  set A : Set Ω := X ⁻¹' Set.Iic 3 ∩ X' ⁻¹' Set.Ioi 6 with hA
  have hAm : MeasurableSet A := (hX measurableSet_Iic).inter (hX' measurableSet_Ioi)
  have hind1 : Integrable (A.indicator (fun _ => (3 : ℝ))) P :=
    (integrable_const (3 : ℝ)).indicator hAm
  have hlow : Integrable (fun ω => X ω + A.indicator (fun _ => (3 : ℝ)) ω) P := hi.add hind1
  have hle : (fun ω => X ω + A.indicator (fun _ => (3 : ℝ)) ω) ≤ᵐ[P] fun ω => max (X ω) (X' ω) := by
    filter_upwards [mxm_nonneg hX hl] with ω h0
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have h1 : X ω ≤ 3 := hω.1
      have h2 : 6 < X' ω := hω.2
      have := le_max_right (X ω) (X' ω)
      linarith
    · rw [Set.indicator_of_notMem hω]
      have := le_max_left (X ω) (X' ω)
      linarith
  have hint := integral_mono_ae hlow hmax hle
  have hP : P.real A = (1 - Real.exp (-(3 : ℝ) / 2) * (1 + 3 / 2)) * (Real.exp (-(6 : ℝ) / 2) * (1 + 6 / 2)) := by
    rw [measureReal_def, hA, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Ioi,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, mxm_real hX hl measurableSet_Iic,
      mxm_real hX' hl' measurableSet_Ioi, mx_chi4_cdf (by norm_num), mx_chi4_tail (by norm_num)]
  have hI : ∫ ω, A.indicator (fun _ => (3 : ℝ)) ω ∂P = 3 * P.real A := by
    rw [integral_indicator hAm]
    simp [Measure.real, mul_comm]
  rw [integral_add hi hind1, hI, hm, hP] at hint
  refine le_trans (le_of_eq ?_) hint
  unfold maxMeanLB
  have e1 : Real.exp (-(6 : ℝ) / 2) = Real.exp (-3) := by norm_num
  rw [e1]
  ring

theorem mx_max_second_le {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X')
    (hl : P.map X = GwQ1.chi2 1) (hl' : P.map X' = GwQ1.chi2 1) :
    MemLp (fun ω => max (X ω) (X' ω)) 2 P ∧ ∫ ω, (max (X ω) (X' ω)) ^ 2 ∂P ≤ 96 := by
  obtain ⟨-, hi, -, hs⟩ := mxm_moments hX hl
  obtain ⟨-, hi', -, hs'⟩ := mxm_moments hX' hl'
  have hn := mxm_nonneg hX hl
  have hn' := mxm_nonneg hX' hl'
  have hbd : ∀ᵐ ω ∂P, (max (X ω) (X' ω)) ^ 2 ≤ 2 * X ω ^ 2 + 2 * X' ω ^ 2 := by
    filter_upwards [hn, hn'] with ω h0 h0'
    have hm0 : 0 ≤ max (X ω) (X' ω) := le_max_of_le_left h0
    have hm1 : max (X ω) (X' ω) ≤ X ω + X' ω := max_le (by linarith) (by linarith)
    nlinarith [sq_nonneg (X ω - X' ω)]
  have hsum : Integrable (fun ω => 2 * X ω ^ 2 + 2 * X' ω ^ 2) P :=
    (hi.const_mul 2).add (hi'.const_mul 2)
  have hint : Integrable (fun ω => (max (X ω) (X' ω)) ^ 2) P := by
    refine hsum.mono' ((hX.max hX').pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hbd] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h
  refine ⟨(memLp_two_iff_integrable_sq (hX.max hX').aestronglyMeasurable).2 hint, ?_⟩
  have := integral_mono_ae hint hsum hbd
  rw [integral_add (hi.const_mul 2) (hi'.const_mul 2), integral_const_mul, integral_const_mul, hs,
    hs'] at this
  linarith

end GwPaper.Mx
