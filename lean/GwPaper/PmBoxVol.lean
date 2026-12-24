-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmBoxVol: volume of the parameter box

Source: paper Sect. 2.1, box `f ∈ [20, 1500]`, `ḟ ∈ [-f/τ, 0]`, `f̈ ∈ [0, 5f/τ²]`:
`vol = ∫_{20}^{1500} (f/τ)(5f/τ²) df = 5(1500³ - 20³)/(3τ³)`.

Proof plan: the box is `{((f, ḟ), f̈) | (f, ḟ) ∈ B₂, f̈ ∈ [0, 5f/τ²]}` with `B₂ = {(f, ḟ) | f ∈ [20,1500], ḟ ∈ [-f/τ, 0]}`.
* Measurability: closed set (`IsClosed.measurableSet`; `isClosed_le` with continuous maps).
* Inner layer: `MeasureTheory.Measure.prod_apply`/`volume_regionBetween_eq_integral` on `(ℝ × ℝ) × ℝ` (`volume = volume.prod volume`):
  the closed version differs from `regionBetween` (open in the last coordinate) by a null set (`volume` of the graph of a
  measurable function is 0, or use the `Icc` variant `volume_regionBetween_eq_integral'` if available; otherwise compute with
  `Measure.prod_apply` and `Real.volume_Icc` slice by slice: `volume {f̈ | 0 ≤ f̈ ≤ 5f/τ²} = ofReal (5f/τ²)`).
  This gives `volume box = ∫⁻_{B₂} ofReal(5 p.1/τ²)`.
* Outer layer similarly: `∫⁻_{B₂} ofReal(5 f/τ²) = ∫⁻_{f ∈ [20,1500]} ofReal(f/τ) · ofReal(5f/τ²)`
  (`MeasureTheory.lintegral_prod`, `Measure.prod_apply`, `lintegral_indicator`, `setLIntegral_const`).
* `∫_{20}^{1500} 5f²/τ³ df = 5(1500³ - 20³)/(3τ³)` (`ofReal_integral_eq_lintegral_ofReal`, `integral_pow`, `norm_num`).
* `volume_box_real`: `measureReal`/`ENNReal.toReal_ofReal` with nonnegativity.

Helper lemmas: `private` or prefix `pmBox_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

private lemma pmBox_isClosed (τ : ℝ) : IsClosed (box τ) := by
  unfold box
  simp only [Set.setOf_and]
  refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem measurableSet_box (τ : ℝ) : MeasurableSet (box τ) := by
  exact (pmBox_isClosed τ).measurableSet

private lemma pmBox_slice (τ : ℝ) (p : ℝ × ℝ) :
    volume (Prod.mk p ⁻¹' box τ) =
      if (20 ≤ p.1 ∧ p.1 ≤ 1500) ∧ (-p.1 / τ ≤ p.2 ∧ p.2 ≤ 0) then ENNReal.ofReal (5 * p.1 / τ ^ 2) else 0 := by
  by_cases h : (20 ≤ p.1 ∧ p.1 ≤ 1500) ∧ (-p.1 / τ ≤ p.2 ∧ p.2 ≤ 0)
  · rw [if_pos h]
    have : Prod.mk p ⁻¹' box τ = Set.Icc 0 (5 * p.1 / τ ^ 2) := by
      ext z
      simp only [Set.mem_preimage, box, Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · intro hz; exact ⟨hz.2.2.2.2.1, hz.2.2.2.2.2⟩
      · intro hz; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2, hz.1, hz.2⟩
    rw [this, Real.volume_Icc, sub_zero]
  · rw [if_neg h]
    have : Prod.mk p ⁻¹' box τ = ∅ := by
      ext z
      simp only [Set.mem_preimage, box, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hz; exact h ⟨⟨hz.1, hz.2.1⟩, hz.2.2.1, hz.2.2.2.1⟩
    rw [this]; simp

private lemma pmBox_inner (τ : ℝ) (hτ : 0 < τ) (f : ℝ) :
    ∫⁻ d : ℝ, (if (20 ≤ f ∧ f ≤ 1500) ∧ (-f / τ ≤ d ∧ d ≤ 0) then ENNReal.ofReal (5 * f / τ ^ 2) else 0)
      = (Set.Icc (20:ℝ) 1500).indicator (fun f => ENNReal.ofReal (5 * f ^ 2 / τ ^ 3)) f := by
  by_cases hf : 20 ≤ f ∧ f ≤ 1500
  · have hf' : f ∈ Set.Icc (20:ℝ) 1500 := hf
    rw [Set.indicator_of_mem hf']
    have : (fun d : ℝ => if (20 ≤ f ∧ f ≤ 1500) ∧ (-f / τ ≤ d ∧ d ≤ 0) then ENNReal.ofReal (5 * f / τ ^ 2) else 0)
        = (Set.Icc (-f / τ) 0).indicator (fun _ => ENNReal.ofReal (5 * f / τ ^ 2)) := by
      ext d
      by_cases hd : -f / τ ≤ d ∧ d ≤ 0
      · rw [if_pos ⟨hf, hd⟩, Set.indicator_of_mem (show d ∈ Set.Icc (-f/τ) 0 from hd)]
      · rw [if_neg (fun h => hd h.2), Set.indicator_of_notMem (show d ∉ Set.Icc (-f/τ) 0 from hd)]
    rw [this, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    have hf0 : 0 ≤ f := by linarith [hf.1]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [zero_sub, neg_neg]
    field_simp
  · have hf' : f ∉ Set.Icc (20:ℝ) 1500 := hf
    rw [Set.indicator_of_notMem hf']
    have : ∀ d : ℝ, ¬ ((20 ≤ f ∧ f ≤ 1500) ∧ (-f / τ ≤ d ∧ d ≤ 0)) := fun d h => hf h.1
    simp only [this, if_false, lintegral_zero]

private lemma pmBox_outer (τ : ℝ) (hτ : 0 < τ) :
    ∫⁻ f in Set.Icc (20:ℝ) 1500, ENNReal.ofReal (5 * f ^ 2 / τ ^ 3)
      = ENNReal.ofReal (5 * (1500 ^ 3 - 20 ^ 3) / (3 * τ ^ 3)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (20:ℝ) ≤ 1500)]
    have : ∀ f : ℝ, 5 * f ^ 2 / τ ^ 3 = (5 / τ ^ 3) * f ^ 2 := fun f => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · filter_upwards with f
    positivity

theorem volume_box (τ : ℝ) (hτ : 0 < τ) :
    volume (box τ) = ENNReal.ofReal (5 * (1500 ^ 3 - 20 ^ 3) / (3 * τ ^ 3)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_box τ)]
  simp_rw [pmBox_slice]
  rw [Measure.volume_eq_prod, lintegral_prod]
  · simp_rw [pmBox_inner τ hτ]
    rw [lintegral_indicator measurableSet_Icc]
    exact pmBox_outer τ hτ
  · apply Measurable.aemeasurable
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    · simp only [Set.setOf_and]
      exact ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop))).inter
        ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop)))

theorem volume_box_real (τ : ℝ) (hτ : 0 < τ) :
    (volume (box τ)).toReal = 5 * (1500 ^ 3 - 20 ^ 3) / (3 * τ ^ 3) := by
  rw [volume_box τ hτ, ENNReal.toReal_ofReal]
  have : (0:ℝ) < 3 * τ ^ 3 := by positivity
  apply div_nonneg <;> norm_num <;> positivity

end GwPaper.Pm
