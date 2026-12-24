-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkVolGen: volume of a region between graphs in `ℝ³` (coordinates `f`, `fdot`, `fddot`)

`vol {f ∈ [a,b], fd ∈ [l₁(f), u₁(f)], fdd ∈ [l₂(f), u₂(f)]} = ∫_a^b (u₁ - l₁)(u₂ - l₂) df`.
Pattern: the proof of `cd_volume_Kbox` (CdVolK) for `Kbox` itself.

## Plan
* `MeasurableEquiv.piFinSuccAbove`/`volume_preserving_piFinSuccAbove` (or `MeasureTheory.volume_preserving_finTwoArrow`-style
  splitting `Fin 3 → ℝ ≃ ℝ × (Fin 2 → ℝ)`), `Measure.prod_apply`, `lintegral` over `f` of the area of the rectangle
  `[l₁, u₁] × [l₂, u₂]` (`Real.volume_Icc`, `Measure.pi_pi`), `ofReal_integral_eq_lintegral_ofReal` (continuous, non-negative
  integrand on `[a, b]`).
Expected 80-160 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ckvg_coord_mp :
    MeasurePreserving (fun u : Θ => (u 0, (u 1, u 2))) volume (volume.prod (volume.prod volume)) := by
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_finTwoArrow (volume : Measure ℝ))
  have h4 := h3.comp h2
  convert h4 using 1
  funext u
  simp [Function.comp, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  exact ⟨rfl, rfl⟩

theorem ck_vol_graph {a b : ℝ} (hab : a ≤ b) {l1 u1 l2 u2 : ℝ → ℝ} (hl1 : Continuous l1) (hu1 : Continuous u1)
    (hl2 : Continuous l2) (hu2 : Continuous u2) (h1 : ∀ f, l1 f ≤ u1 f) (h2 : ∀ f, l2 f ≤ u2 f) :
    volume {θ : Θ | θ 0 ∈ Icc a b ∧ θ 1 ∈ Icc (l1 (θ 0)) (u1 (θ 0)) ∧ θ 2 ∈ Icc (l2 (θ 0)) (u2 (θ 0))} =
      ENNReal.ofReal (∫ f in a..b, (u1 f - l1 f) * (u2 f - l2 f)) := by
  set S : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc (l1 p.1) (u1 p.1) ∧ p.2.2 ∈ Icc (l2 p.1) (u2 p.1)} with hS
  have hSc : IsClosed S := by
    have : S = ({p : ℝ × (ℝ × ℝ) | a ≤ p.1} ∩ {p | p.1 ≤ b}) ∩ (({p | l1 p.1 ≤ p.2.1} ∩ {p | p.2.1 ≤ u1 p.1}) ∩
        ({p | l2 p.1 ≤ p.2.2} ∩ {p | p.2.2 ≤ u2 p.1})) := by
      ext p; simp only [hS, mem_ofPred_eq, mem_Icc, mem_inter_iff]
    rw [this]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))).inter
      (((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
  have hset : {θ : Θ | θ 0 ∈ Icc a b ∧ θ 1 ∈ Icc (l1 (θ 0)) (u1 (θ 0)) ∧ θ 2 ∈ Icc (l2 (θ 0)) (u2 (θ 0))} =
      (fun u : Θ => (u 0, (u 1, u 2))) ⁻¹' S := rfl
  have hslice : ∀ x, Prod.mk x ⁻¹' S =
      if x ∈ Icc a b then Icc (l1 x) (u1 x) ×ˢ Icc (l2 x) (u2 x) else ∅ := by
    intro x
    ext q
    simp only [hS, mem_preimage, mem_ofPred_eq]
    split_ifs with h
    · simp only [mem_prod, h, true_and]
    · simp [h]
  rw [hset, ckvg_coord_mp.measure_preimage hSc.measurableSet.nullMeasurableSet,
    Measure.prod_apply hSc.measurableSet]
  simp_rw [hslice]
  have key : ∫⁻ x, (volume.prod volume) (if x ∈ Icc a b then Icc (l1 x) (u1 x) ×ˢ Icc (l2 x) (u2 x) else ∅) =
      ∫⁻ x in Icc a b, ENNReal.ofReal ((u1 x - l1 x) * (u2 x - l2 x)) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, if_pos hx, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith [h1 x])]
    · simp [hx]
  rw [key, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (by linarith [h1 x]) (by linarith [h2 x])

end GwPaper.Cr
