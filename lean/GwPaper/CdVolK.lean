-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdVolK: `volume Kbox = 5 (f₁³ - f₀³)/(3 τ³)` (package)

Mathematics: `Kbox = {20 ≤ f ≤ 1500, -f/τ ≤ fdot ≤ 0, 0 ≤ fddot ≤ 5 f/τ²}` (unfold `loC`, `hiC`); by Tonelli
`vol = ∫_{20}^{1500} (f/τ)(5 f/τ²) df = 5 (1500³ - 20³)/(3 τ³)`.

Plan.
1. `Kbox` as a preimage under the measurable equivalence `Fin 3 → ℝ ≃ ℝ × ℝ × ℝ`
   (`MeasurableEquiv.piFinSuccAbove` or `MeasurableEquiv.piFinTwo`-style; volume preserving:
   `MeasureTheory.volume_preserving_piFinSuccAbove`), giving
   `{(f, u, w) | f ∈ Icc 20 1500, u ∈ Icc (-f/τ) 0, w ∈ Icc 0 (5f/τ²)}`.
2. `MeasureTheory.Measure.prod_apply` twice (or `lintegral_prod` on the indicator) with the slice volumes
   `Real.volume_Icc`: inner `ofReal (5f/τ²)`, middle `ofReal (f/τ)` (both nonneg for `f ≥ 20`).
3. `∫⁻ f in Icc 20 1500, ofReal (5 f²/τ³) = ofReal (∫ …)` (`ofReal_integral_eq_lintegral_ofReal` on a compact interval),
   `integral_pow`/`intervalIntegral.integral_comp_mul_left`, `norm_num [fHi, fLo]`.
4. Also positivity and finiteness (`cd_volume_Kbox_pos`, `cd_volume_Kbox_ne_top`) from the closed form.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cdvk_tau_pos : 0 < tauSD := by unfold tauSD; norm_num

/-- The coordinate map `Θ → ℝ × (ℝ × ℝ)` is measure preserving. -/
private lemma cdvk_coord_mp :
    MeasurePreserving (fun u : Θ => (u 0, (u 1, u 2))) volume (volume.prod (volume.prod volume)) := by
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_finTwoArrow (volume : Measure ℝ))
  have h4 := h3.comp h2
  convert h4 using 1
  funext u
  simp [Function.comp, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.finTwoArrow]
  exact ⟨rfl, rfl⟩

/-- The box in coordinates. -/
private def cdvkS : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 ∈ Icc fLo fHi ∧ p.2.1 ∈ Icc (-(p.1 / tauSD)) 0 ∧ p.2.2 ∈ Icc 0 (5 * p.1 / tauSD ^ 2)}

private lemma cdvk_S_closed : IsClosed cdvkS := by
  unfold cdvkS
  have : {p : ℝ × (ℝ × ℝ) | p.1 ∈ Icc fLo fHi ∧ p.2.1 ∈ Icc (-(p.1 / tauSD)) 0 ∧
      p.2.2 ∈ Icc 0 (5 * p.1 / tauSD ^ 2)} =
      {p | fLo ≤ p.1} ∩ {p | p.1 ≤ fHi} ∩ ({p | -(p.1 / tauSD) ≤ p.2.1} ∩ {p | p.2.1 ≤ 0}) ∩
      ({p | 0 ≤ p.2.2} ∩ {p | p.2.2 ≤ 5 * p.1 / tauSD ^ 2}) := by
    ext p; simp only [mem_setOf_eq, mem_Icc, mem_inter_iff]; tauto
  rw [this]
  refine ((((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))

private lemma cdvk_Kbox_eq : Kbox = (fun u : Θ => (u 0, (u 1, u 2))) ⁻¹' cdvkS := by
  ext θ
  simp only [Kbox, cdvkS, mem_setOf_eq, mem_preimage, mem_Icc, Fin.forall_fin_succ, loC, hiC]
  simp

private lemma cdvk_slice (x : ℝ) :
    Prod.mk x ⁻¹' cdvkS =
      if x ∈ Icc fLo fHi then Icc (-(x / tauSD)) 0 ×ˢ Icc 0 (5 * x / tauSD ^ 2) else ∅ := by
  ext q
  simp only [cdvkS, mem_preimage, mem_setOf_eq]
  split_ifs with h
  · simp only [mem_prod, h, true_and]
  · simp [h]

private lemma cdvk_lintegral :
    volume Kbox = ∫⁻ x in Icc fLo fHi, ENNReal.ofReal (5 * x ^ 2 / tauSD ^ 3) := by
  rw [cdvk_Kbox_eq, cdvk_coord_mp.measure_preimage cdvk_S_closed.measurableSet.nullMeasurableSet,
    Measure.prod_apply cdvk_S_closed.measurableSet]
  simp_rw [cdvk_slice]
  have hτ := cdvk_tau_pos
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Icc fLo fHi
  · rw [indicator_of_mem hx, if_pos hx]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have hx0 : 0 ≤ x := le_trans (by norm_num [fLo]) hx.1
    rw [← ENNReal.ofReal_mul (by rw [zero_sub, neg_neg]; positivity)]
    congr 1
    have : x ≠ 0 := by have := hx.1; simp [fLo] at this; linarith
    field_simp
    ring
  · simp [hx]

theorem cd_volume_Kbox :
    volume Kbox = ENNReal.ofReal (5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) := by
  have hτ := cdvk_tau_pos
  rw [cdvk_lintegral, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [fLo, fHi])]
    have : (fun x : ℝ => 5 * x ^ 2 / tauSD ^ 3) = fun x => (5 / tauSD ^ 3) * x ^ 2 := by
      funext x; ring
    rw [this, intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · exact Filter.Eventually.of_forall fun x => by positivity

theorem cd_volume_Kbox_toReal :
    (volume Kbox).toReal = 5 * (fHi ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) := by
  rw [cd_volume_Kbox, ENNReal.toReal_ofReal]
  have := cdvk_tau_pos
  have : fLo ^ 3 ≤ fHi ^ 3 := by norm_num [fLo, fHi]
  have : 0 ≤ fHi ^ 3 - fLo ^ 3 := by linarith
  positivity

theorem cd_volume_Kbox_pos : 0 < (volume Kbox).toReal := by
  rw [cd_volume_Kbox_toReal]
  have := cdvk_tau_pos
  have : 0 < fHi ^ 3 - fLo ^ 3 := by norm_num [fLo, fHi]
  positivity

end GwPaper.Cr
