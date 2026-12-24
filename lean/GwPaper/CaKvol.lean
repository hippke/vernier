-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs

/-!
# Ca: the box `Kbox` is compact with positive finite volume; the priors are probability measures

**Plan.** `loC i`, `hiC i` are continuous (affine in `θ 0`; `fin_cases i` / `split_ifs`), so `Kbox` is closed
(`isClosed_iInter`, `isClosed_le`); it lies in the product box
`B = Icc 20 1500 × Icc (-1500/τ) 0 × Icc 0 (7500/τ²)` (`Set.pi univ`), hence bounded and compact
(`Metric.isCompact_of_isClosed_isBounded`), `volume Kbox ≤ volume B < ∞` (`Real.volume_pi_Icc`-type,
`measure_mono`). Positivity: `Kbox ⊇ Icc 100 200 × Icc (-100/τ) 0 × Icc 0 (500/τ²)` (check the constraints:
`-f/τ ≤ -100/τ` and `5f/τ² ≥ 500/τ²` for `f ≥ 100`), whose volume is a positive product
(`Measure.pi_pi`, `Real.volume_Icc`). `unifK`: `(volume K)⁻¹ • volume.restrict K` has mass `1`
(`ENNReal.inv_mul_cancel`); `unifC`: `Real.volume_Icc`, `1 - 0 = 1`; `eta4`: `Measure.pi` instance.
About 120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Continuity of the lower constraint. -/
theorem ca_loC_cont (i : Fin 3) : Continuous (loC i) := by
  unfold loC
  split_ifs <;> fun_prop

/-- Continuity of the upper constraint. -/
theorem ca_hiC_cont (i : Fin 3) : Continuous (hiC i) := by
  unfold hiC
  split_ifs <;> fun_prop

theorem ca_Kbox_closed : IsClosed Kbox := by
  have : Kbox = ⋂ i, ({θ : Θ | loC i θ ≤ θ i} ∩ {θ : Θ | θ i ≤ hiC i θ}) := by
    ext θ
    simp [Kbox]
  rw [this]
  refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
  · exact isClosed_le (ca_loC_cont i) (continuous_apply i)
  · exact isClosed_le (continuous_apply i) (ca_hiC_cont i)

/-- The six scalar constraints of a point of `Kbox`. -/
theorem ca_Kbox_facts {θ : Θ} (h : θ ∈ Kbox) :
    20 ≤ θ 0 ∧ θ 0 ≤ 1500 ∧ -(θ 0 / tauSD) ≤ θ 1 ∧ θ 1 ≤ 0 ∧ 0 ≤ θ 2 ∧
      θ 2 ≤ 5 * θ 0 / tauSD ^ 2 := by
  have h' : ∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ := h
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  simp [loC, hiC, fLo, fHi] at h0 h1 h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

theorem ca_tauSD_pos : 0 < tauSD := by
  unfold tauSD
  positivity

/-- `Kbox` lies in the outer product box. -/
theorem ca_Kbox_sub_outer :
    Kbox ⊆ Icc (![20, -(1500 / tauSD), 0] : Θ) ![1500, 0, 7500 / tauSD ^ 2] := by
  intro θ hθ
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := ca_Kbox_facts hθ
  have htau := ca_tauSD_pos
  have c1 : θ 0 / tauSD ≤ 1500 / tauSD := by gcongr
  have c2 : 5 * θ 0 / tauSD ^ 2 ≤ 5 * 1500 / tauSD ^ 2 := by gcongr
  refine ⟨?_, ?_⟩ <;> rw [Pi.le_def] <;> intro i <;> fin_cases i <;> simp <;> linarith

theorem ca_Kbox_compact : IsCompact Kbox := by
  exact IsCompact.of_isClosed_subset isCompact_Icc ca_Kbox_closed ca_Kbox_sub_outer

theorem ca_Kbox_measurable : MeasurableSet Kbox := by
  exact ca_Kbox_closed.measurableSet

/-- The inner box `Icc 100 200 × Icc (-100/τ) 0 × Icc 0 (500/τ²)` lies in `Kbox`. -/
theorem ca_inner_sub_Kbox :
    Icc (![100, -(100 / tauSD), 0] : Θ) ![200, 0, 500 / tauSD ^ 2] ⊆ Kbox := by
  intro θ hθ
  have ha : (![100, -(100 / tauSD), 0] : Θ) ≤ θ := hθ.1
  have hb : θ ≤ (![200, 0, 500 / tauSD ^ 2] : Θ) := hθ.2
  have a0 : (100 : ℝ) ≤ θ 0 := by simpa using ha 0
  have a1 : -(100 / tauSD) ≤ θ 1 := by simpa using ha 1
  have a2 : (0 : ℝ) ≤ θ 2 := by simpa using ha 2
  have b0 : θ 0 ≤ 200 := by simpa using hb 0
  have b1 : θ 1 ≤ 0 := by simpa using hb 1
  have b2 : θ 2 ≤ 500 / tauSD ^ 2 := by simpa using hb 2
  have htau := ca_tauSD_pos
  have c1 : 100 / tauSD ≤ θ 0 / tauSD := by gcongr
  have c2 : 500 / tauSD ^ 2 ≤ 5 * θ 0 / tauSD ^ 2 := by
    have : 5 * 100 / tauSD ^ 2 ≤ 5 * θ 0 / tauSD ^ 2 := by gcongr
    have e : (500 : ℝ) / tauSD ^ 2 = 5 * 100 / tauSD ^ 2 := by norm_num
    linarith
  have hθK : ∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ := by
    intro i
    fin_cases i
    · simp [loC, hiC, fLo, fHi]
      constructor <;> linarith
    · simp [loC, hiC]
      constructor <;> linarith
    · simp [loC, hiC]
      constructor <;> linarith
  exact hθK

/-- The volume of `Kbox` is positive. -/
theorem ca_volK_pos : 0 < volume Kbox := by
  refine lt_of_lt_of_le ?_ (measure_mono ca_inner_sub_Kbox)
  rw [volume_Icc_pi, Fin.prod_univ_three]
  refine pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    show (0 : ℝ) < 200 - 100
    norm_num
  · apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    show (0 : ℝ) < 0 - -(100 / tauSD)
    have : 0 < 100 / tauSD := div_pos (by norm_num) ca_tauSD_pos
    linarith
  · apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    show (0 : ℝ) < 500 / tauSD ^ 2 - 0
    have : 0 < 500 / tauSD ^ 2 := div_pos (by norm_num) (pow_pos ca_tauSD_pos 2)
    linarith

theorem ca_volK_lt_top : volume Kbox < ∞ := by
  exact ca_Kbox_compact.measure_lt_top

theorem ca_unifK_prob : IsProbabilityMeasure unifK := by
  constructor
  simp only [unifK, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  exact ENNReal.inv_mul_cancel ca_volK_pos.ne' ca_volK_lt_top.ne

theorem ca_unifC_prob : IsProbabilityMeasure unifC := by
  constructor
  simp [unifC, Real.volume_Icc]

theorem ca_eta4_prob : IsProbabilityMeasure eta4 := by
  unfold eta4
  infer_instance

end GwPaper.Cr
