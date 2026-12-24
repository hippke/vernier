-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

open MeasureTheory Real Set

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

private lemma cb_fLo : fLo = 20 := rfl
private lemma cb_fHi : fHi = 1500 := rfl

private lemma cb_tauSD_pos : 0 < tauSD := by
  unfold tauSD; norm_num

private lemma cb_loC0 (θ : Θ) : loC 0 θ = fLo := by simp [loC]
private lemma cb_hiC0 (θ : Θ) : hiC 0 θ = fHi := by simp [hiC]
private lemma cb_loC1 (θ : Θ) : loC 1 θ = -(θ 0 / tauSD) := by simp [loC]
private lemma cb_hiC1 (θ : Θ) : hiC 1 θ = 0 := by simp [hiC]
private lemma cb_loC2 (θ : Θ) : loC 2 θ = 0 := by simp [loC]
private lemma cb_hiC2 (θ : Θ) : hiC 2 θ = 5 * θ 0 / tauSD ^ 2 := by simp [hiC]

/-- Membership in `Kbox` in coordinates. -/
private lemma cb_mem_iff (θ : Θ) : θ ∈ Kbox ↔
    (fLo ≤ θ 0 ∧ θ 0 ≤ fHi) ∧ (-(θ 0 / tauSD) ≤ θ 1 ∧ θ 1 ≤ 0) ∧
      (0 ≤ θ 2 ∧ θ 2 ≤ 5 * θ 0 / tauSD ^ 2) := by
  change (∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ) ↔ _
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [cb_loC0, cb_hiC0] at h0
    rw [cb_loC1, cb_hiC1] at h1
    rw [cb_loC2, cb_hiC2] at h2
    exact ⟨h0, h1, h2⟩
  · intro h i
    fin_cases i
    · show loC 0 θ ≤ θ 0 ∧ θ 0 ≤ hiC 0 θ
      rw [cb_loC0, cb_hiC0]; exact h.1
    · show loC 1 θ ≤ θ 1 ∧ θ 1 ≤ hiC 1 θ
      rw [cb_loC1, cb_hiC1]; exact h.2.1
    · show loC 2 θ ≤ θ 2 ∧ θ 2 ≤ hiC 2 θ
      rw [cb_loC2, cb_hiC2]; exact h.2.2

/-- Lower corner of a box containing `Kbox`. -/
private def cbLo : Θ := ![fLo, -(fHi / tauSD), 0]
/-- Upper corner of a box containing `Kbox`. -/
private def cbHi : Θ := ![fHi, 0, 5 * fHi / tauSD ^ 2]

private lemma cb_kbox_subset_Icc : Kbox ⊆ Icc cbLo cbHi := by
  intro θ hθ
  rw [cb_mem_iff] at hθ
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := hθ
  have q1 : θ 0 / tauSD ≤ fHi / tauSD := div_le_div_of_nonneg_right b cb_tauSD_pos.le
  have q2 : 5 * θ 0 / tauSD ^ 2 ≤ 5 * fHi / tauSD ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨Pi.le_def.2 fun i => ?_, Pi.le_def.2 fun i => ?_⟩
  · fin_cases i
    · simp [cbLo]; linarith
    · simp [cbLo]; linarith
    · simp [cbLo]; linarith
  · fin_cases i
    · simp [cbHi]; linarith
    · simp [cbHi]; linarith
    · simp [cbHi]; linarith

theorem cbKbox_closed : IsClosed Kbox := by
  have hl : ∀ i : Fin 3, Continuous (fun θ : Θ => loC i θ) := by
    intro i; fin_cases i <;> simp [loC] <;> fun_prop
  have hh : ∀ i : Fin 3, Continuous (fun θ : Θ => hiC i θ) := by
    intro i; fin_cases i <;> simp [hiC] <;> fun_prop
  have hset : Kbox = ⋂ i : Fin 3, ({θ : Θ | loC i θ ≤ θ i} ∩ {θ : Θ | θ i ≤ hiC i θ}) := by
    ext θ
    simp [Kbox]
  rw [hset]
  refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
  · exact isClosed_le (hl i) (continuous_apply i)
  · exact isClosed_le (continuous_apply i) (hh i)

theorem cbKbox_measurable : MeasurableSet Kbox := by
  exact cbKbox_closed.measurableSet

theorem cbKbox_compact : IsCompact Kbox := by
  exact IsCompact.of_isClosed_subset isCompact_Icc cbKbox_closed cb_kbox_subset_Icc

theorem cbKbox_volume_ne_top : volume Kbox ≠ ⊤ := by
  exact cbKbox_compact.measure_lt_top.ne

/-- Inner box: `100 ≤ f ≤ 101`, `-(100/τ) ≤ fdot ≤ 0`, `0 ≤ fddot ≤ 500/τ²`. -/
private def cbA : Θ := ![100, -(100 / tauSD), 0]
private def cbB : Θ := ![101, 0, 500 / tauSD ^ 2]

private lemma cb_small_subset : Icc cbA cbB ⊆ Kbox := by
  intro θ hθ
  rw [Set.mem_Icc] at hθ
  obtain ⟨hl, hu⟩ := hθ
  have l0 : (100 : ℝ) ≤ θ 0 := by simpa [cbA] using Pi.le_def.1 hl 0
  have l1 : -(100 / tauSD) ≤ θ 1 := by simpa [cbA] using Pi.le_def.1 hl 1
  have l2 : (0 : ℝ) ≤ θ 2 := by simpa [cbA] using Pi.le_def.1 hl 2
  have u0 : θ 0 ≤ 101 := by simpa [cbB] using Pi.le_def.1 hu 0
  have u1 : θ 1 ≤ 0 := by simpa [cbB] using Pi.le_def.1 hu 1
  have u2 : θ 2 ≤ 500 / tauSD ^ 2 := by simpa [cbB] using Pi.le_def.1 hu 2
  have k1 : θ 0 / tauSD ≥ 100 / tauSD := div_le_div_of_nonneg_right l0 cb_tauSD_pos.le
  have k2 : 500 / tauSD ^ 2 ≤ 5 * θ 0 / tauSD ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [cb_mem_iff, cb_fLo, cb_fHi]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma cb_small_len : ∀ i, 0 < cbB i - cbA i := by
  intro i
  have h := div_pos (by norm_num : (0 : ℝ) < 100) cb_tauSD_pos
  have h2 := div_pos (by norm_num : (0 : ℝ) < 500) (pow_pos cb_tauSD_pos 2)
  fin_cases i
  · norm_num [cbA, cbB]
  · simp [cbA, cbB]
    all_goals first | linarith | exact cb_tauSD_pos | exact pow_pos cb_tauSD_pos 2
  · simp [cbA, cbB]
    all_goals first | linarith | exact cb_tauSD_pos | exact pow_pos cb_tauSD_pos 2

private lemma cb_small_volume : 0 < volume (Icc cbA cbB) := by
  rw [Real.volume_Icc_pi]
  apply pos_iff_ne_zero.2
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact (ENNReal.ofReal_pos.2 (cb_small_len i)).ne'

theorem cbKbox_volume_pos : 0 < volume Kbox := by
  exact lt_of_lt_of_le cb_small_volume (measure_mono cb_small_subset)

theorem cbKbox_toReal_pos : 0 < (volume Kbox).toReal := by
  exact ENNReal.toReal_pos cbKbox_volume_pos.ne' cbKbox_volume_ne_top

end GwPaper.Cr
