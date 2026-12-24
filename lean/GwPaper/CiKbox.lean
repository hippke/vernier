-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs

/-!
# CiKbox: the parameter box `K` is closed, has finite positive volume; the uniform laws are probability measures
(package of part Ci)

Statements:
* `ci_kbox_closed`, `ci_kbox_measurable`: `K` is closed, hence measurable.
* `ci_kbox_subset_box`: `K ⊆ [20,1500] × [-1500/τ, 0] × [0, 7500/τ²]` (as `Set.pi univ`).
* `ci_open_box_subset`: the open box `(100,200) × (-100/τ, 0) × (0, 500/τ²)` lies in `K`.
* `ci_kbox_vol_ne_zero`, `ci_kbox_vol_ne_top`: `0 < vol K < ∞`.
* `ci_unifK_isProb`, `ci_unifK_ae_mem`: `unifK` is a probability measure carried by `K`.
* `ci_unifC_isProb`: `unifC = Lebesgue on [0,1]` is a probability measure.

## Proof plan
* `ci_kbox_closed`: `Kbox = ⋂ i, ({θ | loC i θ ≤ θ i} ∩ {θ | θ i ≤ hiC i θ})` (`ext; simp [Kbox, forall_and]`);
  `isClosed_iInter` and `isClosed_le` with continuity of `loC i`, `hiC i`, `θ ↦ θ i` (unfold, `split_ifs`,
  `continuous_const`, `(continuous_apply 0).div_const`, `fun_prop`). `ci_kbox_measurable := ci_kbox_closed.measurableSet`.
* `ci_kbox_subset_box`: intro `θ hθ`, `have := hθ 0; have := hθ 1; have := hθ 2`, `simp [loC, hiC]` at them,
  `Set.mem_pi`, `fin_cases i`, bounds by `linarith` / `div_le_div_of_nonneg_right` with `tauSD > 0`
  (`unfold tauSD; norm_num`).
* `ci_open_box_subset`: for each `i` (`fin_cases`), e.g. `-(θ 0/τ) ≤ -100/τ < θ 1` from `θ 0 > 100`
  (`div_le_div_of_nonneg_right`), `θ 2 < 500/τ² ≤ 5 θ 0/τ²`.
* `ci_kbox_vol_ne_top`: `measure_mono ci_kbox_subset_box`, `Real.volume_pi_Icc`-type lemma
  (`MeasureTheory.Measure.pi_pi`, `Real.volume_Icc`), product of finite `ENNReal.ofReal`, `ENNReal.prod_ne_top`
  or `measure_lt_top` of a compact set (`isCompact_univ_pi` of `isCompact_Icc`, `IsCompact.measure_lt_top`).
* `ci_kbox_vol_ne_zero`: `measure_mono ci_open_box_subset` and `volume (Set.pi univ (Ioo ..)) =
  ∏ ofReal(lengths) > 0` (`Real.volume_pi_Ioo`/`Measure.pi_pi`, `Real.volume_Ioo`, `Finset.prod_pos`, `Fin.prod_univ_three`).
  Alternatively `IsOpen.measure_ne_zero` with a nonempty open set (`isOpen_set_pi`), which avoids computing.
* `ci_unifK_isProb`: `⟨by simp [unifK, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel ...]⟩` with the two volume facts.
* `ci_unifK_ae_mem`: `ae_smul_measure` (or `Measure.ae_smul_measure_iff`-type lemma) and `ae_restrict_mem ci_kbox_measurable`.
* `ci_unifC_isProb`: `⟨by simp [unifC, Real.volume_Icc]⟩`.

-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma ci_fLo : fLo = 20 := rfl
private lemma ci_fHi : fHi = 1500 := rfl

private lemma ci_tauSD_pos : 0 < tauSD := by
  unfold tauSD; norm_num

private lemma ci_loC0 (θ : Θ) : loC 0 θ = fLo := by simp [loC]
private lemma ci_hiC0 (θ : Θ) : hiC 0 θ = fHi := by simp [hiC]
private lemma ci_loC1 (θ : Θ) : loC 1 θ = -(θ 0 / tauSD) := by simp [loC]
private lemma ci_hiC1 (θ : Θ) : hiC 1 θ = 0 := by simp [hiC]
private lemma ci_loC2 (θ : Θ) : loC 2 θ = 0 := by simp [loC]
private lemma ci_hiC2 (θ : Θ) : hiC 2 θ = 5 * θ 0 / tauSD ^ 2 := by simp [hiC]

/-- Membership in `Kbox` in coordinates. -/
private lemma ci_mem_iff (θ : Θ) : θ ∈ Kbox ↔
    (fLo ≤ θ 0 ∧ θ 0 ≤ fHi) ∧ (-(θ 0 / tauSD) ≤ θ 1 ∧ θ 1 ≤ 0) ∧
      (0 ≤ θ 2 ∧ θ 2 ≤ 5 * θ 0 / tauSD ^ 2) := by
  change (∀ i, loC i θ ≤ θ i ∧ θ i ≤ hiC i θ) ↔ _
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [ci_loC0, ci_hiC0] at h0
    rw [ci_loC1, ci_hiC1] at h1
    rw [ci_loC2, ci_hiC2] at h2
    exact ⟨h0, h1, h2⟩
  · intro h i
    fin_cases i
    · show loC 0 θ ≤ θ 0 ∧ θ 0 ≤ hiC 0 θ
      rw [ci_loC0, ci_hiC0]; exact h.1
    · show loC 1 θ ≤ θ 1 ∧ θ 1 ≤ hiC 1 θ
      rw [ci_loC1, ci_hiC1]; exact h.2.1
    · show loC 2 θ ≤ θ 2 ∧ θ 2 ≤ hiC 2 θ
      rw [ci_loC2, ci_hiC2]; exact h.2.2

theorem ci_kbox_closed : IsClosed Kbox := by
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

theorem ci_kbox_measurable : MeasurableSet Kbox := by
  exact ci_kbox_closed.measurableSet

theorem ci_kbox_subset_box :
    Kbox ⊆ Set.pi univ ![Icc fLo fHi, Icc (-(fHi / tauSD)) 0, Icc 0 (5 * fHi / tauSD ^ 2)] := by
  intro θ hθ
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := (ci_mem_iff θ).1 hθ
  have q1 : θ 0 / tauSD ≤ fHi / tauSD := div_le_div_of_nonneg_right b ci_tauSD_pos.le
  have q2 : 5 * θ 0 / tauSD ^ 2 ≤ 5 * fHi / tauSD ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [Set.mem_univ_pi]
  intro i
  fin_cases i
  · show θ 0 ∈ Icc fLo fHi
    exact ⟨a, b⟩
  · show θ 1 ∈ Icc (-(fHi / tauSD)) 0
    exact ⟨by linarith, d⟩
  · show θ 2 ∈ Icc 0 (5 * fHi / tauSD ^ 2)
    exact ⟨e, by linarith⟩

/-- Lower corner of the open test box. -/
private def ciA : Θ := ![100, -(100 / tauSD), 0]
/-- Upper corner of the open test box. -/
private def ciB : Θ := ![200, 0, 500 / tauSD ^ 2]

theorem ci_open_box_subset :
    Set.pi univ ![Ioo (100 : ℝ) 200, Ioo (-(100 / tauSD)) 0, Ioo 0 (500 / tauSD ^ 2)] ⊆ Kbox := by
  intro θ hθ
  rw [Set.mem_univ_pi] at hθ
  have h0 : 100 < θ 0 ∧ θ 0 < 200 := hθ 0
  have h1 : -(100 / tauSD) < θ 1 ∧ θ 1 < 0 := hθ 1
  have h2 : 0 < θ 2 ∧ θ 2 < 500 / tauSD ^ 2 := hθ 2
  have k1 : 100 / tauSD ≤ θ 0 / tauSD := div_le_div_of_nonneg_right h0.1.le ci_tauSD_pos.le
  have k2 : 500 / tauSD ^ 2 ≤ 5 * θ 0 / tauSD ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [h0.1]) (by positivity)
  rw [ci_mem_iff, ci_fLo, ci_fHi]
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
    ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    ⟨by linarith [h2.1], by linarith [h2.2, k2]⟩⟩

theorem ci_kbox_vol_ne_zero : volume Kbox ≠ 0 := by
  have e : Set.pi univ ![Ioo (100 : ℝ) 200, Ioo (-(100 / tauSD)) 0, Ioo 0 (500 / tauSD ^ 2)]
      = Set.pi univ fun i => Ioo (ciA i) (ciB i) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hpos : (0 : ENNReal) < volume
      (Set.pi univ ![Ioo (100 : ℝ) 200, Ioo (-(100 / tauSD)) 0, Ioo 0 (500 / tauSD ^ 2)]) := by
    have hq : 0 < 100 / tauSD := div_pos (by norm_num) ci_tauSD_pos
    have hr : 0 < 500 / tauSD ^ 2 := div_pos (by norm_num) (pow_pos ci_tauSD_pos 2)
    have hlen : ∀ i, 0 < ciB i - ciA i := by
      intro i
      fin_cases i
      · show (0 : ℝ) < 200 - 100
        norm_num
      · show (0 : ℝ) < 0 - -(100 / tauSD)
        linarith
      · show (0 : ℝ) < 500 / tauSD ^ 2 - 0
        linarith
    rw [e, Real.volume_pi_Ioo, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact (ENNReal.ofReal_pos.2 (hlen i)).ne'
  exact (lt_of_lt_of_le hpos (measure_mono ci_open_box_subset)).ne'

theorem ci_kbox_vol_ne_top : volume Kbox ≠ ⊤ := by
  have hc : IsCompact
      (Set.pi univ ![Icc fLo fHi, Icc (-(fHi / tauSD)) 0, Icc 0 (5 * fHi / tauSD ^ 2)]) := by
    apply isCompact_univ_pi
    intro i
    fin_cases i <;> exact isCompact_Icc
  have hK : IsCompact Kbox := IsCompact.of_isClosed_subset hc ci_kbox_closed ci_kbox_subset_box
  exact hK.measure_lt_top.ne

theorem ci_unifK_isProb : IsProbabilityMeasure unifK := by
  refine ⟨?_⟩
  unfold unifK
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel ci_kbox_vol_ne_zero ci_kbox_vol_ne_top

theorem ci_unifK_ae_mem : ∀ᵐ θ ∂unifK, θ ∈ Kbox := by
  unfold unifK
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ci_kbox_vol_ne_top)).2
    (ae_restrict_mem ci_kbox_measurable)

theorem ci_unifC_isProb : IsProbabilityMeasure unifC := by
  refine ⟨?_⟩
  unfold unifC
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

end GwPaper.Cr
