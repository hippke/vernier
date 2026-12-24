-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SpNumsSound
import GwPaper.SpCapExists

/-!
# SpProfSound

Soundness of the profile test.
Plan: unfold `spProfOk`; from `m < mLo ≤ spMassIdeal` take `δ = spMassIdeal λ t - m > 0` in `sp_cap_exists`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_profOk_sound {lamLo lamHi t m sq e : ℚ} (h : spProfOk lamLo lamHi t m sq e = true) :
    ∀ lam ∈ Icc (lamLo : ℝ) lamHi, ∃ H : ℝ → ℝ, Prof2 lam H ∧ (m : ℝ) ≤ mass2 H ∧ sq2 H ≤ sq ∧ en2 H ≤ e := by
  intro lam hlam
  unfold spProfOk at h
  by_cases hc : 0 ≤ lamLo ∧ 0 < t
  · rw [if_pos hc] at h
    rcases hN : spProfNums lamLo lamHi t with _ | ⟨mL, sH, eH⟩
    · rw [hN] at h
      simp at h
    · rw [hN] at h
      simp only [decide_eq_true_eq] at h
      obtain ⟨hlt, hsH, heH⟩ := h
      have hlam0 : (0 : ℝ) ≤ lam := by
        have h0 : (0 : ℝ) ≤ (lamLo : ℝ) := by exact_mod_cast hc.1
        linarith [hlam.1]
      obtain ⟨hM, hS, hE⟩ := sp_profNums_sound hN hc.1 hc.2 lam hlam
      have hm : (m : ℝ) < (mL : ℝ) := by exact_mod_cast hlt
      have hsq : (sH : ℝ) ≤ (sq : ℝ) := by exact_mod_cast hsH
      have hen : (eH : ℝ) ≤ (e : ℝ) := by exact_mod_cast heH
      have hδ : 0 < spMassIdeal lam t - (m : ℝ) := by linarith
      have ht : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hc.2
      obtain ⟨H, hP, hMass, hSq, hEn⟩ := sp_cap_exists hlam0 ht (spMassIdeal lam t - (m : ℝ)) hδ
      refine ⟨H, hP, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
  · rw [if_neg hc] at h
    exact absurd h (by simp)

end GwPaper.Sp
