-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkLevSpec: what a non-zero cell level certifies

## Plan
* Unfold `ckLev`; `split_ifs`; induction on the search depth: `ckLevSearch s2 d k = ckL j` for some `j ≤ k` with
  `ckY j ² s2 ≤ d²` (at `j = 0`: `ckY 0 = 0`, so `0 ≤ d²`). Positivity of `ckLev` forces the `if` branch.
* `ck_L_nonneg`, `ck_L_le_one`: `decide` on the 17-entry table (`ckL k = ckLtab.getD k 0`; `0` beyond).
Expected 60-120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma ck_L_table : ∀ i < 17, 0 ≤ ckLtab.getD i 0 ∧ ckLtab.getD i 0 ≤ 1 := by
  decide +kernel

private lemma ck_L_all (k : ℕ) : 0 ≤ ckL k ∧ ckL k ≤ 1 := by
  unfold ckL
  by_cases hk : k < 17
  · exact ck_L_table k hk
  · have hl : ckLtab.length = 17 := rfl
    have hk' : ckLtab.length ≤ k := by rw [hl]; omega
    rw [List.getD_eq_default _ _ hk']
    norm_num

/-- The search returns a level `ckL j` with `j ≤ k` and `y_j² s² ≤ d²` (`j = 0` is always admissible). -/
private lemma ck_levSearch_spec (s2 d : ℚ) (k : ℕ) :
    ∃ j ≤ k, ckLevSearch s2 d k = ckL j ∧ ckY j ^ 2 * s2 ≤ d ^ 2 := by
  induction k with
  | zero =>
    refine ⟨0, le_refl _, rfl, ?_⟩
    rw [show ckY 0 = 0 by simp [ckY], zero_pow two_ne_zero, zero_mul]
    exact sq_nonneg d
  | succ k ih =>
    by_cases h : ckY (k + 1) ^ 2 * s2 ≤ d ^ 2
    · exact ⟨k + 1, le_refl _, by simp only [ckLevSearch, if_pos h], h⟩
    · obtain ⟨j, hj, h1, h2⟩ := ih
      exact ⟨j, by omega, by simp only [ckLevSearch, if_neg h]; exact h1, h2⟩

private lemma ck_levSearch_unit (s2 d : ℚ) (k : ℕ) :
    0 ≤ ckLevSearch s2 d k ∧ ckLevSearch s2 d k ≤ 1 := by
  induction k with
  | zero => exact ck_L_all 0
  | succ k ih =>
    by_cases h : ckY (k + 1) ^ 2 * s2 ≤ d ^ 2
    · simp only [ckLevSearch, if_pos h]; exact ck_L_all (k + 1)
    · simp only [ckLevSearch, if_neg h]; exact ih

theorem ck_L_nonneg (k : ℕ) : 0 ≤ ckL k := by
  exact (ck_L_all k).1

theorem ck_L_le_one (k : ℕ) : ckL k ≤ 1 := by
  exact (ck_L_all k).2

theorem ck_lev_nonneg (a b : ℕ) : 0 ≤ ckLev a b := by
  simp only [ckLev]
  split_ifs
  · exact (ck_levSearch_unit _ _ 16).1
  · exact le_refl _

theorem ck_lev_le_one (a b : ℕ) : ckLev a b ≤ 1 := by
  simp only [ckLev]
  split_ifs
  · exact (ck_levSearch_unit _ _ 16).2
  · norm_num

theorem ck_lev_spec {a b : ℕ} (h : ckLev a b ≠ 0) :
    ∃ k ≤ 16, ckLev a b = ckL k ∧ 0 < ckTau a b ∧ ckTau a b ≤ ckTmax ∧
      0 ≤ ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel ∧
      0 ≤ ckR a * (1 - ckTau a b ^ 2 / 2) + ckRho b * (ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel) - ckSup ∧
      ckY k ^ 2 * (ckTau a b ^ 4 * (ckK4 / 3 - 1 / 4)) ≤
        (ckR a * (1 - ckTau a b ^ 2 / 2) + ckRho b * (ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel) - ckSup) ^ 2 := by
  have hc : 0 < ckTau a b ∧ ckTau a b ≤ ckTmax ∧
      0 ≤ ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel ∧
      0 ≤ ckR a * (1 - ckTau a b ^ 2 / 2) + ckRho b * (ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel) - ckSup := by
    by_contra hn
    exact h (by simp only [ckLev]; rw [if_neg hn])
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hL : ckLev a b = ckLevSearch (ckTau a b ^ 4 * (ckK4 / 3 - 1 / 4))
      (ckR a * (1 - ckTau a b ^ 2 / 2) + ckRho b * (ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel) - ckSup) 16 := by
    simp only [ckLev]
    rw [if_pos ⟨h1, h2, h3, h4⟩]
  obtain ⟨k, hk, h5, h6⟩ := ck_levSearch_spec (ckTau a b ^ 4 * (ckK4 / 3 - 1 / 4))
      (ckR a * (1 - ckTau a b ^ 2 / 2) + ckRho b * (ckTau a b - ckTau a b ^ 3 * ckK4 / 6 - ckTau a b * ckDel) - ckSup) 16
  exact ⟨k, hk, by rw [hL, h5], h1, h2, h3, h4, h6⟩

end GwPaper.Cr
