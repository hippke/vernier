-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaNPopLower
import GwPaper.SaWeights

/-!
# SaLamBox: `lamBox S ≤ 3` for every `S ≥ 1`

Statements:
* `sa_three_nPop`: `S² nInst ≤ 3 nPop S` (as reals).
* `sa_lamBox_le_three` (= SaMain `lamBox_le_three`).
Exact values: `lamBox 1 = 1`, `lamBox 10 = 2.564`, `lamBox 300 = 2.945`,
`lamBox 10⁵ = 2.95996`, limit `1480/500 = 2.96`.

## Proof plan
* `sa_three_nPop`: from `sa_nPop_lower S hS` it suffices (`nInst = 1480 T`, `T = 31 536 000`;
  `unfold nInst rate TobsS; push_cast`) that
  `1480 T S² ≤ 3 [T (250 (S+1)(2S+1) - 10 (S+1)(S²+S+1)/(3S)) - S²]`.
  Multiply by `S > 0` (`le_div_iff₀`, or prove `3 S · lower - 1480 T S³ ≥ 0` then divide):
  `3 S · lower - 1480 T S³ = 315359997 S³ + 70325280000 S² + 23021280000 S - 315360000`
  (sympy), which is `≥ 0` for `S ≥ 1` (`nlinarith [hS1 : (1:ℝ) ≤ S]`: each power `≥ 1`).
  Route: `have h := sa_nPop_lower S hS; rw [div_eq_mul_inv] at h; field_simp at h ⊢; nlinarith`.
* `sa_lamBox_le_three`: `unfold lamBox; rw [div_le_iff₀ (by exact_mod_cast sa_nPop_pos S hS)]`;
  `linarith [sa_three_nPop S hS]` (commute `S² nInst` and `3 nPop`).
-/

noncomputable section

namespace GwPaper.Sg

theorem sa_three_nPop (S : ℕ) (hS : 0 < S) : (S : ℝ) ^ 2 * nInst ≤ 3 * (nPop S : ℝ) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := by nlinarith
  have hL := sa_nPop_lower S hS
  have hC : (nInst : ℝ) = 1480 * 31536000 := by
    unfold nInst rate TobsS; push_cast; norm_num
  have hT : (TobsS : ℝ) = 31536000 := by
    unfold TobsS; push_cast; norm_num
  rw [hT] at hL
  rw [hC]
  have e : (S : ℝ) * (3 * (31536000 * (1500 * (((S : ℝ) + 1) * (2 * S + 1) / 6) -
      20 * (((S : ℝ) + 1) * ((S : ℝ) ^ 2 + S + 1) / (6 * S))))) =
      31536000 * (750 * S * (S + 1) * (2 * S + 1) - 10 * (S + 1) * (S ^ 2 + S + 1)) := by
    field_simp
    ring
  have key : (S : ℝ) * ((S : ℝ) ^ 2 * (1480 * 31536000 + 3)) ≤
      (S : ℝ) * (3 * (31536000 * (1500 * (((S : ℝ) + 1) * (2 * S + 1) / 6) -
      20 * (((S : ℝ) + 1) * ((S : ℝ) ^ 2 + S + 1) / (6 * S))))) := by
    rw [e]
    nlinarith [hS1, hS2, hS3]
  have h2 := le_of_mul_le_mul_left key hSr
  nlinarith [h2, hL]

theorem sa_lamBox_le_three (S : ℕ) (hS : 0 < S) : lamBox S ≤ 3 := by
  unfold lamBox
  rw [div_le_iff₀ (by exact_mod_cast sa_nPop_pos S hS)]
  linarith [sa_three_nPop S hS]

end GwPaper.Sg
