-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfCell

/-!
# CfGrid: the lower Riemann sum over the grid `i/2000` is below `popWeight 143 j`

`cfLow j i0 n = Σ_{i ∈ [i0, i0+n)} (1/2000) min(cfF j (i/2000), cfF j ((i+1)/2000))`.
`popWeight 143 j = ∫_0^1 cfF j` (definitional: `cfF j c = poisW (lamOf 143 c / 2) j`).

## Plan
* `cf_grid_lower`: induction on `n`; `Finset.sum_Ico_succ_top`, `intervalIntegral.integral_add_adjacent_intervals`
  (integrability: `(cfF_continuous j).intervalIntegrable`), and `cf_cell_lower` on `[i/2000, (i+1)/2000]` with
  `(i+1)/2000 - i/2000 = 1/2000` (`push_cast; ring`).
* `cfLow_add`: `unfold cfLow; rw [← Finset.sum_Ico_consecutive _ (le_add_right ..) ..]; ring_nf` (`i0 ≤ i0+n1 ≤ i0+n1+n2`).
* `cf_popWeight_ge`: `cf_grid_lower j 0 1200` gives `≤ ∫_0^{0.6}`; `∫_0^1 = ∫_0^{0.6} + ∫_{0.6}^1`
  (`integral_add_adjacent_intervals`) and `∫_{0.6}^1 cfF j ≥ 0` (`intervalIntegral.integral_nonneg`, `cfF_nonneg`);
  `popWeight 143 j = ∫ c in 0..1, cfF j c` by `rfl` (unfold `popWeight cfF cfS`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

theorem cf_grid_lower (j i0 n : ℕ) :
    cfLow j i0 n ≤ ∫ c in ((i0 : ℝ) / cfN)..(((i0 + n : ℕ) : ℝ) / cfN), cfF j c := by
  induction n with
  | zero => simp [cfLow]
  | succ n ih =>
    have hN : (0 : ℝ) < (cfN : ℝ) := by unfold cfN; norm_num
    have hsplit : cfLow j i0 (n + 1) = cfLow j i0 n +
        (1 / (cfN : ℝ)) * min (cfF j (((i0 + n : ℕ) : ℝ) / cfN)) (cfF j ((((i0 + n : ℕ) : ℝ) + 1) / cfN)) := by
      unfold cfLow
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((cfF_continuous j).intervalIntegrable ((i0 : ℝ) / cfN) (((i0 + n : ℕ) : ℝ) / cfN))
      ((cfF_continuous j).intervalIntegrable (((i0 + n : ℕ) : ℝ) / cfN) (((i0 + (n + 1) : ℕ) : ℝ) / cfN))
    have hcell := cf_cell_lower j (a := ((i0 + n : ℕ) : ℝ) / cfN) (b := (((i0 + (n + 1) : ℕ) : ℝ) / cfN))
      (by positivity) (by
        apply div_le_div_of_nonneg_right _ hN.le
        push_cast; linarith)
    have hw : (((i0 + (n + 1) : ℕ) : ℝ) / cfN) - ((i0 + n : ℕ) : ℝ) / cfN = 1 / (cfN : ℝ) := by
      push_cast; field_simp; ring
    have hb : (((i0 + (n + 1) : ℕ) : ℝ) / cfN) = ((((i0 + n : ℕ) : ℝ) + 1) / cfN) := by
      push_cast; ring
    rw [hw, hb] at hcell
    rw [hsplit, ← hadj]
    rw [hb] at hadj ⊢
    linarith

theorem cfLow_add (j i0 n1 n2 : ℕ) : cfLow j i0 (n1 + n2) = cfLow j i0 n1 + cfLow j (i0 + n1) n2 := by
  unfold cfLow
  rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right i0 n1) (by omega : i0 + n1 ≤ i0 + (n1 + n2))]
  rw [show i0 + n1 + n2 = i0 + (n1 + n2) by omega]

theorem cf_popWeight_ge (j : ℕ) : cfLow j 0 1200 ≤ popWeight 143 j := by
  have h := cf_grid_lower j 0 1200
  have hN : (cfN : ℝ) = 2000 := by unfold cfN; norm_num
  have h0 : ((0 : ℕ) : ℝ) / cfN = 0 := by simp
  have h1 : (((0 + 1200 : ℕ) : ℝ) / cfN) = 0.6 := by rw [hN]; norm_num
  rw [h0, h1] at h
  have hpw : popWeight 143 j = ∫ c in (0 : ℝ)..1, cfF j c := rfl
  rw [hpw, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cfF_continuous j).intervalIntegrable 0 0.6) ((cfF_continuous j).intervalIntegrable 0.6 1)]
  have : 0 ≤ ∫ c in (0.6 : ℝ)..1, cfF j c :=
    intervalIntegral.integral_nonneg (by norm_num) (fun c _ => cfF_nonneg j c)
  linarith

end GwPaper.Cr
