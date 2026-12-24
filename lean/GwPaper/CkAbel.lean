-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkNumTable

/-!
# CkAbel: Abel summation for the per-source bound

`Σ_{a ≤ 121} ω_a Q_a = Q_121 + Σ_{a ≤ 120} w̃_a (Q_a - Q_{a+1}) ≤ Q_121 + Σ_{a ≤ 120} w_a (Q_a - Q_{a+1})`
for any non-increasing `Q` (here `Q_a = Q(t_a; λ)`).

## Plan
* Identity by induction / `Finset.sum_range_succ` (telescoping; `ckOm` unfolds to differences of `ckWt`, `ckWt` values are
  rationals cast to `ℝ`: `push_cast`).
* Inequality termwise: `ck_wt_le`, `Q_a - Q_{a+1} ≥ 0` (`mul_le_mul_of_nonneg_right`).
Expected 50-100 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Partial Abel summation identity for `n ≤ 120` (telescoping induction). -/
theorem ck_abel_ind (Q : ℕ → ℝ) (n : ℕ) (hn : n ≤ 120) :
    ∑ a ∈ Finset.range (n + 1), ((ckOm a : ℚ) : ℝ) * Q a =
      ((ckWt n : ℚ) : ℝ) * Q n +
        ∑ a ∈ Finset.range n, ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1)) := by
  induction n with
  | zero =>
    simp [ckOm]
  | succ n ih =>
    have hn' : n ≤ 120 := by omega
    have hom : ((ckOm (n + 1) : ℚ) : ℝ) = ((ckWt (n + 1) : ℚ) : ℝ) - ((ckWt n : ℚ) : ℝ) := by
      rw [ckOm, if_neg (by omega : ¬ (n + 1 = 0)), if_pos (by omega : n + 1 ≤ 120),
        Nat.add_sub_cancel]
      push_cast
      ring
    rw [Finset.sum_range_succ (fun a => ((ckOm a : ℚ) : ℝ) * Q a) (n + 1), ih hn',
      hom, Finset.sum_range_succ (fun a => ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1))) n]
    ring

theorem ck_abel (Q : ℕ → ℝ) (hQ : ∀ a < 121, Q (a + 1) ≤ Q a) :
    ∑ a ∈ Finset.range 122, ((ckOm a : ℚ) : ℝ) * Q a ≤
      Q 121 + ∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) * (Q a - Q (a + 1)) := by
  have h120 : ∑ a ∈ Finset.range 121, ((ckOm a : ℚ) : ℝ) * Q a =
      ((ckWt 120 : ℚ) : ℝ) * Q 120 +
        ∑ a ∈ Finset.range 120, ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1)) :=
    ck_abel_ind Q 120 le_rfl
  have hom121 : ((ckOm 121 : ℚ) : ℝ) = 1 - ((ckWt 120 : ℚ) : ℝ) := by
    norm_num [ckOm]
  have hS : ∑ a ∈ Finset.range 121, ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1)) =
      ∑ a ∈ Finset.range 120, ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1)) +
        ((ckWt 120 : ℚ) : ℝ) * (Q 120 - Q 121) :=
    Finset.sum_range_succ (fun a => ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1))) 120
  have hT : ∑ a ∈ Finset.range 121, ((ckWt a : ℚ) : ℝ) * (Q a - Q (a + 1)) ≤
      ∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) * (Q a - Q (a + 1)) := by
    apply Finset.sum_le_sum
    intro a ha
    have ha' : a < 121 := Finset.mem_range.mp ha
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ck_wt_le a ha')
      (sub_nonneg.mpr (hQ a ha'))
  rw [Finset.sum_range_succ (fun a => ((ckOm a : ℚ) : ℝ) * Q a) 121, h120, hom121]
  linarith [hS, hT]

end GwPaper.Cr
