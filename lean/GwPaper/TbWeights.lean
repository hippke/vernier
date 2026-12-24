-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbWeights`: the running-max CDF `bccF` and the atom weights `bccW`

Statements:
* `tb_bccCdfLb_nonneg`, `tb_bccCdfLb_le_one`: `0 ≤ bccCdfLb t ≤ 1`;
* `tb_bccF_nonneg`, `tb_bccF_le_one`: `0 ≤ bccF n j ≤ 1`;
* `tb_bccF_mono`: `Monotone (bccF n)`;
* `tb_bccF_last`: `bccF n (n-1) = 1` for `n ≥ 1`;
* `tb_bccF_le_of`: for `j + 1 < n`, if `0 ≤ P` and `bccCdfLb ((i+1)/n) ≤ P` for all `i ≤ j`, then `bccF n j ≤ P`;
* `tb_weights`: `(∀ j, 0 ≤ bccW n j) ∧ Σ_{j<n} bccW n j = 1` (`n ≥ 1`).

Proof plan.
1. `bccCdfLb`: `unfold bccCdfLb; split_ifs`; `le_max_left`, `max_le zero_le_one (min_le_left _ _)`.
2. `bccF`: `unfold bccF; split_ifs`; the fold: `Finset.le_fold_max` (`b ≤ fold` via the `b` part:
   `Finset.le_fold_max.2 (Or.inl le_rfl)`) for `0 ≤ ·` and `Finset.fold_max_le` with 1 for `· ≤ 1`.
3. `tb_bccF_mono`: for `j ≤ j'`: if `n ≤ j' + 1` the right side is `1 ≥ bccF n j` (2); else also `¬ n ≤ j + 1` and both
   are folds over `range (j+1) ⊆ range (j'+1)`: `Finset.fold_max_le` then each term `≤` the larger fold
   (`Finset.le_fold_max.2 (Or.inr ⟨i, mem, le_rfl⟩)`, `Finset.range_subset.2 (by omega)`).
4. `tb_bccF_last`: `if_pos (by omega)`.
5. `tb_bccF_le_of`: `if_neg (by omega)`, `(Finset.fold_max_le P).2 ⟨h0, fun i hi => h i (by simpa [Nat.lt_succ_iff]
   using Finset.mem_range.1 hi)⟩`.
6. `tb_weights`: nonnegativity: `bccW n j = bccF n j - (if j = 0 then 0 else bccF n (j-1))`; `j = 0` by 2, else
   `sub_nonneg.2 (tb_bccF_mono n (Nat.sub_le j 1))`. Sum: telescoping, `Finset.sum_range_succ` induction
   (`Σ_{j<k} bccW n j = bccF n (k-1)` for `k ≥ 1`, `Nat.le_induction`), then `tb_bccF_last`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_bccCdfLb_nonneg (t : ℝ) : 0 ≤ bccCdfLb t := by
  unfold bccCdfLb
  split_ifs
  · norm_num
  · exact le_max_left _ _

theorem tb_bccCdfLb_le_one (t : ℝ) : bccCdfLb t ≤ 1 := by
  unfold bccCdfLb
  split_ifs
  · exact le_rfl
  · exact max_le zero_le_one (min_le_left _ _)

theorem tb_bccF_nonneg (n j : ℕ) : 0 ≤ bccF n j := by
  unfold bccF
  split_ifs
  · norm_num
  · exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem tb_bccF_le_one (n j : ℕ) : bccF n j ≤ 1 := by
  unfold bccF
  split_ifs
  · exact le_rfl
  · exact (Finset.fold_max_le _).2 ⟨zero_le_one, fun i _ => tb_bccCdfLb_le_one _⟩

theorem tb_bccF_mono (n : ℕ) : Monotone (bccF n) := by
  intro j j' hjj'
  by_cases h' : n ≤ j' + 1
  · have h1 : bccF n j' = 1 := by
      unfold bccF
      rw [if_pos h']
    rw [h1]
    exact tb_bccF_le_one n j
  · have hj : ¬ n ≤ j + 1 := fun h => h' (by omega)
    unfold bccF
    rw [if_neg h', if_neg hj]
    refine (Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun i hi => ?_⟩
    refine (Finset.le_fold_max _).2 (Or.inr ⟨i, ?_, le_rfl⟩)
    have hi' := Finset.mem_range.1 hi
    exact Finset.mem_range.2 (by omega)

theorem tb_bccF_last (n : ℕ) (hn : 1 ≤ n) : bccF n (n - 1) = 1 := by
  unfold bccF
  rw [if_pos (by omega)]

theorem tb_bccF_le_of (n j : ℕ) (hj : j + 1 < n) (P : ℝ) (h0 : 0 ≤ P)
    (h : ∀ i ≤ j, bccCdfLb (((i : ℝ) + 1) / n) ≤ P) : bccF n j ≤ P := by
  unfold bccF
  rw [if_neg (by omega)]
  exact (Finset.fold_max_le P).2 ⟨h0, fun i hi => h i (by
    have := Finset.mem_range.1 hi
    omega)⟩

theorem tb_weights (n : ℕ) (hn : 1 ≤ n) : (∀ j, 0 ≤ bccW n j) ∧ ∑ j ∈ range n, bccW n j = 1 := by
  have tele : ∀ k : ℕ, ∑ j ∈ range (k + 1), bccW n j = bccF n k := by
    intro k
    induction k with
    | zero => simp [bccW]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      unfold bccW
      rw [if_neg (Nat.succ_ne_zero k)]
      simp
  refine ⟨fun j => ?_, ?_⟩
  · unfold bccW
    split_ifs with hj
    · simpa using tb_bccF_nonneg n j
    · exact sub_nonneg.2 (tb_bccF_mono n (Nat.sub_le j 1))
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [tele m]
    simpa using tb_bccF_last (m + 1) hn

end GwPaper.Ct
