-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdDefs

/-!
# TdBccW: the offset-atom weights `bccW n j` are nonnegative

`bccF n j` (CtDefs) is `1` for `n ≤ j + 1` and otherwise the running maximum `fold max 0` of `bccCdfLb ((i+1)/n)`,
`i ≤ j`; `bccW n j = bccF n j - bccF n (j-1)` (`bccF n (-1) = 0`).
* `td_bccCdfLb_mem`: `0 ≤ bccCdfLb t ≤ 1`;
* `td_bccF_mem`: `0 ≤ bccF n j ≤ 1`;
* `td_bccF_le_succ`: `bccF n j ≤ bccF n (j+1)`;
* `td_bccW_nonneg`: `0 ≤ bccW n j` (all `n, j`).
(Tb's `tb_bccW_nonneg_sum` also has the sum `= 1`; Td needs only the sign and proves it here to stay independent of Tb.)

Proof plan.
* `td_bccCdfLb_mem`: `unfold bccCdfLb; split_ifs`; `1`: `norm_num`; else `le_max_left`, and
  `max_le zero_le_one (min_le_left _ _)`.
* `td_bccF_mem`: `unfold bccF; split_ifs`; `1`: `norm_num`; else `Finset.le_fold_max` (`0 ≤ fold` via `Or.inl le_rfl`)
  and `Finset.fold_max_le` (`0 ≤ 1` and every `bccCdfLb _ ≤ 1` by `td_bccCdfLb_mem`).
* `td_bccF_le_succ`: `unfold bccF`; cases: `n ≤ j + 1` (both `1`, `n ≤ j + 2`); `j + 1 < n ≤ j + 2` (right side `1`,
  left `≤ 1` by `td_bccF_mem` — restate before unfolding); `j + 2 < n`: `(Finset.fold_max_le _).2 ⟨le_fold_max (Or.inl
  le_rfl), fun i hi => (Finset.le_fold_max _).2 (Or.inr ⟨i, range_subset.2 (by omega) hi, le_rfl⟩)⟩`.
* `td_bccW_nonneg`: `unfold bccW`; `cases j`: `j = 0`: `sub_zero`, `(td_bccF_mem n 0).1`; `j = k+1`:
  `if_neg (Nat.succ_ne_zero k)`, `Nat.add_sub_cancel`, `sub_nonneg.2 (td_bccF_le_succ n k)`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_bccCdfLb_mem (t : ℝ) : 0 ≤ bccCdfLb t ∧ bccCdfLb t ≤ 1 := by
  unfold bccCdfLb
  split_ifs with h
  · norm_num
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem td_bccF_mem (n j : ℕ) : 0 ≤ bccF n j ∧ bccF n j ≤ 1 := by
  unfold bccF
  split_ifs with h
  · norm_num
  · refine ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), ?_⟩
    exact (Finset.fold_max_le _).2 ⟨zero_le_one, fun i _ => (td_bccCdfLb_mem _).2⟩

theorem td_bccF_le_succ (n j : ℕ) : bccF n j ≤ bccF n (j + 1) := by
  have hm := td_bccF_mem n j
  unfold bccF at hm ⊢
  by_cases h1 : n ≤ j + 1
  · rw [if_pos h1, if_pos (show n ≤ j + 1 + 1 by omega)]
  · rw [if_neg h1] at hm
    rw [if_neg h1]
    by_cases h2 : n ≤ j + 1 + 1
    · rw [if_pos h2]
      exact hm.2
    · rw [if_neg h2]
      refine (Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun i hi => ?_⟩
      exact (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega), le_rfl⟩)

theorem td_bccW_nonneg (n j : ℕ) : 0 ≤ bccW n j := by
  unfold bccW
  cases j with
  | zero => simpa using (td_bccF_mem n 0).1
  | succ k =>
    rw [if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel]
    exact sub_nonneg.2 (td_bccF_le_succ n k)

end GwPaper.Ct
