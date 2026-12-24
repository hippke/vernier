-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcFdmtDefs

/-!
# Part Lc: the Brady tree sums along its track (package `LcFdmtTrack`)

Statement (`lc_fdmt_eq_track`): for every number of levels `L`, rows `x : ℕ → ℤ → ℝ`, block offset `o`, drift `d ∈ ℤ`
and bin `j ∈ ℤ`, the Brady node value is the sum of the leaves along the Brady track:
  `fdmtAt L x o d j = ∑_{s < 2^L} x (o + s) (j - bradyTrack L d s)`.
So every node of the tree computes exactly the incoherent sum along one discrete track, the track being
`s ↦ j - bradyTrack L d s` (closed form and shape in `LcBradyClosed`, `LcBradyShape`).

Source: `incoh_tree.c`, `run_brady_df` (see `LcFdmtDefs`).

Proof plan (induction on `L`, generalising `o d j`):
* `L = 0`: `fdmtAt 0 x o d j = x o j` (`rfl`/`simp [fdmtAt]`), right side `∑_{s < 1} x (o+s) (j - 0)`
  (`Finset.sum_range_one`, `bradyTrack`, `add_zero`, `sub_zero`).
* `L + 1`: unfold `fdmtAt` (`simp only [fdmtAt]`); rewrite `2^(L+1) = 2^L + 2^L` (`pow_succ`, `mul_two`) and split
  `Finset.sum_range_add (f) (2^L) (2^L)`. First part: for `s < 2^L` (`Finset.mem_range`) `bradyTrack (L+1) d s =
  bradyTrack L (d/2) s` (`bradyTrack`, `if_pos`), matches the IH at `(o, d/2, j)` via `Finset.sum_congr rfl`.
  Second part: for `s < 2^L`, `¬ (2^L + s < 2^L)` so `bradyTrack (L+1) d (2^L + s) = (d+1)/2 + bradyTrack L (d/2) s`
  (`if_neg`, `Nat.add_sub_cancel_left`); `o + (2^L + s) = (o + 2^L) + s` (`add_assoc`) and
  `j - ((d+1)/2 + τ) = (j - (d+1)/2) - τ` (`ring`/`sub_sub`); matches the IH at `(o + 2^L, d/2, j - (d+1)/2)`.
-/

namespace GwPaper.Lc

theorem lc_fdmt_eq_track (L : ℕ) (x : ℕ → ℤ → ℝ) (o : ℕ) (d j : ℤ) :
    fdmtAt L x o d j = ∑ s ∈ Finset.range (2 ^ L), x (o + s) (j - bradyTrack L d s) := by
  induction L generalizing o d j with
  | zero => simp [fdmtAt, bradyTrack]
  | succ L ih =>
    simp only [fdmtAt, ih]
    rw [pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      simp only [bradyTrack, if_pos hs]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      have hn : ¬ (2 ^ L + s < 2 ^ L) := by omega
      simp only [bradyTrack, if_neg hn, Nat.add_sub_cancel_left]
      have e1 : o + (2 ^ L + s) = o + 2 ^ L + s := by ring
      have e2 : j - ((d + 1) / 2 + bradyTrack L (d / 2) s) = j - (d + 1) / 2 - bradyTrack L (d / 2) s := by ring
      rw [e1, e2]

end GwPaper.Lc
