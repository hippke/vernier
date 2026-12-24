-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxSubTracks — for δ ≥ 1 the tracks can choose freely between two adjacent cells

**Statement.** If `δ ≥ 1` and `c' = c + 1` (adjacent cells), every sequence of choices in `{c, c'}` is an
admissible track, so some admissible track sums to `Σ_{g ≤ N} max(X_g(c), X_g(c'))`. This gives a lower bound on
the max-plus null statistic that does not depend on the union bound (used in `MxAnyThreshold`).

**Proof plan.** Take `t g := if X g c' ≤ X g c then c else c'`. Every step is between cells of `{c, c'}`, so
`Int.natAbs (t g.succ - t g.castSucc) ≤ 1 ≤ δ` (`split_ifs` and `omega` using `hcc`). Membership in `tracks`:
`Finset.mem_filter`, `Finset.mem_univ`. Sum: `trackSum X t = Σ_{g : Fin (N+1)} max (X g c) (X g c')`
(`split_ifs` with `max_eq_left`/`max_eq_right`, `le_of_not_le`), then `Fin.sum_univ_eq_sum_range`.


-/

noncomputable section

namespace GwPaper.Mx

open Finset

/-- **Two-cell sub-tracks.** -/
theorem mx_two_cell_track {n : ℕ} (X : ℕ → Fin n → ℝ) {δ : ℕ} (hδ : 1 ≤ δ) (N : ℕ) (c c' : Fin n)
    (hcc : (c' : ℤ) = (c : ℤ) + 1) :
    ∃ t ∈ tracks δ N n, trackSum X t = ∑ g ∈ range (N + 1), max (X g c) (X g c') := by
  classical
  refine ⟨fun g : Fin (N + 1) => if X (g : ℕ) c' ≤ X (g : ℕ) c then c else c', ?_, ?_⟩
  · simp only [tracks, Finset.mem_filter, Finset.mem_univ, true_and, IsTrack]
    intro g
    split_ifs <;> omega
  · unfold trackSum
    rw [← Fin.sum_univ_eq_sum_range (fun g => max (X g c) (X g c')) (N + 1)]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only
    split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (not_le.mp h).le).symm

end GwPaper.Mx
