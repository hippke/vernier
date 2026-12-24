-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcFdmtTrack

/-!
# Part Lc: leaf collapse — the tree over grouped segments (package `LcFdmtGroup`)

Vernier's `tree_collapse_leaf` sums `G_inc` consecutive segment rows at the same bin before the Brady tree.

Statements:
* `lc_sum_range_mul`: `∑_{t < T} ∑_{g < G} f (t G + g) = ∑_{s < T G} f s` (re-indexing a block sum).
* `lc_fdmt_group`: `fdmtAt L (lcGroupRows G x) 0 d j = ∑_{s < 2^L G} x s (j - bradyTrack L d (s / G))`:
  segment `s` enters with the track shift of its leaf `s / G`.

Proof plans.
* `lc_sum_range_mul`: induction on `T`: `(T+1) G = T G + G` (`Nat.succ_mul`), `Finset.sum_range_succ` on the left,
  `Finset.sum_range_add f (T*G) G` on the right.
* `lc_fdmt_group`: `lc_fdmt_eq_track L (lcGroupRows G x) 0 d j` (with `0 + t = t`, `zero_add`), unfold
  `lcGroupRows`, then `lc_sum_range_mul` applied to `f s := x s (j - bradyTrack L d (s / G))`, after rewriting
  `(t * G + g) / G = t` for `g < G` (`Nat.add_mul_div_right`/`Nat.mul_add_div` with `0 < G`, `Nat.div_eq_of_lt`)
  inside the inner sum (`Finset.sum_congr`). Case `G = 0`: both sides are `0` (`Finset.range_zero`, `mul_zero`);
  treat it first with `rcases Nat.eq_zero_or_pos G`.
-/

namespace GwPaper.Lc

theorem lc_sum_range_mul (f : ℕ → ℝ) (T G : ℕ) :
    ∑ t ∈ Finset.range T, ∑ g ∈ Finset.range G, f (t * G + g) = ∑ s ∈ Finset.range (T * G), f s := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

theorem lc_fdmt_group (L G : ℕ) (x : ℕ → ℤ → ℝ) (d j : ℤ) :
    fdmtAt L (lcGroupRows G x) 0 d j =
      ∑ s ∈ Finset.range (2 ^ L * G), x s (j - bradyTrack L d (s / G)) := by
  rcases Nat.eq_zero_or_pos G with rfl | hG
  · rw [lc_fdmt_eq_track]
    simp [lcGroupRows]
  · have hs : ∀ t g : ℕ, g < G → (t * G + g) / G = t := fun t g hg => by
      rw [Nat.mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt hg, add_zero]
    rw [lc_fdmt_eq_track]
    calc ∑ s ∈ Finset.range (2 ^ L), lcGroupRows G x (0 + s) (j - bradyTrack L d s)
        = ∑ t ∈ Finset.range (2 ^ L), ∑ g ∈ Finset.range G,
            (fun s => x s (j - bradyTrack L d (s / G))) (t * G + g) := by
          apply Finset.sum_congr rfl
          intro t _
          simp only [lcGroupRows, Nat.zero_add]
          apply Finset.sum_congr rfl
          intro g hg
          rw [Finset.mem_range] at hg
          simp only [hs t g hg]
      _ = ∑ s ∈ Finset.range (2 ^ L * G), x s (j - bradyTrack L d (s / G)) :=
          lc_sum_range_mul (fun s => x s (j - bradyTrack L d (s / G))) (2 ^ L) G

end GwPaper.Lc
