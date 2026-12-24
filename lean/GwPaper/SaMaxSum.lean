-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaMaxSum: sums of a function of `max x y` over a square

Statement `sa_sum_max`: `∑_{x,y<S} f(max x y) = ∑_{m<S} (2m+1) f(m)` (exactly `2m+1` pairs have
maximum `m`). Used by `SaNPopLower` to evaluate the population count slice by slice.

## Proof plan
1. Convert to `range` sums: `Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin S, f (max x y)) S` and
   inside `Fin.sum_univ_eq_sum_range (fun y => f (max x y)) S` (state an auxiliary
   `∑_{x ∈ range S} ∑_{y ∈ range S} f (max x y) = ∑_{m ∈ range S} (2m+1) f m` and rewrite the goal to it).
2. Induction on `S`. Step `S → S+1`: `Finset.sum_range_succ` on the outer sum and on every inner sum:
   `∑_{x<S+1} ∑_{y<S+1} = ∑_{x<S} ∑_{y<S} f(max x y) + ∑_{x<S} f(max x S) + ∑_{y<S} f(max S y) + f(S)`
   (`Finset.sum_add_distrib`). For `x < S`: `max x S = S`, `max S y = S`
   (`max_eq_right`, `max_eq_left`, from `Finset.mem_range`; `Finset.sum_congr rfl`), so the new terms are
   `S f(S) + S f(S) + f(S) = (2S+1) f(S)` (`Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul`, `push_cast`,
   `ring`). Use the induction hypothesis for the first part.
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_sum_max (S : ℕ) (f : ℕ → ℝ) :
    ∑ x : Fin S, ∑ y : Fin S, f (max (x : ℕ) (y : ℕ)) =
      ∑ m ∈ range S, (2 * (m : ℝ) + 1) * f m := by
  have aux : ∀ n : ℕ, ∑ x ∈ range n, ∑ y ∈ range n, f (max x y) =
      ∑ m ∈ range n, (2 * (m : ℝ) + 1) * f m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ (fun x => ∑ y ∈ range (n + 1), f (max x y)) n]
      simp_rw [Finset.sum_range_succ (fun y => f (max _ y)) n]
      rw [Finset.sum_add_distrib, ih, Finset.sum_range_succ (fun m => (2 * (m : ℝ) + 1) * f m) n]
      have h1 : ∑ x ∈ range n, f (max x n) = ∑ x ∈ range n, f n := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [max_eq_right (Finset.mem_range.mp hx).le]
      have h2 : ∑ y ∈ range n, f (max n y) = ∑ y ∈ range n, f n := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [max_eq_left (Finset.mem_range.mp hy).le]
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, max_self]
      -- h2 appears inside the last summand
      rw [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
  rw [← aux S]
  rw [Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin S, f (max x (y : ℕ))) S]
  apply Finset.sum_congr rfl
  intro x _
  exact Fin.sum_univ_eq_sum_range (fun y => f (max x y)) S

end GwPaper.Sg
