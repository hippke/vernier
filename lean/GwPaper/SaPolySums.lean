-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaPolySums: two weighted power sums

Statements (all in `ℝ`, `s` an arbitrary real parameter, checked with sympy):
* `sa_sum_odd`: `∑_{m<n} (2m+1) = n²`.
* `sa_sum_lin_gen`: `∑_{m<n} (2m+1)(s-m) = s n² - (n-1) n (4n+1)/6`.
* `sa_sum_quad_gen`: `∑_{m<n} (2m+1)(s-m)² = s² n² - s (n-1) n (4n+1)/3 + n²(n-1)²/2 + (n-1) n (2n-1)/6`.
* `sa_sum_lin`, `sa_sum_quad`: at `n = s = S`: `S(S+1)(2S+1)/6` and `S(S+1)(S²+S+1)/6`.

## Proof plan
* The three general identities: `induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih];
  push_cast; ring`. (`s` is fixed throughout, so the induction is on `n` only.)
* `sa_sum_lin`, `sa_sum_quad`: `rw [sa_sum_lin_gen]` (resp. `sa_sum_quad_gen`) with `s = S`, `n = S`; `ring`.
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_sum_odd (n : ℕ) : ∑ m ∈ range n, (2 * (m : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sa_sum_lin_gen (s : ℝ) (n : ℕ) :
    ∑ m ∈ range n, (2 * (m : ℝ) + 1) * (s - m) =
      s * (n : ℝ) ^ 2 - ((n : ℝ) - 1) * n * (4 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sa_sum_quad_gen (s : ℝ) (n : ℕ) :
    ∑ m ∈ range n, (2 * (m : ℝ) + 1) * (s - m) ^ 2 =
      s ^ 2 * (n : ℝ) ^ 2 - s * ((n : ℝ) - 1) * n * (4 * n + 1) / 3 +
        (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 / 2 + ((n : ℝ) - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sa_sum_lin (S : ℕ) :
    ∑ m ∈ range S, (2 * (m : ℝ) + 1) * ((S : ℝ) - m) = (S : ℝ) * (S + 1) * (2 * S + 1) / 6 := by
  rw [sa_sum_lin_gen]
  ring

theorem sa_sum_quad (S : ℕ) :
    ∑ m ∈ range S, (2 * (m : ℝ) + 1) * ((S : ℝ) - m) ^ 2 =
      (S : ℝ) * (S + 1) * ((S : ℝ) ^ 2 + S + 1) / 6 := by
  rw [sa_sum_quad_gen]
  ring

end GwPaper.Sg
