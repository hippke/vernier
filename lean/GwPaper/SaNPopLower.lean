-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaMaxSum
import GwPaper.SaPolySums
import GwPaper.SaKMin

/-!
# SaNPopLower: explicit lower bound for the population size

Statement `sa_nPop_lower` (`T = TobsS`, `S ≥ 1`):
`T (1500 (S+1)(2S+1)/6 - 20 (S+1)(S²+S+1)/(6S)) - S² ≤ nPop S`.
(Exact rational check against `nPop S` for `S ≤ 200` and selected `S ≤ 10⁵`)

## Proof plan
1. `unfold nPop; push_cast` (`Nat.cast_sum`): `nPop S = ∑_{x,y} ↑(nInst - kMin S x y)`.
2. `Finset.sum_le_sum` twice with `sa_slice_count S x y`:
   `∑_{x,y} g(max x y) ≤ nPop S`, `g m = T (1500 (1 - m/S) - 20 (1 - m/S)²) - 1`.
3. `sa_sum_max S g`: `= ∑_{m<S} (2m+1) g(m)`.
4. With `1 - m/S = (S - m)/S` (`field_simp`, `S > 0`):
   `∑ (2m+1) g(m) = (1500 T / S) ∑(2m+1)(S-m) - (20 T / S²) ∑(2m+1)(S-m)² - ∑(2m+1)`
   (`Finset.sum_sub_distrib`, `Finset.mul_sum`; best: prove the pointwise identity
   `(2m+1) g m = 1500 T/S · ((2m+1)(S-m)) - 20 T/S² · ((2m+1)(S-m)²) - (2m+1)` by `field_simp; ring`,
   then split sums).
5. `sa_sum_lin S`, `sa_sum_quad S`, `sa_sum_odd S`; the result equals the claimed lower bound
   (`field_simp; ring`).
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_nPop_lower (S : ℕ) (hS : 0 < S) :
    (TobsS : ℝ) * (1500 * (((S : ℝ) + 1) * (2 * S + 1) / 6) -
        20 * (((S : ℝ) + 1) * ((S : ℝ) ^ 2 + S + 1) / (6 * S))) - (S : ℝ) ^ 2 ≤ (nPop S : ℝ) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  set g : ℕ → ℝ := fun m => (TobsS : ℝ) * (1500 * (1 - (m : ℝ) / S) - 20 * (1 - (m : ℝ) / S) ^ 2) - 1
    with hg
  have h1 : ∑ x : Fin S, ∑ y : Fin S, g (max (x : ℕ) (y : ℕ)) ≤ (nPop S : ℝ) := by
    unfold nPop
    push_cast
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have := sa_slice_count S x y
    exact this
  rw [sa_sum_max S g] at h1
  have h2 : ∑ m ∈ range S, (2 * (m : ℝ) + 1) * g m =
      ∑ m ∈ range S, ((1500 * (TobsS : ℝ) / S) * ((2 * (m : ℝ) + 1) * ((S : ℝ) - m)) -
        (20 * (TobsS : ℝ) / (S : ℝ) ^ 2) * ((2 * (m : ℝ) + 1) * ((S : ℝ) - m) ^ 2) -
        (2 * (m : ℝ) + 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hg]
    field_simp
  rw [h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sa_sum_lin, sa_sum_quad, sa_sum_odd] at h1
  refine le_trans (le_of_eq ?_) h1
  field_simp

end GwPaper.Sg
