-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaParseval

/-!
# SaBessel: partial DFT energy with unimodular weights

Statement `sa_bessel`: for `N > 0`, `k₀ : ℕ`, `e, w : Fin N → ℂ` with `‖e j‖ = 1`,
`∑_{k₀ ≤ k < N} |saDft N (e · w) k|² ≤ N ∑_j |w_j|²`.
(This is Bessel's inequality for the frequency indices of one spin-down slice: `k ≥ kMin`.)

## Proof plan
1. `Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)` with nonnegativity
   `Complex.normSq_nonneg`: LHS `≤ ∑_{k : Fin N} |saDft N (e w) k|²`.
2. `sa_parseval N hN (fun j => e j * w j)`.
3. `Complex.normSq_mul`, `Complex.normSq_eq_norm_sq`, `he j` (`‖e j‖² = 1`), `one_mul`:
   `∑_j |e_j w_j|² = ∑_j |w_j|²` (`Finset.sum_congr rfl`).
-/

noncomputable section

open Complex Finset

namespace GwPaper.Sg

theorem sa_bessel (N : ℕ) (hN : 0 < N) (k0 : ℕ) (e w : Fin N → ℂ) (he : ∀ j, ‖e j‖ = 1) :
    ∑ k ∈ univ.filter (fun k : Fin N => k0 ≤ (k : ℕ)),
        Complex.normSq (saDft N (fun j => e j * w j) k) ≤
      (N : ℝ) * ∑ j, Complex.normSq (w j) := by
  have hfull := sa_parseval N hN (fun j => e j * w j)
  have hsub : ∑ k ∈ univ.filter (fun k : Fin N => k0 ≤ (k : ℕ)),
        Complex.normSq (saDft N (fun j => e j * w j) k) ≤
      ∑ k : Fin N, Complex.normSq (saDft N (fun j => e j * w j) k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => Complex.normSq_nonneg _)
  have hw : ∑ j : Fin N, Complex.normSq (e j * w j) = ∑ j, Complex.normSq (w j) :=
    Finset.sum_congr rfl fun j _ => by
      rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (e j), he j]
      ring
  calc _ ≤ _ := hsub
    _ = (N : ℝ) * ∑ j : Fin N, Complex.normSq (e j * w j) := hfull
    _ = _ := by rw [hw]

end GwPaper.Sg
