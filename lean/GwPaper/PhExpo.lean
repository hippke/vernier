-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: power-law composition for the floors

Statements (real powers; `D > 0`): from `A D^p ≤ M` (resp. `M ≤ B D^p`) with `0 ≤ A`, `0 ≤ M`:
* `pow43_lower`: `A^{4/3} D^{4p/3} ≤ M^{4/3}`;
* `pow13_lower`: `A^{1/3} D^{p/3} ≤ M^{1/3}`;
* `pow13_upper`: `M^{1/3} ≤ B^{1/3} D^{p/3}`.

Source: conversion of the data-access exponent `p` into the light-travel exponents `4p/3` and `p/3`
(the physical-limits notes Table 3).

Proof plan (~80 lines):
* `Real.rpow_le_rpow (h₀ : 0 ≤ x) (h : x ≤ y) (he : 0 ≤ e)` applied to the hypothesis, then
  `Real.mul_rpow (0 ≤ A) (0 ≤ D^p)` and `← Real.rpow_mul (0 ≤ D)` with `p * (4/3) = 4p/3` (`ring_nf`/`congr 1; ring`).
  Non-negativity `0 ≤ A D^p` from `Real.rpow_nonneg`. For `pow13_upper`, `0 ≤ B` follows from `0 ≤ M ≤ B D^p` and
  `D^p > 0` (`Real.rpow_pos_of_pos`, `nonneg_of_mul_nonneg_left`).
-/

noncomputable section

namespace GwPaper.Ph

theorem pow43_lower (A p D M : ℝ) (hA : 0 ≤ A) (hD : 0 < D) (hM : A * D ^ p ≤ M) :
    A ^ ((4 : ℝ) / 3) * D ^ (4 * p / 3) ≤ M ^ ((4 : ℝ) / 3) := by
  have hDp : 0 ≤ D ^ p := Real.rpow_nonneg hD.le p
  have h1 : (A * D ^ p) ^ ((4 : ℝ) / 3) ≤ M ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow (mul_nonneg hA hDp) hM (by norm_num)
  rw [Real.mul_rpow hA hDp, ← Real.rpow_mul hD.le] at h1
  have he : p * ((4 : ℝ) / 3) = 4 * p / 3 := by ring
  rw [he] at h1
  exact h1

theorem pow13_lower (A p D M : ℝ) (hA : 0 ≤ A) (hD : 0 < D) (hM : A * D ^ p ≤ M) :
    A ^ ((1 : ℝ) / 3) * D ^ (p / 3) ≤ M ^ ((1 : ℝ) / 3) := by
  have hDp : 0 ≤ D ^ p := Real.rpow_nonneg hD.le p
  have h1 : (A * D ^ p) ^ ((1 : ℝ) / 3) ≤ M ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (mul_nonneg hA hDp) hM (by norm_num)
  rw [Real.mul_rpow hA hDp, ← Real.rpow_mul hD.le] at h1
  have he : p * ((1 : ℝ) / 3) = p / 3 := by ring
  rw [he] at h1
  exact h1

theorem pow13_upper (B p D M : ℝ) (hD : 0 < D) (hM0 : 0 ≤ M) (hM : M ≤ B * D ^ p) :
    M ^ ((1 : ℝ) / 3) ≤ B ^ ((1 : ℝ) / 3) * D ^ (p / 3) := by
  have hDp : 0 < D ^ p := Real.rpow_pos_of_pos hD p
  have hB : 0 ≤ B := by
    by_contra h
    have hneg : B < 0 := not_le.mp h
    have : B * D ^ p < 0 := mul_neg_of_neg_of_pos hneg hDp
    linarith
  have h1 : M ^ ((1 : ℝ) / 3) ≤ (B * D ^ p) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hM0 hM (by norm_num)
  rw [Real.mul_rpow hB hDp.le, ← Real.rpow_mul hD.le] at h1
  have he : p * ((1 : ℝ) / 3) = p / 3 := by ring
  rw [he] at h1
  exact h1

end GwPaper.Ph
