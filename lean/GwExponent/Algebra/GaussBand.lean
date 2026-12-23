-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussSepCount
import GwExponent.Algebra.GaussSchur

/-!
# The banded Fejér kernel bound (package `GaussBand`)

Source: GE.md Thm 2.1 Steps 3-5. On the times with `|t_k| ≥ w`, the Fejér weights `fejW l3 t_k t_k'` are in `[0, 1]`,
symmetric, and vanish unless `|t_k³ - t_k'³| < 6/l3`; with L1 (`a = 6/l3`) every row has at most
`1 + 12B/(l3 w²)` non-zero entries, and the Schur test gives the bound.

Proof plan.
* `fejW_nonneg`, `fejW_le_one` (`le_max_left`, `max_le`, `l3 |·| ≥ 0`), `fejW_symm` (`abs_sub_comm`),
  `fejW_ne_zero`: if `|t³ - t'³| ≥ 6/l3` then `1 - l3|·|/6 ≤ 0` and `max 0 _ = 0` (contrapositive).
* `band_bound`: `schur_real` with `W k k' = fejW l3 (t k) (t k')`; row count:
  `K.filter (fejW ≠ 0) ⊆ K.filter (|t_k³ - t_k'³| < 6/l3)` (`Finset.card_le_card`, `Finset.monotone_filter_right`),
  then `sep_count_finset` with `a = 6/l3`: `1 + 2 (6/l3) B / w² = 1 + 12B/(l3 w²)` (`field_simp; ring`).
-/

open Finset

namespace GwExponent.Algebra

/-- The banded Fejér weight is non-negative (it is a positive part). -/
theorem fejW_nonneg (l3 t t' : ℝ) : 0 ≤ fejW l3 t t' := by
  unfold fejW
  exact le_max_left _ _

/-- The banded Fejér weight is at most one when `l3 ≥ 0`. -/
theorem fejW_le_one {l3 : ℝ} (hl3 : 0 ≤ l3) (t t' : ℝ) : fejW l3 t t' ≤ 1 := by
  unfold fejW
  refine max_le zero_le_one ?_
  have h : 0 ≤ l3 * |t ^ 3 - t' ^ 3| / 6 := by positivity
  linarith

/-- The banded Fejér weight is symmetric in its two times. -/
theorem fejW_symm (l3 t t' : ℝ) : fejW l3 t t' = fejW l3 t' t := by
  unfold fejW
  rw [abs_sub_comm]

/-- A non-zero banded Fejér weight forces `|t³ - t'³| < 6 / l3`. -/
theorem fejW_ne_zero {l3 t t' : ℝ} (hl3 : 0 < l3) (h : fejW l3 t t' ≠ 0) : |t ^ 3 - t' ^ 3| < 6 / l3 := by
  unfold fejW at h
  have hpos : 0 < 1 - l3 * |t ^ 3 - t' ^ 3| / 6 := by
    by_contra hneg
    apply h
    exact max_eq_left (not_lt.mp hneg)
  rw [lt_div_iff₀ hl3]
  nlinarith [hpos]

theorem band_bound {Nt : ℕ} (t : Fin Nt → ℝ) (K : Finset (Fin Nt)) {B w l3 : ℝ} (hB : 0 < B)
    (hw : 0 < w) (hl3 : 0 < l3) (hK : ∀ k ∈ K, w ≤ |t k|)
    (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) (y : Fin Nt → ℝ) (hy : ∀ k, 0 ≤ y k) :
    ∑ k ∈ K, ∑ k' ∈ K, y k * y k' * fejW l3 (t k) (t k') ≤
      (1 + 12 * B / (l3 * w ^ 2)) * ∑ k ∈ K, y k ^ 2 := by
  have hl3' : 0 < 6 / l3 := div_pos (by norm_num) hl3
  have hl3ne : l3 ≠ 0 := hl3.ne'
  have hwne : w ≠ 0 := hw.ne'
  -- Each row of the banded kernel has at most `1 + 12B/(l3 w²)` non-zero entries in `K`.
  have hrow : ∀ i ∈ K, ((K.filter (fun j => fejW l3 (t i) (t j) ≠ 0)).card : ℝ)
      ≤ 1 + 12 * B / (l3 * w ^ 2) := by
    intro i hi
    have hsub : K.filter (fun j => fejW l3 (t i) (t j) ≠ 0)
        ⊆ K.filter (fun j => |t i ^ 3 - t j ^ 3| < 6 / l3) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, fejW_ne_zero hl3 hj.2⟩
    have hcard : ((K.filter (fun j => fejW l3 (t i) (t j) ≠ 0)).card : ℝ)
        ≤ ((K.filter (fun j => |t i ^ 3 - t j ^ 3| < 6 / l3)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hsep' := sep_count_finset t K hB hw hl3' hK hsep i hi
    have heq : 1 + 2 * (6 / l3) * B / w ^ 2 = 1 + 12 * B / (l3 * w ^ 2) := by
      field_simp
      ring
    linarith
  exact schur_real (fun k k' => fejW l3 (t k) (t k')) K (Kc := 1 + 12 * B / (l3 * w ^ 2))
    (fun i j => fejW_nonneg l3 (t i) (t j)) (fun i j => fejW_le_one hl3.le (t i) (t j))
    (fun i j => fejW_symm l3 (t i) (t j)) hrow y hy

end GwExponent.Algebra
