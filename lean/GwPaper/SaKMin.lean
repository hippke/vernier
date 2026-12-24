-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaKMin: lower bound for the number of grid points in one slice

Statements, with `T = TobsS`, `M = max(x, y)/S ∈ [0, 1)`:
* `sa_fMin_eq`: `fMin S x y = max 20 (1500 · max(x,y)/S)`.
* `sa_kMin_le`: `kMin S x y ≤ (fMin S x y - 20) T + 1` (as reals).
* `sa_profile`: `1500 (1 - M) - 20 (1 - M)² ≤ 1480 - (max(20, 1500 M) - 20)` for `M ≥ 0`
  (the concave profile `min(1480, 1500(1-M))` lies above this quadratic). The original plan used
  `fMin - 20 ≤ 1500 M`, i.e. the profile `1480 - 1500 M`: it drops 20 Hz in every slice, and with it the
  final bound `lamBox ≤ 3` FAILS for every `S ≥ 57`; the quadratic keeps the
  20 Hz except near `M = 0`.
* `sa_slice_count`: `T (1500 (1 - M) - 20 (1 - M)²) - 1 ≤ nInst - kMin S x y` (natural subtraction cast to `ℝ`).

## Proof plan
* `sa_fMin_eq`: `unfold fMin`; `Nat.cast_max`, `max_div_div_right (Nat.cast_nonneg S)`,
  `mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1500)`.
* `sa_kMin_le`: `unfold kMin`; `(Nat.ceil_lt_add_one h).le` with `h : 0 ≤ (fMin - 20) T`
  (`fMin ≥ 20` by `le_max_left`, `sub_nonneg`, `mul_nonneg`, `TobsS ≥ 0`).
* `sa_profile`: `rcases le_total 20 (1500 * M)`; `max_eq_right`/`max_eq_left`; `nlinarith [sq_nonneg (1 - M)]`
  (case `1500 M ≤ 20`: the claim is `0 ≤ 1460 M + 20 M²`).
* `sa_slice_count`:
  1. `(↑(a - b) : ℝ) ≥ ↑a - ↑b` for naturals (`Nat.cast_sub` if `b ≤ a`, else LHS `≥ 0 >` RHS —
     or `le_tsub`-style lemma `Nat.cast_sub_le`/`sub_le_iff_le_add` + `Nat.cast_le.2 (le_tsub_add)`).
  2. `nInst = 1480 T` (`unfold nInst rate; push_cast`), `sa_kMin_le`, `sa_fMin_eq`.
  3. `sa_profile` with `M = max x y / S ≥ 0`, multiplied by `T ≥ 0` (`mul_le_mul_of_nonneg_left`),
     `linarith`.
-/

noncomputable section

namespace GwPaper.Sg

theorem sa_fMin_eq (S x y : ℕ) :
    fMin S x y = max 20 (1500 * ((max x y : ℕ) : ℝ) / S) := by
  unfold fMin
  rw [mul_div_assoc]
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  rcases le_total x y with h | h
  · have h' : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' hS) (by norm_num))]
  · have h' : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' hS) (by norm_num))]

theorem sa_kMin_le (S x y : ℕ) :
    (kMin S x y : ℝ) ≤ (fMin S x y - 20) * (TobsS : ℝ) + 1 := by
  unfold kMin
  have h1 : (20:ℝ) ≤ fMin S x y := le_trans (le_max_left _ _) (le_refl _)
  have h : 0 ≤ (fMin S x y - 20) * (TobsS : ℝ) :=
    mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg _)
  exact (Nat.ceil_lt_add_one h).le

theorem sa_profile (M : ℝ) (hM : 0 ≤ M) :
    1500 * (1 - M) - 20 * (1 - M) ^ 2 ≤ 1480 - (max 20 (1500 * M) - 20) := by
  rcases le_total 20 (1500 * M) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (1 - M)]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (1 - M)]

theorem sa_slice_count (S x y : ℕ) :
    (TobsS : ℝ) * (1500 * (1 - ((max x y : ℕ) : ℝ) / S) - 20 * (1 - ((max x y : ℕ) : ℝ) / S) ^ 2) - 1 ≤
      ((nInst - kMin S x y : ℕ) : ℝ) := by
  have hk := sa_kMin_le S x y
  have hf := sa_fMin_eq S x y
  set M : ℝ := ((max x y : ℕ) : ℝ) / S with hMdef
  have hM : 0 ≤ M := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf' : fMin S x y = max 20 (1500 * M) := by rw [hf, hMdef, mul_div_assoc]
  have hp := sa_profile M hM
  have hT : (0:ℝ) ≤ (TobsS : ℝ) := Nat.cast_nonneg _
  have hn : (nInst : ℝ) = 1480 * (TobsS : ℝ) := by
    unfold nInst rate; push_cast; ring
  have hcast : (nInst : ℝ) - (kMin S x y : ℝ) ≤ ((nInst - kMin S x y : ℕ) : ℝ) := by
    by_cases hb : kMin S x y ≤ nInst
    · rw [Nat.cast_sub hb]
    · rw [not_le] at hb
      have : (nInst : ℝ) ≤ (kMin S x y : ℝ) := by exact_mod_cast hb.le
      have h0 : (0:ℝ) ≤ ((nInst - kMin S x y : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  rw [hf'] at hk
  have := mul_le_mul_of_nonneg_left hp hT
  nlinarith

end GwPaper.Sg
