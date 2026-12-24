-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Ta package `TaFaulhaber`: power sums of the symmetric odd integers `2i + 1 - n`, `i < n`

`Σ_{i<n} (2i+1-n)^p` for `p = 1..6` (closed forms checked with sympy).

## Proof plan
The summand depends on `n`, so do not induct on the statement directly. Prove first, by induction on `n` with
`Finset.sum_range_succ`, `push_cast` and `ring`, the closed form of `F_p(n, a) = Σ_{i<n} (2i + a)^p` for every real
`a` (`induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring`), then
specialise `a = 1 - n` and `ring`. The general forms (sympy):
* `F_1 = a n + n² - n`
* `F_2 = a² n + 2a n² - 2a n + 4n³/3 - 2n² + 2n/3`
* `F_3 = a³ n + 3a² n² - 3a² n + 4a n³ - 6a n² + 2a n + 2n⁴ - 4n³ + 2n²`
* `F_4 = a⁴ n + 4a³ n² - 4a³ n + 8a² n³ - 12a² n² + 4a² n + 8a n⁴ - 16a n³ + 8a n² + 16n⁵/5 - 8n⁴ + 16n³/3 - 8n/15`
* `F_5 = a⁵ n + 5a⁴ n² - 5a⁴ n + 40a³ n³/3 - 20a³ n² + 20a³ n/3 + 20a² n⁴ - 40a² n³ + 20a² n² + 16a n⁵ - 40a n⁴
  + 80a n³/3 - 8a n/3 + 16n⁶/3 - 16n⁵ + 40n⁴/3 - 8n²/3`
* `F_6 = a⁶ n + 6a⁵ n² - 6a⁵ n + 20a⁴ n³ - 30a⁴ n² + 10a⁴ n + 40a³ n⁴ - 80a³ n³ + 40a³ n² + 48a² n⁵ - 120a² n⁴
  + 80a² n³ - 8a² n + 32a n⁶ - 96a n⁵ + 80a n⁴ - 16a n² + 64n⁷/7 - 32n⁶ + 32n⁵ - 32n³/3 + 32n/21`
(Write them as private lemmas `F_p_closed (n : ℕ) (a : ℝ)`.) Alternative for the odd sums: the reflection
`i ↦ n - 1 - i` (`Finset.sum_range_reflect`) maps the summand to its negative.
-/

open Finset

namespace GwPaper.Ct

/-- Closed form of `Σ_{i<n} (2i + a)^p`, `p = 1`, for every real `a`. -/
private theorem ta_faul_F1 (n : ℕ) (a : ℝ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + a) = a * n + n ^ 2 - n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ta_faul_F2 (n : ℕ) (a : ℝ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + a) ^ 2 =
      a ^ 2 * n + 2 * a * n ^ 2 - 2 * a * n + 4 * n ^ 3 / 3 - 2 * n ^ 2 + 2 * n / 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ta_faul_F3 (n : ℕ) (a : ℝ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + a) ^ 3 =
      a ^ 3 * n + 3 * a ^ 2 * n ^ 2 - 3 * a ^ 2 * n + 4 * a * n ^ 3 - 6 * a * n ^ 2 + 2 * a * n
        + 2 * n ^ 4 - 4 * n ^ 3 + 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ta_faul_F4 (n : ℕ) (a : ℝ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + a) ^ 4 =
      a ^ 4 * n + 4 * a ^ 3 * n ^ 2 - 4 * a ^ 3 * n + 8 * a ^ 2 * n ^ 3 - 12 * a ^ 2 * n ^ 2
        + 4 * a ^ 2 * n + 8 * a * n ^ 4 - 16 * a * n ^ 3 + 8 * a * n ^ 2
        + 16 * n ^ 5 / 5 - 8 * n ^ 4 + 16 * n ^ 3 / 3 - 8 * n / 15 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ta_faul_F5 (n : ℕ) (a : ℝ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + a) ^ 5 =
      a ^ 5 * n + 5 * a ^ 4 * n ^ 2 - 5 * a ^ 4 * n + 40 * a ^ 3 * n ^ 3 / 3 - 20 * a ^ 3 * n ^ 2
        + 20 * a ^ 3 * n / 3 + 20 * a ^ 2 * n ^ 4 - 40 * a ^ 2 * n ^ 3 + 20 * a ^ 2 * n ^ 2
        + 16 * a * n ^ 5 - 40 * a * n ^ 4 + 80 * a * n ^ 3 / 3 - 8 * a * n / 3
        + 16 * n ^ 6 / 3 - 16 * n ^ 5 + 40 * n ^ 4 / 3 - 8 * n ^ 2 / 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ta_faul_F6 (n : ℕ) (a : ℝ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + a) ^ 6 =
      a ^ 6 * n + 6 * a ^ 5 * n ^ 2 - 6 * a ^ 5 * n + 20 * a ^ 4 * n ^ 3 - 30 * a ^ 4 * n ^ 2
        + 10 * a ^ 4 * n + 40 * a ^ 3 * n ^ 4 - 80 * a ^ 3 * n ^ 3 + 40 * a ^ 3 * n ^ 2
        + 48 * a ^ 2 * n ^ 5 - 120 * a ^ 2 * n ^ 4 + 80 * a ^ 2 * n ^ 3 - 8 * a ^ 2 * n
        + 32 * a * n ^ 6 - 96 * a * n ^ 5 + 80 * a * n ^ 4 - 16 * a * n ^ 2
        + 64 * n ^ 7 / 7 - 32 * n ^ 6 + 32 * n ^ 5 - 32 * n ^ 3 / 3 + 32 * n / 21 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Shift the summand `2i + 1 - n` to `2i + (1 - n)`. -/
private theorem ta_faul_shift1 (n : ℕ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) = ∑ i ∈ range n, (2 * (i : ℝ) + (1 - n)) :=
  Finset.sum_congr rfl (fun i _ => by ring)

private theorem ta_faul_shift (n : ℕ) (p : ℕ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ p = ∑ i ∈ range n, (2 * (i : ℝ) + (1 - n)) ^ p :=
  Finset.sum_congr rfl (fun i _ => by congr 1; ring)

theorem ta_faul1 (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) = 0 := by
  rw [ta_faul_shift1, ta_faul_F1]; ring

theorem ta_faul2 (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 2 = (n : ℝ) * (n - 1) * (n + 1) / 3 := by
  rw [ta_faul_shift, ta_faul_F2]; ring

theorem ta_faul3 (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 3 = 0 := by
  rw [ta_faul_shift, ta_faul_F3]; ring

theorem ta_faul4 (n : ℕ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 4 = (n : ℝ) * (n - 1) * (n + 1) * (3 * n ^ 2 - 7) / 15 := by
  rw [ta_faul_shift, ta_faul_F4]; ring

theorem ta_faul5 (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 5 = 0 := by
  rw [ta_faul_shift, ta_faul_F5]; ring

theorem ta_faul6 (n : ℕ) :
    ∑ i ∈ range n, (2 * (i : ℝ) + 1 - n) ^ 6 =
      (n : ℝ) * (n - 1) * (n + 1) * (3 * n ^ 4 - 18 * n ^ 2 + 31) / 21 := by
  rw [ta_faul_shift, ta_faul_F6]; ring

end GwPaper.Ct
