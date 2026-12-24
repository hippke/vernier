-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmSegEntries
import GwPaper.PmFaulhaber

/-!
# PmSemiEntries: the semicoherent metric of `N` segments of length `T` (reference time 0)

Source: paper Sect. 2.2 ("the semicoherent metric as the mean of the segment metrics"). For `L = N T` (sympy):
```
(0,0) π²T²/3              (0,1) π²N T³/6            (0,2) π²T⁴(10N²-1)/180
(1,1) π²T⁴(5N²-1)/45      (1,2) π²N T⁵(3N²-1)/72    (2,2) π²T⁶(252N⁴-140N²+23)/15120
```
Also `Gsemi_two_entry` gives the entries of the centred version through `PmSegEntries` (used by `PmCentred`).

Proof plan for `Gsemi_two`:
1. `unfold Gsemi`; the segment endpoints are `k * (N*T) / N = k*T` and `(k+1)*(N*T)/N = k*T + T` (`field_simp`, `N ≠ 0`
   from `hN`); rewrite each summand with `PmSegEntries.metricOn_two_seg 0 (k*T) T hT` (`a - t0 = k*T`).
2. `ext i j; fin_cases i <;> fin_cases j`; `simp [Matrix.smul_apply, Matrix.sum_apply]` to get `(1/N) * Σ_k (entry at b = kT)`.
3. Expand each entry as a polynomial in `k` (`mul_pow`, `Finset.sum_add_distrib`, `Finset.mul_sum`/`Finset.sum_mul` to pull
   out constants), then `PmFaulhaber.sum_range_pow0..4`; `field_simp; ring`.
A uniform way: prove a private lemma `Σ_{k<N} (c0 + c1 k + c2 k² + c3 k³ + c4 k⁴) = c0 N + c1 S1 + ...` once and reuse.

Helper lemmas: `private` or prefix `pmSemi_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

/-- Segment `k` of `[0, N T]` is `[kT, kT + T]`. -/
theorem Gsemi_seg (s : ℕ) (t0 T : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi s t0 (N * T) N = (1 / (N : ℝ)) • ∑ k ∈ Finset.range N, metricOn s t0 (k * T) (k * T + T) := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact ne_of_gt this
  unfold Gsemi
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (k : ℝ) * (N * T) / N = k * T := by field_simp
  have h2 : ((k : ℝ) + 1) * (N * T) / N = k * T + T := by field_simp
  rw [h1, h2]

theorem Gsemi_two (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    Gsemi 2 0 (N * T) N =
      !![π ^ 2 * T ^ 2 / 3, π ^ 2 * N * T ^ 3 / 6, π ^ 2 * T ^ 4 * (10 * N ^ 2 - 1) / 180;
         π ^ 2 * N * T ^ 3 / 6, π ^ 2 * T ^ 4 * (5 * N ^ 2 - 1) / 45, π ^ 2 * N * T ^ 5 * (3 * N ^ 2 - 1) / 72;
         π ^ 2 * T ^ 4 * (10 * N ^ 2 - 1) / 180, π ^ 2 * N * T ^ 5 * (3 * N ^ 2 - 1) / 72,
           π ^ 2 * T ^ 6 * (252 * N ^ 4 - 140 * N ^ 2 + 23) / 15120] := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact ne_of_gt this
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range n, metricOn 2 0 (k * T) (k * T + T) =
      (n : ℝ) • !![π ^ 2 * T ^ 2 / 3, π ^ 2 * n * T ^ 3 / 6, π ^ 2 * T ^ 4 * (10 * n ^ 2 - 1) / 180;
         π ^ 2 * n * T ^ 3 / 6, π ^ 2 * T ^ 4 * (5 * n ^ 2 - 1) / 45, π ^ 2 * n * T ^ 5 * (3 * n ^ 2 - 1) / 72;
         π ^ 2 * T ^ 4 * (10 * n ^ 2 - 1) / 180, π ^ 2 * n * T ^ 5 * (3 * n ^ 2 - 1) / 72,
           π ^ 2 * T ^ 6 * (252 * n ^ 4 - 140 * n ^ 2 + 23) / 15120] := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, metricOn_two_seg 0 (n * T) T hT]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.add_apply, Matrix.smul_apply] <;> push_cast <;> ring
  rw [Gsemi_seg 2 0 T N hN, key N, smul_smul, one_div, inv_mul_cancel₀ hN', one_smul]

end GwPaper.Pm
