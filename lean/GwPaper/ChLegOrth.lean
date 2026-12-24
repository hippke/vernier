-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: moments of the uniform law and orthonormality of `p_0, …, p_6`

## Proof plan
* `ch_avg_pow`: `integral_pow` (`∫_{-1}^1 s^n = (1 - (-1)^{n+1})/(n+1)`), `Even.neg_one_pow`/`Odd.neg_one_pow`.
* `ch_avg_poly`: linearity (`intervalIntegral.integral_finset_sum`, `integral_const_mul`; polynomials are continuous,
  hence interval integrable) and `ch_avg_pow`.
* `ch_legN_orth`: `interval_cases i; interval_cases j`; expand `chLegN i s * chLegN j s` as a polynomial
  (`Real.mul_self_sqrt`, `Real.sqrt_mul_self`; the off-diagonal products keep a factor `√(2i+1)√(2j+1)` times a
  polynomial whose average is `0`), apply `ch_avg_poly`, `norm_num`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ch_avg_pow (n : ℕ) : chAvg (fun s => s ^ n) = if Even n then 1 / ((n : ℝ) + 1) else 0 := by
  unfold chAvg
  rw [integral_pow]
  split_ifs with h
  · have ho : Odd (n + 1) := h.add_one
    rw [ho.neg_one_pow]
    field_simp
    ring
  · have he : Even (n + 1) := (Nat.not_even_iff_odd.mp h).add_one
    rw [he.neg_one_pow]
    simp

theorem ch_avg_poly (a : Fin 13 → ℝ) :
    chAvg (fun s => ∑ n : Fin 13, a n * s ^ (n : ℕ)) =
      ∑ n : Fin 13, a n * (if Even (n : ℕ) then 1 / ((n : ℝ) + 1) else 0) := by
  have hint : ∀ n : Fin 13, IntervalIntegrable (fun s : ℝ => a n * s ^ (n : ℕ)) volume (-1) 1 := fun n =>
    (by fun_prop : Continuous fun s : ℝ => a n * s ^ (n : ℕ)).intervalIntegrable _ _
  unfold chAvg
  rw [intervalIntegral.integral_finsetSum (fun n _ => hint n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := ch_avg_pow (n : ℕ)
  unfold chAvg at h
  rw [intervalIntegral.integral_const_mul, ← h]
  ring

/-- Average of a function with an explicit coefficient vector. -/
theorem ch_avg_coeffs (a : Fin 13 → ℝ) (f : ℝ → ℝ) (h : ∀ s, f s = ∑ n : Fin 13, a n * s ^ (n : ℕ)) :
    chAvg f = ∑ n : Fin 13, a n * (if Even (n : ℕ) then 1 / ((n : ℝ) + 1) else 0) := by
  have hf : f = fun s => ∑ n : Fin 13, a n * s ^ (n : ℕ) := funext h
  rw [hf]
  exact ch_avg_poly a

/-- Constant factors pull out of the average. -/
theorem ch_avg_const_mul (c : ℝ) (f : ℝ → ℝ) : chAvg (fun s => c * f s) = c * chAvg f := by
  unfold chAvg
  rw [intervalIntegral.integral_const_mul]
  ring

set_option maxHeartbeats 4000000 in
/-- Averages of products of the (unnormalised) Legendre polynomials `P_i P_j`, `i, j ≤ 6`. -/
theorem ch_legP_avg (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 6) :
    chAvg (fun s => chLegP i s * chLegP j s) = if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  interval_cases i <;> interval_cases j
  · rw [ch_avg_coeffs ![(1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-1 / 2 : ℝ), (0 : ℝ), (3 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-3 / 2 : ℝ), (0 : ℝ), (5 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(3 / 8 : ℝ), (0 : ℝ), (-15 / 4 : ℝ), (0 : ℝ), (35 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (15 / 8 : ℝ), (0 : ℝ), (-35 / 4 : ℝ), (0 : ℝ), (63 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-5 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (-315 / 16 : ℝ), (0 : ℝ), (231 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 0 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-1 / 2 : ℝ), (0 : ℝ), (3 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (-3 / 2 : ℝ), (0 : ℝ), (5 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (3 / 8 : ℝ), (0 : ℝ), (-15 / 4 : ℝ), (0 : ℝ), (35 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (15 / 8 : ℝ), (0 : ℝ), (-35 / 4 : ℝ), (0 : ℝ), (63 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-5 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (-315 / 16 : ℝ), (0 : ℝ), (231 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 1 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-1 / 2 : ℝ), (0 : ℝ), (3 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-1 / 2 : ℝ), (0 : ℝ), (3 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(1 / 4 : ℝ), (0 : ℝ), (-3 / 2 : ℝ), (0 : ℝ), (9 / 4 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (3 / 4 : ℝ), (0 : ℝ), (-7 / 2 : ℝ), (0 : ℝ), (15 / 4 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-3 / 16 : ℝ), (0 : ℝ), (39 / 16 : ℝ), (0 : ℝ), (-125 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-15 / 16 : ℝ), (0 : ℝ), (115 / 16 : ℝ), (0 : ℝ), (-273 / 16 : ℝ), (0 : ℝ), (189 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(5 / 32 : ℝ), (0 : ℝ), (-15 / 4 : ℝ), (0 : ℝ), (315 / 16 : ℝ), (0 : ℝ), (-147 / 4 : ℝ), (0 : ℝ), (693 / 32 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 2 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-3 / 2 : ℝ), (0 : ℝ), (5 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (-3 / 2 : ℝ), (0 : ℝ), (5 / 2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (3 / 4 : ℝ), (0 : ℝ), (-7 / 2 : ℝ), (0 : ℝ), (15 / 4 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (9 / 4 : ℝ), (0 : ℝ), (-15 / 2 : ℝ), (0 : ℝ), (25 / 4 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-9 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (-255 / 16 : ℝ), (0 : ℝ), (175 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (-45 / 16 : ℝ), (0 : ℝ), (285 / 16 : ℝ), (0 : ℝ), (-539 / 16 : ℝ), (0 : ℝ), (315 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (15 / 32 : ℝ), (0 : ℝ), (-85 / 8 : ℝ), (0 : ℝ), (735 / 16 : ℝ), (0 : ℝ), (-567 / 8 : ℝ), (0 : ℝ), (1155 / 32 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 3 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(3 / 8 : ℝ), (0 : ℝ), (-15 / 4 : ℝ), (0 : ℝ), (35 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (3 / 8 : ℝ), (0 : ℝ), (-15 / 4 : ℝ), (0 : ℝ), (35 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-3 / 16 : ℝ), (0 : ℝ), (39 / 16 : ℝ), (0 : ℝ), (-125 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-9 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (-255 / 16 : ℝ), (0 : ℝ), (175 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(9 / 64 : ℝ), (0 : ℝ), (-45 / 16 : ℝ), (0 : ℝ), (555 / 32 : ℝ), (0 : ℝ), (-525 / 16 : ℝ), (0 : ℝ), (1225 / 64 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (45 / 64 : ℝ), (0 : ℝ), (-165 / 16 : ℝ), (0 : ℝ), (1407 / 32 : ℝ), (0 : ℝ), (-1085 / 16 : ℝ), (0 : ℝ), (2205 / 64 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-15 / 128 : ℝ), (0 : ℝ), (465 / 128 : ℝ), (0 : ℝ), (-2135 / 64 : ℝ), (0 : ℝ), (6909 / 64 : ℝ), (0 : ℝ), (-17955 / 128 : ℝ), (0 : ℝ), (8085 / 128 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 4 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (15 / 8 : ℝ), (0 : ℝ), (-35 / 4 : ℝ), (0 : ℝ), (63 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (15 / 8 : ℝ), (0 : ℝ), (-35 / 4 : ℝ), (0 : ℝ), (63 / 8 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-15 / 16 : ℝ), (0 : ℝ), (115 / 16 : ℝ), (0 : ℝ), (-273 / 16 : ℝ), (0 : ℝ), (189 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (-45 / 16 : ℝ), (0 : ℝ), (285 / 16 : ℝ), (0 : ℝ), (-539 / 16 : ℝ), (0 : ℝ), (315 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (45 / 64 : ℝ), (0 : ℝ), (-165 / 16 : ℝ), (0 : ℝ), (1407 / 32 : ℝ), (0 : ℝ), (-1085 / 16 : ℝ), (0 : ℝ), (2205 / 64 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (0 : ℝ), (225 / 64 : ℝ), (0 : ℝ), (-525 / 16 : ℝ), (0 : ℝ), (3395 / 32 : ℝ), (0 : ℝ), (-2205 / 16 : ℝ), (0 : ℝ), (3969 / 64 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-75 / 128 : ℝ), (0 : ℝ), (1925 / 128 : ℝ), (0 : ℝ), (-6195 / 64 : ℝ), (0 : ℝ), (16065 / 64 : ℝ), (0 : ℝ), (-36015 / 128 : ℝ), (0 : ℝ), (14553 / 128 : ℝ), (0 : ℝ)] (fun s => chLegP 5 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-5 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (-315 / 16 : ℝ), (0 : ℝ), (231 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 6 s * chLegP 0 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-5 / 16 : ℝ), (0 : ℝ), (105 / 16 : ℝ), (0 : ℝ), (-315 / 16 : ℝ), (0 : ℝ), (231 / 16 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 6 s * chLegP 1 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(5 / 32 : ℝ), (0 : ℝ), (-15 / 4 : ℝ), (0 : ℝ), (315 / 16 : ℝ), (0 : ℝ), (-147 / 4 : ℝ), (0 : ℝ), (693 / 32 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 6 s * chLegP 2 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (15 / 32 : ℝ), (0 : ℝ), (-85 / 8 : ℝ), (0 : ℝ), (735 / 16 : ℝ), (0 : ℝ), (-567 / 8 : ℝ), (0 : ℝ), (1155 / 32 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 6 s * chLegP 3 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(-15 / 128 : ℝ), (0 : ℝ), (465 / 128 : ℝ), (0 : ℝ), (-2135 / 64 : ℝ), (0 : ℝ), (6909 / 64 : ℝ), (0 : ℝ), (-17955 / 128 : ℝ), (0 : ℝ), (8085 / 128 : ℝ), (0 : ℝ), (0 : ℝ)] (fun s => chLegP 6 s * chLegP 4 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(0 : ℝ), (-75 / 128 : ℝ), (0 : ℝ), (1925 / 128 : ℝ), (0 : ℝ), (-6195 / 64 : ℝ), (0 : ℝ), (16065 / 64 : ℝ), (0 : ℝ), (-36015 / 128 : ℝ), (0 : ℝ), (14553 / 128 : ℝ), (0 : ℝ)] (fun s => chLegP 6 s * chLegP 5 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]
  · rw [ch_avg_coeffs ![(25 / 256 : ℝ), (0 : ℝ), (-525 / 128 : ℝ), (0 : ℝ), (14175 / 256 : ℝ), (0 : ℝ), (-17115 / 64 : ℝ), (0 : ℝ), (147735 / 256 : ℝ), (0 : ℝ), (-72765 / 128 : ℝ), (0 : ℝ), (53361 / 256 : ℝ)] (fun s => chLegP 6 s * chLegP 6 s) (fun s => by norm_num [chLegP, Fin.sum_univ_succ] <;> ring)]
    norm_num [Fin.sum_univ_succ]

theorem ch_legN_orth (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 6) :
    chAvg (fun s => chLegN i s * chLegN j s) = if i = j then 1 else 0 := by
  have hfun : (fun s => chLegN i s * chLegN j s) =
      fun s => (Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) * (chLegP i s * chLegP j s) := by
    funext s
    simp only [chLegN]
    ring
  rw [hfun, ch_avg_const_mul, ch_legP_avg i j hi hj]
  split_ifs with h
  · subst h
    have hpos : (0 : ℝ) ≤ 2 * (i : ℝ) + 1 := by positivity
    have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    rw [Real.mul_self_sqrt hpos]
    field_simp
  · simp

end GwPaper.Cr
