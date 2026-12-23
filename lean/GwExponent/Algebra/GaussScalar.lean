-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs
import GwExponent.Streaming.BlockKL

/-!
# Scalar facts of the Gaussian weak-block lemma (package `GaussScalar`, GE L4)

Source: GE.md Lemma 3.1 recheck and sect. 7 L4 (constants of PIPE2 Lemma 3.1; Lemma 3.1 itself stays a named
hypothesis, `WeakBlockGauss`).

Proof plan.
* (a) `l4a` is `GwExponent.Streaming.phi_le_sq`.
* (b) `l4b`: power series. `Real.exp v = ∑' n, v^n/n!` (`Real.exp_eq_exp_ℝ`, `NormedSpace.exp_eq_tsum_div`,
  summability `Real.summable_pow_div_factorial`); split off `n = 0, 1` (`tsum_eq_zero_add` twice); for `n ≥ 2`,
  `v^n ≤ v²` on `[0,1]` (`pow_le_pow_of_le_one`), `tsum_le_tsum`; the same split at `v = 1` gives `e - 2`.
  (Taylor bounds `Real.exp_bound` are never sharp enough at `v = 1`: the remainder bound always exceeds `e - 2`.)
* (c) `l4c`: `1.5 v³ + v⁴/16 ≤ 1.5625 v²` from `v ≤ 1`; `nlinarith`.
* (d) `l4d`: `Real.exp_one_lt_d9`, `Real.log_two_gt_d9`: `(log 2)³ > 0.6931471803³ > 0.333`, `4.5625/0.333 < 13.71`,
  `4 (e - 2) < 2.8732`; `norm_num` after `div_le_iff₀`.
-/

namespace GwExponent.Algebra

theorem l4a {z : ℝ} (hz : 1 / 2 ≤ z) : z - 1 - Real.log z ≤ 2 * (z - 1) ^ 2 := by
  exact GwExponent.Streaming.BKA.phi_le_sq hz

/-- The exponential as its power series, `exp v = ∑' n, v^n / n!`. -/
private lemma exp_tsum (v : ℝ) : Real.exp v = ∑' n : ℕ, v ^ n / (Nat.factorial n : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The tail `v^(i+2) / (i+2)!` of the exponential series is summable. -/
private lemma tail_summable (v : ℝ) :
    Summable (fun i : ℕ => v ^ (i + 2) / (Nat.factorial (i + 2) : ℝ)) :=
  (summable_nat_add_iff (f := fun n : ℕ => v ^ n / (Nat.factorial n : ℝ)) 2).mpr
    (Real.summable_pow_div_factorial v)

/-- `exp v - 1 - v` is the tail of the exponential series starting at the quadratic term. -/
private lemma exp_tail (v : ℝ) :
    Real.exp v - 1 - v = ∑' i : ℕ, v ^ (i + 2) / (Nat.factorial (i + 2) : ℝ) := by
  have h := (Real.summable_pow_div_factorial v).sum_add_tsum_nat_add 2
  rw [← exp_tsum] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, zero_add] at h
  linarith

theorem l4b {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : Real.exp v - 1 - v ≤ (Real.exp 1 - 2) * v ^ 2 := by
  have hsum1 : Real.exp 1 - 2 = ∑' i : ℕ, (1 : ℝ) ^ (i + 2) / (Nat.factorial (i + 2) : ℝ) := by
    have := exp_tail 1
    linarith
  rw [exp_tail v, hsum1, mul_comm, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (tail_summable v) ((tail_summable 1).mul_left (v ^ 2))
  intro i
  have hp : v ^ (i + 2) ≤ v ^ 2 := pow_le_pow_of_le_one h0 h1 (by omega)
  have hF : (0 : ℝ) < (Nat.factorial (i + 2) : ℝ) := by positivity
  calc v ^ (i + 2) / (Nat.factorial (i + 2) : ℝ)
      ≤ v ^ 2 / (Nat.factorial (i + 2) : ℝ) := by gcongr
    _ = v ^ 2 * ((1 : ℝ) ^ (i + 2) / (Nat.factorial (i + 2) : ℝ)) := by ring

theorem l4c {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    3 * v ^ 2 + 1.5 * v ^ 3 + v ^ 4 / 16 ≤ 4.5625 * v ^ 2 := by
  have h3 : v ^ 3 ≤ v ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h4 : v ^ 4 ≤ v ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  norm_num
  linarith

theorem l4d : 4 * (Real.exp 1 - 2) + 4.5625 / (Real.log 2) ^ 3 ≤ 17 := by
  have he := Real.exp_one_lt_d9
  have hl : (0.6931471803 : ℝ) ^ 3 ≤ (Real.log 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) Real.log_two_gt_d9.le 3
  have hc : (0.6931471803 : ℝ) ^ 3 ≥ 0.333 := by norm_num
  have hl' : (0.333 : ℝ) ≤ (Real.log 2) ^ 3 := by linarith
  have hpos : (0 : ℝ) < 0.333 := by norm_num
  have hdiv : 4.5625 / (Real.log 2) ^ 3 ≤ 4.5625 / (0.333 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hpos hl'
  have h2 : (4.5625 : ℝ) / 0.333 < 13.71 := by norm_num
  linarith

end GwExponent.Algebra
