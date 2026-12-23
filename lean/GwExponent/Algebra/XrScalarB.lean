-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# Scalar facts for the tilted cumulant and numerical constants (package `XrScalarB`)

Source: design of part Xr (elementary reverse Chernoff, the design report sect. 3), replacing the Berry-Esseen step
of G1RC.md sect. 2. `xrB u = -u/2 - ½ ln(1-u)` (the cumulant of `b(w²-1)`, `w ~ N(0,1)`, at `u = 2λb`).

* `xrB_nonneg` (`u < 1`), `xrB_ge_sq`: `u²/6 ≤ xrB u` for `-1/2 ≤ u < 1`; `xrB_le_sq`: `xrB u ≤ u²` for `u ≤ 3/4`.
* `xr_sqrt_sub_le`: `√s - √(s - v) ≤ √v` for `0 ≤ v ≤ s`.
* constants: `exp(1/2) ≤ 2`, `exp(1/8) ≤ 2`, `18432 ≤ exp 10`.

Proof plan.
* `xrB' u = u/(2(1-u))`. `xrB` antitone on `Iic 0`, monotone on `Ico 0 1`, `xrB 0 = 0`.
* `xrB u - u²/6`: derivative `u/(2(1-u)) - u/3`; on `[0,1)`: `1/(2(1-u)) ≥ 1/2 ≥ 1/3`, so `≥ 0`; on `[-1/2, 0]`:
  `1/(2(1-u)) ≥ 1/3 ⟺ 1 - u ≤ 3/2`, so for `u ≤ 0` the derivative `u (1/(2(1-u)) - 1/3) ≤ 0`. Minimum `0` at `u = 0`.
* `u² - xrB u`: derivative `2u - u/(2(1-u)) = u (2 - 1/(2(1-u)))`; for `u ≤ 0`: `1/(2(1-u)) ≤ 1/2 < 2`, so `≤ 0`;
  for `0 ≤ u ≤ 3/4`: `1 - u ≥ 1/4`, so `1/(2(1-u)) ≤ 2` and the derivative is `≥ 0`. Minimum `0` at `0`.
  (`monotoneOn_of_deriv_nonneg`, `antitoneOn_of_deriv_nonpos`, as in `XrScalar`.)
* `xr_sqrt_sub_le`: `√s ≤ √(s-v) + √v` since `(√(s-v) + √v)² ≥ s - v + v` (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`,
  or `Real.sqrt_le_sqrt` + `Real.sqrt_add_le`-style: `Real.sqrt_le_iff`, `Real.sq_sqrt`, `nlinarith [Real.sqrt_nonneg _]`).
* `exp(1/2)² = exp 1 < 2.7182818286 < 4` (`Real.exp_one_lt_d9`, `← Real.exp_add`, `pow_le_pow_left`/`abs_le_of_sq_le`...);
  `exp(1/8) ≤ exp(1/2)` (`Real.exp_le_exp`); `exp 10 = (exp 1)^10 ≥ 2.7182818283^10 ≥ 18432`
  (`Real.exp_one_gt_d9`, `← Real.exp_nat_mul` / `Real.exp_nat_mul`, `pow_le_pow_left`, `norm_num`).
-/

namespace GwExponent.Algebra

/-- `log (1 - u) ≤ -u` (from `log x ≤ x - 1`), which gives `xrB u ≥ 0`. -/
theorem xrB_nonneg {u : ℝ} (hu : u < 1) : 0 ≤ xrB u := by
  unfold xrB
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - u by linarith)
  linarith

/-- Lower bound `-log(1-u) ≥ u + u²/2` on `[0,1)` from the power series of `-log(1-u)` (all terms `≥ 0`);
on `[-1/2,0]` from `1 + w + w²/2 ≤ exp w` with `w = -u - u²/3 ≥ 0`. -/
theorem xrB_ge_sq {u : ℝ} (h0 : -1 / 2 ≤ u) (h1 : u < 1) : u ^ 2 / 6 ≤ xrB u := by
  unfold xrB
  have hpos : (0 : ℝ) < 1 - u := by linarith
  suffices hL : Real.log (1 - u) ≤ -u - u ^ 2 / 3 by linarith
  rcases le_total 0 u with hu | hu
  · have habs : |u| < 1 := by rw [abs_of_nonneg hu]; exact h1
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
    have hle := sum_le_hasSum (Finset.range 2)
      (fun i _ => div_nonneg (pow_nonneg hu _) (by positivity)) hs
    norm_num [Finset.sum_range_succ] at hle
    nlinarith [sq_nonneg u]
  · have hw : 0 ≤ -u - u ^ 2 / 3 := by nlinarith
    have hq := Real.quadratic_le_exp_of_nonneg hw
    rw [Real.log_le_iff_le_exp hpos]
    have h3 : (2 : ℝ) / 3 ≤ (1 + u / 3) ^ 2 := by nlinarith
    have h4 : u ^ 2 / 3 ≤ (-u - u ^ 2 / 3) ^ 2 / 2 := by
      have e : (-u - u ^ 2 / 3) ^ 2 = u ^ 2 * (1 + u / 3) ^ 2 := by ring
      rw [e]
      nlinarith [sq_nonneg u]
    linarith

/-- `-log(1-u) ≤ (1-u)⁻¹ - 1` gives `xrB u ≤ u²` for `u ≤ 1/2` (also for negative `u`); for `1/2 < u ≤ 3/4`
the same bound comes from `s ≤ sinh s` (`s = -log(1-u) ≥ 0`), which gives `(1-u)⁻¹ ≤ 1 + u + 4u²`. -/
theorem xrB_le_sq {u : ℝ} (hu : u ≤ 3 / 4) : xrB u ≤ u ^ 2 := by
  unfold xrB
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have hx : (1 - u)⁻¹ * (1 - u) = 1 := inv_mul_cancel₀ hpos.ne'
  have hxinv : 0 < (1 - u)⁻¹ := inv_pos.mpr hpos
  suffices hL : -Real.log (1 - u) ≤ 2 * u ^ 2 + u by linarith
  rcases le_total u (1 / 2) with h2 | h2
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 1 - 2 * u by linarith)]
  · have hs : 0 ≤ -Real.log (1 - u) := by
      have := Real.log_nonpos hpos.le (show 1 - u ≤ 1 by linarith)
      linarith
    have h1 := Real.self_le_sinh_iff.mpr hs
    simp only [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hpos] at h1
    nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 3 / 4 - u by linarith)]

/-- `√s ≤ √(s-v) + √v`, by squaring. -/
theorem xr_sqrt_sub_le {s v : ℝ} (hv : 0 ≤ v) (hvs : v ≤ s) :
    Real.sqrt s - Real.sqrt (s - v) ≤ Real.sqrt v := by
  have ha : 0 ≤ Real.sqrt (s - v) := Real.sqrt_nonneg _
  have hb : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  have ha2 : Real.sqrt (s - v) ^ 2 = s - v := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hs : Real.sqrt s ≤ Real.sqrt (s - v) + Real.sqrt v := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [mul_nonneg ha hb]
  linarith

/-- `exp(1/2)² = exp 1 < 4`. -/
theorem xr_exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

theorem xr_exp_eighth_le_two : Real.exp (1 / 8) ≤ 2 := by
  have h := Real.exp_le_exp.mpr (show (1 : ℝ) / 8 ≤ 1 / 2 by norm_num)
  linarith [xr_exp_half_le_two]

/-- `exp 10 = (exp 1)¹⁰ ≥ 2.7182818283¹⁰ ≥ 18432`. -/
theorem xr_exp_ten_ge : (18432 : ℝ) ≤ Real.exp 10 := by
  have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 : (2.7182818283 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
    pow_le_pow_left₀ (by norm_num) h2.le 10
  rw [h1]
  norm_num at h3 ⊢
  linarith

end GwExponent.Algebra
