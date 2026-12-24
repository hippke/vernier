-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the extra gates are `O(n (log n)^5)` at the parameter choice (package)

For all large `m`: `2n · simCost(t, r) + n · rotCost(r) ≤ 32 n (log n)^5` with `t = ywT m`, `r = ywR m`.
part (4): the ratio to `n (log n)^5` is `≤ 26.6` for `3 ≤ m ≤ 10⁹`, `→ 3·2·2/ln 2 ≈ 17`.

Proof plan. `λ = log n`. `2^t ≤ 2 λ⁴` (`t ≤ 4 log₂ λ + 1`, `Nat.ceil_lt_add_one`, `Real.rpow_logb`), `t ≤ 4 log₂ λ + 1`,
`r ≤ log₂ n + 2 = λ/log 2 + 2`. So `simCost ≤ 2λ⁴ (3λ/log 2 + 4 log₂ λ + 19) + 2` and `rotCost ≤ 9λ/log 2 + 40`; for
large `λ`, `3/log 2 < 4.33` and the lower-order terms are `≤ 0.1 λ`, giving `2 simCost + rotCost ≤ 32 λ⁵`
(`Real.log_two_gt_d9`, `Real.log_le_sub_one_of_pos` for `log₂ λ ≤ λ`). Push casts (`Nat.cast_add`, `Nat.cast_mul`,
`Nat.cast_pow`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma ywac_core (x : ℝ) (hx : 30000 ≤ x) (t r : ℕ) (ht : (2:ℝ) ^ t ≤ 2 * x ^ 4)
    (ht2 : (t : ℝ) ≤ 1 / 10 * x + 1) (hr : (r : ℝ) ≤ 14427 / 10000 * x + 2) :
    (2 * ((2:ℝ) ^ t * ((t : ℝ) + 3 * r + 6) + 2) + 9 * r + 22) ≤ 32 * x ^ 5 := by
  have hS : (t : ℝ) + 3 * r + 6 ≤ 9 / 2 * x := by nlinarith
  have hS0 : 0 ≤ (t : ℝ) + 3 * r + 6 := by positivity
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have h1 : (2:ℝ) ^ t * ((t : ℝ) + 3 * r + 6) ≤ 2 * x ^ 4 * (9 / 2 * x) :=
    mul_le_mul ht hS hS0 (by positivity)
  have hx5 : x ^ 5 = x ^ 4 * x := by ring
  have hx1 : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
  have hx6 : x ≤ x ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (x - 1), mul_nonneg hx4 (by linarith : (0:ℝ) ≤ x)]
  nlinarith [hx1, hx6]

private lemma ywac_log (x : ℝ) (hx : 30000 ≤ x) : 4 * (Real.log x / Real.log 2) ≤ 1 / 10 * x := by
  have h2 := Real.log_two_gt_d9
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hs173 : 173 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hl : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hl2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hlx : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem yw_asymp_cost : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ((2 * m ^ 3 * simCost (ywT m) (ywR m) + m ^ 3 * rotCost (ywR m) : ℕ) : ℝ) ≤
      32 * (m : ℝ) ^ 3 * Real.log ((m : ℝ) ^ 3) ^ 5 := by
  refine ⟨⌈Real.exp 10000⌉₊, fun m hM => ?_⟩
  have hmE : Real.exp 10000 ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
  have hm1 : (1:ℝ) ≤ m := le_trans (Real.one_le_exp (by norm_num)) hmE
  have hlogm : 10000 ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hmE
    simpa using this
  set x := Real.log ((m : ℝ) ^ 3) with hxdef
  have hx : x = 3 * Real.log m := by rw [hxdef, Real.log_pow]; norm_num
  have hx30 : 30000 ≤ x := by rw [hx]; linarith
  have hn1 : (1:ℝ) ≤ (m:ℝ) ^ 3 := one_le_pow₀ hm1
  have hl2 := Real.log_two_gt_d9
  have hl2' : (0:ℝ) < Real.log 2 := by linarith
  have hlogb : 4 * Real.logb 2 x ≤ 1 / 10 * x := by
    rw [Real.logb]; exact ywac_log x hx30
  have hlogb0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  have ht1 : (ywT m : ℝ) < 4 * Real.logb 2 x + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * Real.logb 2 x)
    exact this
  have ht2 : (ywT m : ℝ) ≤ 1 / 10 * x + 1 := by linarith
  have ht : (2:ℝ) ^ (ywT m) ≤ 2 * x ^ 4 := by
    have h1 : (2:ℝ) ^ (ywT m) = (2:ℝ) ^ ((ywT m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have h2 : (2:ℝ) ^ ((ywT m : ℕ) : ℝ) ≤ (2:ℝ) ^ (Real.logb 2 x * 4 + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2:ℝ) ^ (Real.logb 2 x * 4 + 1) = 2 * x ^ 4 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; simp [mul_comm]
    linarith
  have hr : (ywR m : ℝ) ≤ 14427 / 10000 * x + 2 := by
    have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hn1 : 0 ≤ Real.logb 2 ((m : ℝ) ^ 3))
    have hb : Real.logb 2 ((m : ℝ) ^ 3) = x / Real.log 2 := by rw [Real.logb]
    have hc2 : x / Real.log 2 ≤ 14427 / 10000 * x := by
      rw [div_le_iff₀ hl2']; nlinarith
    have : (ywR m : ℝ) = (⌈Real.logb 2 ((m : ℝ) ^ 3)⌉₊ : ℝ) + 1 := by simp [ywR]
    linarith
  have key := ywac_core x hx30 (ywT m) (ywR m) ht ht2 hr
  have hcast : ((2 * m ^ 3 * simCost (ywT m) (ywR m) + m ^ 3 * rotCost (ywR m) : ℕ) : ℝ) =
      (m:ℝ) ^ 3 * (2 * ((2:ℝ) ^ (ywT m) * ((ywT m : ℝ) + 3 * (ywR m) + 6) + 2) + 9 * (ywR m) + 22) := by
    simp only [simCost, rotCost]; push_cast; ring
  rw [hcast]
  calc _ ≤ (m:ℝ) ^ 3 * (32 * x ^ 5) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end GwPaper.Yw
